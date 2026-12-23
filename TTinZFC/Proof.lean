import TTinZFC.ZFC
/-!
# ZFC proofs as data

`Pf` is a type of proof terms, `check p Γ φ` is a computable checker, and `check_sound` says that a
proof that checks is a proof in `Prf ZFC`.

The calculus differs from `Prf` in three ways, all justified by `Prf`:
* Variables are names. `∀I` and `∃E` fix a variable that is fresh for the hypotheses and the
  formulas involved; the checker computes it (`fresh`), so a proof term does not name it. So
  hypotheses are never renamed, and a hypothesis is given by its formula.
* `∧, ∨, ↔, ∃` have their own rules, which conclude the encoded formulas `Fml.and`, etc.
* A lemma `lem n φ p` is a proof `p` of `φ` without hypotheses, under the name `n`. The proof is
  part of the term, so a proof term is self-contained; a lemma is shared in memory wherever it is
  used, and `check` checks it once.
There are also rules for weakening and for renaming a whole proof.

An axiom step `ax a l` names the axiom `a`; for a schema, `a` carries the formula. The variables
`0, 1, …` of the axiom are put at `l` (`Fml.put`).
-/

namespace TTinZFC
open Fml

/-- The axioms of ZFC, by name. -/
inductive Ax where
  | ext | pair | union | power | inf | found | sep (φ : Fml) | repl (φ : Fml) | choice
  deriving DecidableEq, Repr

/-- The formula of an axiom. `Ax.zfc` checks that it is the one in `ZFC`. -/
def Ax.fml : Ax → Fml
  | .ext => .imp (.all (.iff (.mem 0 1) (.mem 0 2))) (.eq 0 1)
  | .pair => .ex (.all (.iff (.mem 0 1) (.or (.eq 0 2) (.eq 0 3))))
  | .union => .ex (.all (.iff (.mem 0 1) (bex 2 (.mem 1 0))))
  | .power => .ex (.all (.iff (.mem 0 1) (ball 0 (.mem 0 3))))
  | .inf => .ex (.and (bex 0 (fEmp.at_ [0] 0)) (ball 0 (bex 1 (fSuc.at_ [0, 1] 0))))
  | .found => .imp (.ex (.mem 0 1)) (bex 0 (ball 0 (.neg (.mem 0 2))))
  | .sep φ => .ex (.all (.iff (.mem 0 1) (.and (.mem 0 2) (φ.at_ [0] 3))))
  | .repl φ => .imp
      (ball 0 (.ex (.all (.iff (φ.at_ [0, 2] 4) (.eq 0 1)))))
      (.ex (.all (.iff (.mem 0 1) (bex 2 (φ.at_ [1, 0] 4)))))
  | .choice => .imp
      (.and (ball 0 (.ex (.mem 0 1)))
        (ball 0 (ball 1 (.imp (.ex (.and (.mem 0 1) (.mem 0 2))) (.eq 0 1)))))
      (.ex (ball 1 (.ex (.all (.iff (.and (.mem 0 2) (.mem 0 3)) (.eq 0 1))))))

theorem Ax.zfc : ∀ a : Ax, ZFC a.fml
  | .ext => .ext | .pair => .pair | .union => .union | .power => .power | .inf => .inf
  | .found => .found | .sep φ => .sep φ | .repl φ => .repl φ | .choice => .choice

/-- Put the variables `0, 1, …` of `φ` at `l`. With `l = []`, `φ` itself. -/
def Fml.put : List Nat → Fml → Fml
  | [], φ => φ
  | l, φ => φ.at_ l 0

/-! ### Decoding the defined connectives -/

namespace Fml
def asAnd : Fml → Option (Fml × Fml)
  | imp (imp φ (imp ψ bot)) bot => some (φ, ψ)
  | _ => none
def asOr : Fml → Option (Fml × Fml)
  | imp (imp φ bot) ψ => some (φ, ψ)
  | _ => none
def asIff : Fml → Option (Fml × Fml)
  | imp (imp (imp φ ψ) (imp (imp ψ' φ') bot)) bot =>
    if ψ' = ψ ∧ φ' = φ then some (φ, ψ) else none
  | _ => none
def asEx : Fml → Option Fml
  | imp (all (imp φ bot)) bot => some φ
  | _ => none

@[simp] theorem asAnd_and (φ ψ : Fml) : asAnd (and φ ψ) = some (φ, ψ) := rfl
@[simp] theorem asOr_or (φ ψ : Fml) : asOr (or φ ψ) = some (φ, ψ) := rfl
@[simp] theorem asIff_iff (φ ψ : Fml) : asIff (iff φ ψ) = some (φ, ψ) := by
  simp [asIff, Fml.iff, Fml.and]
@[simp] theorem asEx_ex (φ : Fml) : asEx (ex φ) = some φ := rfl

theorem eq_of_asAnd {χ φ ψ : Fml} (h : asAnd χ = some (φ, ψ)) : χ = and φ ψ := by
  unfold asAnd at h; split at h <;> simp_all [Fml.and]
theorem eq_of_asOr {χ φ ψ : Fml} (h : asOr χ = some (φ, ψ)) : χ = or φ ψ := by
  unfold asOr at h; split at h <;> simp_all [Fml.or]
theorem eq_of_asIff {χ φ ψ : Fml} (h : asIff χ = some (φ, ψ)) : χ = iff φ ψ := by
  unfold asIff at h
  split at h
  · split at h
    · rename_i h'; obtain ⟨rfl, rfl⟩ := h'; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · cases h
  · cases h
theorem eq_of_asEx {χ φ : Fml} (h : asEx χ = some φ) : χ = ex φ := by
  unfold asEx at h; split at h <;> simp_all [Fml.ex]
end Fml

/-! ### Fresh variables -/

/-- A variable that is free neither in `Γ` nor in `∀x. φ`: the first one not in use. -/
def fresh (Γ : List Fml) (φ : Fml) : Nat := Γ.foldr (fun ψ m => max ψ.bd m) (φ.bd - 1)

theorem fresh_hyp : ∀ {Γ : List Fml} {φ ψ : Fml}, ψ ∈ Γ → ψ.bd ≤ fresh Γ φ
  | _ :: _, _, _, .head _ => by simp only [fresh, List.foldr]; omega
  | _ :: _, φ, _, .tail _ h => by
    have := fresh_hyp (φ := φ) h; simp only [fresh, List.foldr] at this ⊢; omega

theorem fresh_fml : ∀ (Γ : List Fml) (φ : Fml), φ.bd ≤ fresh Γ φ + 1
  | [], _ => by simp only [fresh, List.foldr]; omega
  | _ :: Γ, φ => by have := fresh_fml Γ φ; simp only [fresh, List.foldr] at this ⊢; omega

/-! ### Proof terms -/

/-- Proof terms. A hypothesis is given by its formula. -/
inductive Pf where
  | ax (a : Ax) (l : List Nat)
  | hyp (φ : Fml)
  | impI (φ : Fml) (p : Pf)
  | impE (p q : Pf)
  | raa (φ : Fml) (p : Pf)
  | efq (φ : Fml) (p : Pf)
  /-- `∀x. φ`, from `p : φ[x]` for the fresh `x` -/
  | allI (φ : Fml) (p : Pf)
  | allE (j : Nat) (p : Pf)
  | eqI (i : Nat)
  | eqE (φ : Fml) (p q : Pf)
  | andI (p q : Pf)
  | andL (p : Pf)
  | andR (p : Pf)
  | orL (ψ : Fml) (p : Pf)
  | orR (φ : Fml) (p : Pf)
  /-- from `φ ∨ ψ`, a proof of `χ` from `φ`, and one from `ψ` -/
  | orE (p q r : Pf)
  /-- `φ ↔ ψ` from `φ → ψ` and `ψ → φ` -/
  | iffI (p q : Pf)
  /-- `ψ` from `φ ↔ ψ` and `φ` -/
  | iffMp (p q : Pf)
  /-- `φ` from `φ ↔ ψ` and `ψ` -/
  | iffMpr (p q : Pf)
  | exI (φ : Fml) (j : Nat) (p : Pf)
  /-- `ψ`, from `∃x. φ` and a proof of `ψ` from `φ[x]`, for the fresh `x` -/
  | exE (ψ : Fml) (p q : Pf)
  /-- `ψ`, from `φ` and a proof of `ψ` from `φ` -/
  | cut (φ : Fml) (p q : Pf)
  /-- `p`, with the hypotheses `Δ`, which are among the present ones -/
  | wk (Δ : List Fml) (p : Pf)
  /-- `p`, with the hypotheses `Δ`, renamed by `at_ l k` -/
  | ren (l : List Nat) (k : Nat) (Δ : List Fml) (p : Pf)
  /-- the lemma `n : φ`, proved by `p` without hypotheses -/
  | lem (n : String) (φ : Fml) (p : Pf)
  deriving Repr, Inhabited

/-- Lemmas already checked. -/
abbrev Cache := List (String × Fml)

/-- The conclusion of a proof, if it is correct. A lemma in the cache `V` is not checked again. -/
def inferL (V : Cache) : List Fml → Pf → Option Fml
  | _, .ax a l => some (a.fml.put l)
  | Γ, .hyp φ => if φ ∈ Γ then some φ else none
  | Γ, .impI φ p => (inferL V (φ :: Γ) p).map (.imp φ)
  | Γ, .impE p q =>
    match inferL V Γ p, inferL V Γ q with
    | some (.imp φ ψ), some φ' => if φ = φ' then some ψ else none
    | _, _ => none
  | Γ, .raa φ p => if inferL V (neg φ :: Γ) p = some .bot then some φ else none
  | Γ, .efq φ p => if inferL V Γ p = some .bot then some φ else none
  | Γ, .allI φ p => if inferL V Γ p = some (φ.inst (fresh Γ φ)) then some (.all φ) else none
  | Γ, .allE j p =>
    match inferL V Γ p with
    | some (.all φ) => some (φ.inst j)
    | _ => none
  | _, .eqI i => some (.eq i i)
  | Γ, .eqE φ p q =>
    match inferL V Γ p, inferL V Γ q with
    | some (.eq i j), some ψ => if ψ = φ.inst i then some (φ.inst j) else none
    | _, _ => none
  | Γ, .andI p q =>
    match inferL V Γ p, inferL V Γ q with
    | some φ, some ψ => some (.and φ ψ)
    | _, _ => none
  | Γ, .andL p => ((inferL V Γ p).bind asAnd).map Prod.fst
  | Γ, .andR p => ((inferL V Γ p).bind asAnd).map Prod.snd
  | Γ, .orL ψ p => (inferL V Γ p).map (.or · ψ)
  | Γ, .orR φ p => (inferL V Γ p).map (.or φ)
  | Γ, .orE p q r =>
    match (inferL V Γ p).bind asOr with
    | some (φ, ψ) =>
      match inferL V (φ :: Γ) q, inferL V (ψ :: Γ) r with
      | some χ, some χ' => if χ = χ' then some χ else none
      | _, _ => none
    | none => none
  | Γ, .iffI p q =>
    match inferL V Γ p, inferL V Γ q with
    | some (.imp φ ψ), some (.imp ψ' φ') => if ψ' = ψ ∧ φ' = φ then some (.iff φ ψ) else none
    | _, _ => none
  | Γ, .iffMp p q =>
    match (inferL V Γ p).bind asIff, inferL V Γ q with
    | some (φ, ψ), some φ' => if φ' = φ then some ψ else none
    | _, _ => none
  | Γ, .iffMpr p q =>
    match (inferL V Γ p).bind asIff, inferL V Γ q with
    | some (φ, ψ), some ψ' => if ψ' = ψ then some φ else none
    | _, _ => none
  | Γ, .exI φ j p => if inferL V Γ p = some (φ.inst j) then some (.ex φ) else none
  | Γ, .exE ψ p q =>
    match (inferL V Γ p).bind asEx with
    | some φ => if inferL V (φ.inst (fresh (ψ :: Γ) φ) :: Γ) q = some ψ then some ψ else none
    | none => none
  | Γ, .cut φ p q => if inferL V Γ p = some φ then inferL V (φ :: Γ) q else none
  | Γ, .wk Δ p => if Δ.all (· ∈ Γ) then inferL V Δ p else none
  | Γ, .ren l k Δ p => if Δ.all (·.at_ l k ∈ Γ) then (inferL V Δ p).map (·.at_ l k) else none
  | _, .lem n φ p => if (n, φ) ∈ V then some φ else if inferL V [] p = some φ then some φ else none

/-! ### Soundness -/

section CheckSound
variable {T : Fml → Prop}

theorem Prf.andI {Γ φ ψ} (h : Prf T Γ φ) (h' : Prf T Γ ψ) : Prf T Γ (.and φ ψ) :=
  .impI (.impE (.impE (.hyp (.head _)) (h.weak fun _ => .tail _)) (h'.weak fun _ => .tail _))

theorem Prf.andL {Γ φ ψ} (h : Prf T Γ (.and φ ψ)) : Prf T Γ φ :=
  .raa (.impE (h.weak fun _ => .tail _) (.impI (.impI (.exf
    (.impE (.hyp (.tail _ (.tail _ (.head _)))) (.hyp (.tail _ (.head _))))))))

theorem Prf.andR {Γ φ ψ} (h : Prf T Γ (.and φ ψ)) : Prf T Γ ψ :=
  .raa (.impE (h.weak fun _ => .tail _) (.impI (.impI (.exf
    (.impE (.hyp (.tail _ (.tail _ (.head _)))) (.hyp (.head _)))))))

theorem Prf.orL {Γ φ ψ} (h : Prf T Γ φ) : Prf T Γ (.or φ ψ) :=
  .impI (.exf (.impE (.hyp (.head _)) (h.weak fun _ => .tail _)))

theorem Prf.orR {Γ φ ψ} (h : Prf T Γ ψ) : Prf T Γ (.or φ ψ) := .impI (h.weak fun _ => .tail _)

theorem Prf.weak2 {Γ φ ψ χ} (h : Prf T (φ :: Γ) χ) : Prf T (φ :: ψ :: Γ) χ :=
  h.weak fun _ h => by
    cases h with
    | head => exact .head _
    | tail _ h => exact .tail _ (.tail _ h)

theorem Prf.orE {Γ φ ψ χ} (h : Prf T Γ (.or φ ψ)) (h1 : Prf T (φ :: Γ) χ)
    (h2 : Prf T (ψ :: Γ) χ) : Prf T Γ χ :=
  .raa (.impE (.hyp (.head _)) (.cut h2.weak2
    (.impE (h.weak fun _ => .tail _) (.impI (.impE (.hyp (.tail _ (.head _))) h1.weak2)))))

theorem Prf.iffMp {Γ φ ψ} (h : Prf T Γ (.iff φ ψ)) (h' : Prf T Γ φ) : Prf T Γ ψ :=
  .impE (Prf.andL h) h'

theorem Prf.iffMpr {Γ φ ψ} (h : Prf T Γ (.iff φ ψ)) (h' : Prf T Γ ψ) : Prf T Γ φ :=
  .impE (Prf.andR h) h'

theorem Prf.exI {Γ φ} (j : Nat) (h : Prf T Γ (φ.inst j)) : Prf T Γ (.ex φ) :=
  .impI (.impE (.allE (φ := neg φ) j (.hyp (.head _))) (h.weak fun _ => .tail _))

theorem Prf.exE {Γ φ ψ} (h : Prf T Γ (.ex φ))
    (h' : Prf T (φ.inst (fresh (ψ :: Γ) φ) :: Γ) ψ) : Prf T Γ ψ := by
  have c := fresh_fml (ψ :: Γ) φ
  have cψ := fresh_hyp (φ := φ) (List.Mem.head (a := ψ) Γ)
  -- assume `¬ψ`; then `∀x. ¬φ`, by generalizing on the fresh variable
  refine .raa (.impE (h.weak fun _ => .tail _) (Prf.gen (c := fresh (ψ :: Γ) φ) (φ := neg φ)
    (.impI (.impE (.hyp (.tail _ (.head _))) h'.weak2)) (fun χ hχ => ?_) (by simp only [bd, Nat.max_def]; split <;> omega)))
  cases hχ with
  | head => simp only [bd]; omega
  | tail _ hχ => exact fresh_hyp (.tail _ hχ)

theorem Prf.allI' {Γ φ} (h : Prf T Γ (φ.inst (fresh Γ φ))) : Prf T Γ (.all φ) :=
  Prf.gen h (fun _ hχ => fresh_hyp hχ) (fresh_fml Γ φ)

theorem Prf.ax' {Γ} (a : Ax) (l : List Nat) : Prf ZFC Γ (a.fml.put l) := by
  cases l with
  | nil => have := Prf.ax (Γ := Γ) (T := ZFC) id a.zfc; rwa [ren_id] at this
  | cons _ _ => exact .ax _ a.zfc

theorem mem_of_all {α} {Δ : List α} {p : α → Prop} [DecidablePred p]
    (h : Δ.all (fun x => decide (p x)) = true) : ∀ x ∈ Δ, p x := by
  simpa using h

/-- The checker is sound, if the lemmas in the cache are provable. -/
theorem inferL_sound {V : Cache} (hV : ∀ n φ, (n, φ) ∈ V → Prf ZFC [] φ) :
    ∀ (p : Pf) {Γ φ}, inferL V Γ p = some φ → Prf ZFC Γ φ := by
  intro p
  induction p with
  | ax a l => intro Γ φ h; simp only [inferL, Option.some.injEq] at h; subst h; exact Prf.ax' a l
  | hyp ψ =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact .hyp ‹_›
    · cases h
  | impI ψ p ih =>
    intro Γ φ h; simp only [inferL, Option.map_eq_some_iff] at h
    obtain ⟨χ, h, rfl⟩ := h; exact .impI (ih h)
  | impE p q ihp ihq =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · rename_i h1 h2; split at h
      · subst_vars; simp only [Option.some.injEq] at h; subst h; exact .impE (ihp h1) (ihq h2)
      · cases h
    · cases h
  | raa ψ p ih =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact .raa (ih ‹_›)
    · cases h
  | efq ψ p ih =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact Prf.exf (ih ‹_›)
    · cases h
  | allI ψ p ih =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact Prf.allI' (ih ‹_›)
    · cases h
  | allE j p ih =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact .allE j (ih ‹_›)
    · cases h
  | eqI i => intro Γ φ h; simp only [inferL, Option.some.injEq] at h; subst h; exact .eqI i
  | eqE ψ p q ihp ihq =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · rename_i h1 h2; split at h
      · subst_vars; simp only [Option.some.injEq] at h; subst h; exact .eqE ψ (ihp h1) (ihq h2)
      · cases h
    · cases h
  | andI p q ihp ihq =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · rename_i h1 h2; simp only [Option.some.injEq] at h; subst h; exact Prf.andI (ihp h1) (ihq h2)
    · cases h
  | andL p ih =>
    intro Γ φ h; simp only [inferL, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, b⟩, ⟨χ, h1, h2⟩, rfl⟩ := h
    have := ih h1; rw [eq_of_asAnd h2] at this; exact Prf.andL this
  | andR p ih =>
    intro Γ φ h; simp only [inferL, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, b⟩, ⟨χ, h1, h2⟩, rfl⟩ := h
    have := ih h1; rw [eq_of_asAnd h2] at this; exact Prf.andR this
  | orL ψ p ih =>
    intro Γ φ h; simp only [inferL, Option.map_eq_some_iff] at h
    obtain ⟨χ, h, rfl⟩ := h; exact Prf.orL (ih h)
  | orR ψ p ih =>
    intro Γ φ h; simp only [inferL, Option.map_eq_some_iff] at h
    obtain ⟨χ, h, rfl⟩ := h; exact Prf.orR (ih h)
  | orE p q r ihp ihq ihr =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · rename_i a b h0
      simp only [Option.bind_eq_some_iff] at h0
      obtain ⟨χ, h0, h0'⟩ := h0
      have hp := ihp h0; rw [eq_of_asOr h0'] at hp
      split at h
      · rename_i h1 h2; split at h
        · subst_vars; simp only [Option.some.injEq] at h; subst h
          exact Prf.orE hp (ihq h1) (ihr h2)
        · cases h
      · cases h
    · cases h
  | iffI p q ihp ihq =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · rename_i h1 h2; split at h
      · rename_i e; obtain ⟨rfl, rfl⟩ := e; simp only [Option.some.injEq] at h; subst h
        exact Prf.andI (ihp h1) (ihq h2)
      · cases h
    · cases h
  | iffMp p q ihp ihq =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · rename_i a b φ' h1 h2; split at h
      · subst_vars; simp only [Option.some.injEq] at h; subst h
        simp only [Option.bind_eq_some_iff] at h1
        obtain ⟨χ, h1, h1'⟩ := h1
        have hp := ihp h1; rw [eq_of_asIff h1'] at hp
        exact Prf.iffMp hp (ihq h2)
      · cases h
    · cases h
  | iffMpr p q ihp ihq =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · rename_i a b φ' h1 h2; split at h
      · subst_vars; simp only [Option.some.injEq] at h; subst h
        simp only [Option.bind_eq_some_iff] at h1
        obtain ⟨χ, h1, h1'⟩ := h1
        have hp := ihp h1; rw [eq_of_asIff h1'] at hp
        exact Prf.iffMpr hp (ihq h2)
      · cases h
    · cases h
  | exI ψ j p ih =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact Prf.exI j (ih ‹_›)
    · cases h
  | exE ψ p q ihp ihq =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · rename_i χ h0
      simp only [Option.bind_eq_some_iff] at h0
      obtain ⟨χ', h0, h0'⟩ := h0
      have hp := ihp h0; rw [eq_of_asEx h0'] at hp
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact Prf.exE hp (ihq ‹_›)
      · cases h
    · cases h
  | cut ψ p q ihp ihq =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · exact Prf.cut (ihq h) (ihp ‹_›)
    · cases h
  | wk Δ p ih =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · exact (ih h).weak (mem_of_all ‹_›)
    · cases h
  | ren l k Δ p ih =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨χ, h, rfl⟩ := h
      refine ((ih h).rename (pl l k)).weak fun ψ hψ => ?_
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hψ
      exact mem_of_all ‹_› χ hχ
    · cases h
  | lem n ψ p ih =>
    intro Γ φ h; simp only [inferL] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact (hV _ _ ‹_›).weak fun _ h => by cases h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact (ih ‹_›).weak fun _ h => by cases h
      · cases h

end CheckSound

/-! ### The checker -/

/-- The lemmas used in a proof, each once, each after the lemmas its proof uses. -/
def collect : Pf → Array (String × Fml × Pf) → Array (String × Fml × Pf)
  | .lem n φ p, acc =>
    if acc.any (fun (m, ψ, _) => m == n && ψ == φ) then acc else (collect p acc).push (n, φ, p)
  | .impI _ p, acc | .raa _ p, acc | .efq _ p, acc | .allI _ p, acc | .allE _ p, acc
  | .andL p, acc | .andR p, acc | .orL _ p, acc | .orR _ p, acc | .exI _ _ p, acc
  | .wk _ p, acc | .ren _ _ _ p, acc => collect p acc
  | .impE p q, acc | .eqE _ p q, acc | .andI p q, acc | .iffI p q, acc | .iffMp p q, acc
  | .iffMpr p q, acc | .exE _ p q, acc | .cut _ p q, acc => collect q (collect p acc)
  | .orE p q r, acc => collect r (collect q (collect p acc))
  | .ax .., acc | .hyp _, acc | .eqI _, acc => acc

/-- Check the lemmas in order; keep those that check. -/
def verify (l : List (String × Fml × Pf)) : Cache :=
  l.foldl (fun V (n, φ, p) => if inferL V [] p = some φ then (n, φ) :: V else V) []

theorem verify_ok (l : List (String × Fml × Pf)) : ∀ n φ, (n, φ) ∈ verify l → Prf ZFC [] φ := by
  suffices ∀ (V : Cache), (∀ n φ, (n, φ) ∈ V → Prf ZFC [] φ) →
      ∀ n φ, (n, φ) ∈ l.foldl (fun V (n, φ, p) => if inferL V [] p = some φ then (n, φ) :: V else V) V →
      Prf ZFC [] φ from this [] (fun _ _ h => by cases h)
  induction l with
  | nil => exact fun V hV => hV
  | cons e l ih =>
    intro V hV
    obtain ⟨m, ψ, p⟩ := e
    refine ih _ fun n φ h => ?_
    simp only at h
    split at h
    · cases h with
      | head => exact inferL_sound hV p ‹_›
      | tail _ h => exact hV n φ h
    · exact hV n φ h

/-- **The checker.** Each lemma is checked once. -/
def check (p : Pf) (Γ : List Fml) (φ : Fml) : Bool :=
  decide (inferL (verify (collect p #[]).toList) Γ p = some φ)

/-- **The checker is sound.** -/
theorem check_sound {p : Pf} {Γ : List Fml} {φ : Fml} (h : check p Γ φ = true) : Prf ZFC Γ φ :=
  inferL_sound (verify_ok _) p (of_decide_eq_true h)

/-! ### Size -/

/-- The number of steps and lemmas; each lemma is counted once. -/
def Pf.size : Pf → StateM (List (String × Fml)) Nat
  | .lem n φ p => do
    if (← get).contains (n, φ) then pure 1 else
      modify ((n, φ) :: ·); pure ((← p.size) + 1)
  | .impI _ p | .raa _ p | .efq _ p | .allI _ p | .allE _ p | .andL p | .andR p | .orL _ p
  | .orR _ p | .exI _ _ p | .wk _ p | .ren _ _ _ p => do pure ((← p.size) + 1)
  | .impE p q | .eqE _ p q | .andI p q | .iffI p q | .iffMp p q | .iffMpr p q | .exE _ p q
  | .cut _ p q => do pure ((← p.size) + (← q.size) + 1)
  | .orE p q r => do pure ((← p.size) + (← q.size) + (← r.size) + 1)
  | .ax .. | .hyp _ | .eqI _ => pure 1

/-- The number of steps, each lemma counted once (a lemma's use is a step). -/
def Pf.steps (p : Pf) : Nat := (p.size.run []).1

/-- The number of distinct lemmas. -/
def Pf.lemmas (p : Pf) : Nat := (p.size.run []).2.length

end TTinZFC
