import TTinZFC.ZFC
/-!
# ZFC proofs as data

`Pf` is a type of proof terms for the calculus `Prf`, with named lemmas. `check p Γ φ` is a
computable checker, and `check_sound` says that a proof that checks is a proof in `Prf ZFC`.

An axiom step `ax a l` names the axiom `a`; for a schema, `a` carries the formula. A lemma
`lem n φ p q` is proved once, by `p`, and used in `q` as often as needed, by `use n l`.
Free variables of a lemma are parameters, like those of an axiom: `ax a l` and `use n l` put the
variables `0, 1, …` of the formula at `l` (`Fml.put`).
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

/-- Proof terms. Hypotheses are de Bruijn indices into the list of hypotheses. -/
inductive Pf where
  | ax (a : Ax) (l : List Nat)
  | hyp (i : Nat)
  | impI (φ : Fml) (p : Pf)
  | impE (p q : Pf)
  | raa (φ : Fml) (p : Pf)
  | allI (p : Pf)
  | allE (j : Nat) (p : Pf)
  | eqI (i : Nat)
  | eqE (φ : Fml) (p q : Pf)
  /-- the lemma named `n`, with its variables at `l` -/
  | use (n : String) (l : List Nat)
  /-- the lemma `n : φ`, proved by `p` without hypotheses, is available in `q` -/
  | lem (n : String) (φ : Fml) (p q : Pf)
  deriving Repr, Inhabited

/-- Lemmas proved so far, by name. -/
abbrev Lib := List (String × Fml)

/-- Put the variables `0, 1, …` of `φ` at `l`. With `l = []`, `φ` itself: renaming a large formula
is slow in the kernel, even by the identity. -/
def Fml.put : List Nat → Fml → Fml
  | [], φ => φ
  | l, φ => φ.at_ l 0

/-- The conclusion of a proof, if it is correct. -/
def infer : Lib → List Fml → Pf → Option Fml
  | _, _, .ax a l => some (a.fml.put l)
  | _, Γ, .hyp i => Γ[i]?
  | L, Γ, .impI φ p => (infer L (φ :: Γ) p).map (.imp φ)
  | L, Γ, .impE p q =>
    match infer L Γ p, infer L Γ q with
    | some (.imp φ ψ), some φ' => if φ = φ' then some ψ else none
    | _, _ => none
  | L, Γ, .raa φ p => if infer L (neg φ :: Γ) p = some .bot then some φ else none
  | L, Γ, .allI p => (infer L (Γ.map (ren Nat.succ)) p).map .all
  | L, Γ, .allE j p =>
    match infer L Γ p with
    | some (.all φ) => some (φ.inst j)
    | _ => none
  | _, _, .eqI i => some (.eq i i)
  | L, Γ, .eqE φ p q =>
    match infer L Γ p, infer L Γ q with
    | some (.eq i j), some ψ => if ψ = φ.inst i then some (φ.inst j) else none
    | _, _ => none
  | L, _, .use n l => (L.lookup n).map (·.put l)
  | L, Γ, .lem n φ p q => if infer L [] p = some φ then infer ((n, φ) :: L) Γ q else none

/-- **The checker.** -/
def check (p : Pf) (Γ : List Fml) (φ : Fml) : Bool := decide (infer [] Γ p = some φ)

theorem infer_sound : ∀ (p : Pf) {L : Lib} {Γ φ}, (∀ n ψ, L.lookup n = some ψ → Prf ZFC [] ψ) →
    infer L Γ p = some φ → Prf ZFC Γ φ
  | .ax a l, _, Γ, _, _, h => by
    simp only [infer, Option.some.injEq] at h; subst h
    cases l with
    | nil => have := Prf.ax (Γ := Γ) (T := ZFC) id a.zfc; rw [ren_id] at this; exact this
    | cons _ _ => exact .ax _ a.zfc
  | .hyp i, _, Γ, _, _, h => .hyp (List.mem_of_getElem? h)
  | .impI φ p, _, _, _, hL, h => by
    simp only [infer, Option.map_eq_some_iff] at h
    obtain ⟨ψ, h, rfl⟩ := h
    exact .impI (infer_sound p hL h)
  | .impE p q, L, Γ, _, hL, h => by
    simp only [infer] at h
    split at h
    · rename_i φ ψ φ' h1 h2
      split at h
      · subst_vars; simp only [Option.some.injEq] at h; subst h
        exact .impE (infer_sound p hL h1) (infer_sound q hL h2)
      · cases h
    · cases h
  | .raa φ p, _, _, _, hL, h => by
    simp only [infer] at h
    split at h
    · rename_i h'; simp only [Option.some.injEq] at h; subst h; exact .raa (infer_sound p hL h')
    · cases h
  | .allI p, _, _, _, hL, h => by
    simp only [infer, Option.map_eq_some_iff] at h
    obtain ⟨ψ, h, rfl⟩ := h
    exact .allI (infer_sound p hL h)
  | .allE j p, _, _, _, hL, h => by
    simp only [infer] at h
    split at h
    · rename_i φ h'; simp only [Option.some.injEq] at h; subst h; exact .allE j (infer_sound p hL h')
    · cases h
  | .eqI i, _, _, _, _, h => by
    simp only [infer, Option.some.injEq] at h; subst h; exact .eqI i
  | .eqE φ p q, _, _, _, hL, h => by
    simp only [infer] at h
    split at h
    · rename_i i j ψ h1 h2
      split at h
      · subst_vars; simp only [Option.some.injEq] at h; subst h
        exact .eqE φ (infer_sound p hL h1) (infer_sound q hL h2)
      · cases h
    · cases h
  | .use n l, _, Γ, _, hL, h => by
    simp only [infer, Option.map_eq_some_iff] at h
    obtain ⟨ψ, h, rfl⟩ := h
    cases l with
    | nil => exact (hL n ψ h).weak fun _ h => by cases h
    | cons i l => exact ((hL n ψ h).rename (pl (i :: l) 0)).weak fun _ h => by cases h
  | .lem n φ p q, L, _, _, hL, h => by
    simp only [infer] at h
    split at h
    · rename_i h'
      have hp := infer_sound p hL h'
      refine infer_sound q (fun m ψ hm => ?_) h
      simp only [List.lookup] at hm
      split at hm
      · simp only [Option.some.injEq] at hm; subst hm; exact hp
      · exact hL m ψ hm
    · cases h

/-- **The checker is sound.** -/
theorem check_sound {p : Pf} {Γ : List Fml} {φ : Fml} (h : check p Γ φ = true) : Prf ZFC Γ φ :=
  infer_sound p (fun _ _ h => by cases h) (of_decide_eq_true h)

/-! ### Size -/

/-- The number of steps, each lemma counted once. -/
def Pf.steps : Pf → Nat
  | .impI _ p | .raa _ p | .allI p | .allE _ p => p.steps + 1
  | .impE p q | .eqE _ p q | .lem _ _ p q => p.steps + q.steps + 1
  | _ => 1

/-- The number of lemmas. -/
def Pf.lemmas : Pf → Nat
  | .impI _ p | .raa _ p | .allI p | .allE _ p => p.lemmas
  | .impE p q | .eqE _ p q => p.lemmas + q.lemmas
  | .lem _ _ p q => p.lemmas + q.lemmas + 1
  | _ => 0

end TTinZFC
