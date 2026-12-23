/-!
# First-order logic in the language of set theory

This file defines first-order logic in the language with the relations `∈` and `=`. The axioms of
ZFC are in `ZFC.lean`.

Formulas are de Bruijn. The only terms are variables, so substitution is renaming.
Contents: syntax, Tarski semantics, natural deduction, its soundness, and admissible rules.
-/

namespace TTinZFC

/-- `cons a v` is the sequence `a, v 0, v 1, …`. -/
def cons {α : Type _} (a : α) (v : Nat → α) : Nat → α
  | 0 => a
  | n + 1 => v n

inductive Fml where
  | mem (i j : Nat)
  | eq (i j : Nat)
  | bot
  | imp (φ ψ : Fml)
  | all (φ : Fml)
  deriving DecidableEq, Repr, Hashable

namespace Fml

abbrev neg (φ : Fml) := imp φ bot
def and (φ ψ : Fml) := neg (imp φ (neg ψ))
def or (φ ψ : Fml) := imp (neg φ) ψ
def iff (φ ψ : Fml) := and (imp φ ψ) (imp ψ φ)
def ex (φ : Fml) := neg (all (neg φ))

/-- Renaming under a binder. -/
def up (r : Nat → Nat) : Nat → Nat := cons 0 fun n => r n + 1

def ren : (Nat → Nat) → Fml → Fml
  | r, mem i j => mem (r i) (r j)
  | r, eq i j => eq (r i) (r j)
  | _, bot => bot
  | r, imp φ ψ => imp (ren r φ) (ren r ψ)
  | r, all φ => all (ren (up r) φ)

/-- `r` under `d` binders. -/
def upN (r : Nat → Nat) : Nat → Nat → Nat
  | 0 => r
  | d + 1 => up (upN r d)

theorem upN_apply (r : Nat → Nat) (d i : Nat) :
    upN r d i = if i < d then i else r (i - d) + d := by
  induction d generalizing i with
  | zero => simp [upN]
  | succ d ih =>
    cases i with
    | zero => simp [upN, up, cons]
    | succ i =>
      simp only [upN, up, cons, ih]
      by_cases h : i < d
      · have : i + 1 < d + 1 := by omega
        simp [h, this]
      · have : ¬ i + 1 < d + 1 := by omega
        have e : i + 1 - (d + 1) = i - d := by omega
        simp only [h, this, ite_false, e]; omega

/-- Renaming under `d` binders, with the depth as a number: the variables below `d` are bound,
the others are renamed by `r` and shifted by `d`. It computes `ren` without a closure per
binder (`ren_eq_renFast`). -/
def renAt (r : Nat → Nat) : Nat → Fml → Fml
  | d, mem i j => mem (if i < d then i else r (i - d) + d) (if j < d then j else r (j - d) + d)
  | d, eq i j => eq (if i < d then i else r (i - d) + d) (if j < d then j else r (j - d) + d)
  | _, bot => bot
  | d, imp φ ψ => imp (renAt r d φ) (renAt r d ψ)
  | d, all φ => all (renAt r (d + 1) φ)

theorem renAt_eq (r : Nat → Nat) (d : Nat) (φ : Fml) : renAt r d φ = ren (upN r d) φ := by
  induction φ generalizing d with
  | mem i j => simp only [renAt, ren, upN_apply]
  | eq i j => simp only [renAt, ren, upN_apply]
  | bot => rfl
  | imp φ ψ h1 h2 => simp only [renAt, ren, h1, h2]
  | all φ ih => simp only [renAt, ren, ih]; rfl

/-- `ren`, computed by `renAt`. -/
def renFast (r : Nat → Nat) (φ : Fml) : Fml := renAt r 0 φ

@[csimp] theorem ren_eq_renFast : @ren = @renFast := by
  funext r φ; simp only [renFast, renAt_eq]; rfl

/-- `φ[j]`: variable `0` becomes `j`. -/
abbrev inst (φ : Fml) (j : Nat) : Fml := φ.ren (cons j id)

/-- All free variables are below `bd φ`. -/
def bd : Fml → Nat
  | mem i j => max i j + 1
  | eq i j => max i j + 1
  | bot => 0
  | imp φ ψ => max φ.bd ψ.bd
  | all φ => φ.bd - 1

theorem ren_congr {r s : Nat → Nat} (φ : Fml) (h : ∀ i, i < φ.bd → r i = s i) :
    φ.ren r = φ.ren s := by
  induction φ generalizing r s with
  | mem i j => simp only [bd] at h; simp only [ren]; rw [h i (by omega), h j (by omega)]
  | eq i j => simp only [bd] at h; simp only [ren]; rw [h i (by omega), h j (by omega)]
  | bot => rfl
  | imp φ ψ h1 h2 =>
    simp only [bd] at h
    simp only [ren]; rw [h1 fun i hi => h i (by omega), h2 fun i hi => h i (by omega)]
  | all φ ih =>
    simp only [bd] at h
    simp only [ren]
    rw [ih]
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp only [up, cons]; rw [h i (by omega)]

theorem up_id : up id = id := by funext n; cases n <;> rfl

theorem ren_id (φ : Fml) : φ.ren id = φ := by
  induction φ with
  | all φ ih => simp only [ren, up_id, ih]
  | imp φ ψ h1 h2 => simp only [ren, h1, h2]
  | _ => rfl

theorem ren_ren (φ : Fml) (r s : Nat → Nat) : (φ.ren r).ren s = φ.ren fun n => s (r n) := by
  induction φ generalizing r s with
  | all φ ih =>
    simp only [ren, ih]; congr 2; funext n; cases n <;> rfl
  | imp φ ψ h1 h2 => simp only [ren, h1, h2]
  | _ => rfl

end Fml

open Fml

/-! ### Semantics -/

section
variable {V : Type _} (E : V → V → Prop)

def Sat : (Nat → V) → Fml → Prop
  | v, .mem i j => E (v i) (v j)
  | v, .eq i j => v i = v j
  | _, .bot => False
  | v, .imp φ ψ => Sat v φ → Sat v ψ
  | v, .all φ => ∀ x, Sat (cons x v) φ

theorem sat_ren (v : Nat → V) (r : Nat → Nat) (φ : Fml) :
    Sat E v (φ.ren r) ↔ Sat E (fun n => v (r n)) φ := by
  induction φ generalizing v r with
  | all φ ih =>
    refine forall_congr' fun x => ?_
    rw [ih]
    have : (fun n => cons x v (up r n)) = cons x fun n => v (r n) := by
      funext n; cases n <;> rfl
    rw [this]
  | imp φ ψ h1 h2 => simp only [ren, Sat, h1, h2]
  | _ => exact Iff.rfl

/-- A structure is a model if the axioms hold under every valuation:
free variables of an axiom are read universally. -/
def Models (T : Fml → Prop) : Prop := ∀ φ, T φ → ∀ v, Sat E v φ
end

/-! ### Natural deduction -/

/-- `Prf T Γ φ`: `φ` is derivable from the axioms `T` and the hypotheses `Γ`. -/
inductive Prf (T : Fml → Prop) : List Fml → Fml → Prop where
  | ax {Γ φ} (r : Nat → Nat) : T φ → Prf T Γ (φ.ren r)
  | hyp {Γ φ} : φ ∈ Γ → Prf T Γ φ
  | impI {Γ φ ψ} : Prf T (φ :: Γ) ψ → Prf T Γ (.imp φ ψ)
  | impE {Γ φ ψ} : Prf T Γ (.imp φ ψ) → Prf T Γ φ → Prf T Γ ψ
  | raa {Γ φ} : Prf T (neg φ :: Γ) .bot → Prf T Γ φ
  | allI {Γ φ} : Prf T (Γ.map (ren Nat.succ)) φ → Prf T Γ (.all φ)
  | allE {Γ φ} (j : Nat) : Prf T Γ (.all φ) → Prf T Γ (φ.inst j)
  | eqI {Γ} (i : Nat) : Prf T Γ (.eq i i)
  | eqE {Γ i j} (φ : Fml) : Prf T Γ (.eq i j) → Prf T Γ (φ.inst i) → Prf T Γ (φ.inst j)

theorem sat_inst {V : Type _} (E : V → V → Prop) (v : Nat → V) (φ : Fml) (j : Nat) :
    Sat E v (φ.inst j) ↔ Sat E (cons (v j) v) φ := by
  rw [sat_ren]
  have : (fun n => v (cons j id n)) = cons (v j) v := by funext n; cases n <;> rfl
  rw [this]

theorem Prf.sound {T : Fml → Prop} {Γ φ} (h : Prf T Γ φ) {V : Type _} {E : V → V → Prop}
    (M : Models E T) : ∀ v, (∀ ψ ∈ Γ, Sat E v ψ) → Sat E v φ := by
  induction h with
  | ax r h => intro v _; rw [sat_ren]; exact M _ h _
  | hyp h => intro v hv; exact hv _ h
  | impI _ ih =>
    intro v hv hφ
    exact ih v fun ψ hψ => by
      cases hψ with
      | head => exact hφ
      | tail _ h => exact hv _ h
  | impE _ _ h1 h2 => intro v hv; exact h1 v hv (h2 v hv)
  | raa _ ih =>
    intro v hv
    refine Classical.byContradiction fun hn => ih v fun ψ hψ => ?_
    cases hψ with
    | head => exact hn
    | tail _ h => exact hv _ h
  | allI _ ih =>
    intro v hv x
    refine ih _ fun ψ hψ => ?_
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hψ
    rw [sat_ren]; exact hv _ hχ
  | allE j _ ih => intro v hv; rw [sat_inst]; exact ih v hv _
  | eqI i => intro v _; exact rfl
  | eqE φ _ _ h1 h2 =>
    intro v hv
    have e : v _ = v _ := h1 v hv
    have := h2 v hv
    rw [sat_inst] at this ⊢
    rwa [← e]

/-! ### Admissible rules -/

namespace Prf
variable {T : Fml → Prop}

/-- A proof from the axioms `T` is a proof from more axioms. -/
theorem mono {T' : Fml → Prop} (hT : ∀ φ, T φ → T' φ) {Γ φ} (h : Prf T Γ φ) : Prf T' Γ φ := by
  induction h with
  | ax r h => exact .ax r (hT _ h)
  | hyp h => exact .hyp h
  | impI _ ih => exact .impI ih
  | impE _ _ ih ih' => exact .impE ih ih'
  | raa _ ih => exact .raa ih
  | allI _ ih => exact .allI ih
  | allE j _ ih => exact .allE j ih
  | eqI i => exact .eqI i
  | eqE φ _ _ ih ih' => exact .eqE φ ih ih'

theorem weak {Γ Δ : List Fml} {φ} (h : Prf T Γ φ) (s : ∀ ψ ∈ Γ, ψ ∈ Δ) : Prf T Δ φ := by
  induction h generalizing Δ with
  | ax r h => exact .ax r h
  | hyp h => exact .hyp (s _ h)
  | impI _ ih => exact .impI (ih fun ψ h => by
      cases h with
      | head => exact .head _
      | tail _ h => exact .tail _ (s _ h))
  | impE _ _ h1 h2 => exact .impE (h1 s) (h2 s)
  | raa _ ih => exact .raa (ih fun ψ h => by
      cases h with
      | head => exact .head _
      | tail _ h => exact .tail _ (s _ h))
  | allI _ ih => exact .allI (ih fun ψ h => by
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 h
      exact List.mem_map.2 ⟨χ, s _ hχ, rfl⟩)
  | allE j _ ih => exact .allE j (ih s)
  | eqI i => exact .eqI i
  | eqE φ _ _ h1 h2 => exact .eqE φ (h1 s) (h2 s)

theorem inst_ren (φ : Fml) (r : Nat → Nat) (j : Nat) :
    (φ.inst j).ren r = (φ.ren (up r)).inst (r j) := by
  show (φ.ren _).ren r = (φ.ren _).ren _
  rw [ren_ren, ren_ren]; congr 1; funext n; cases n <;> rfl

theorem rename {Γ φ} (h : Prf T Γ φ) (r : Nat → Nat) : Prf T (Γ.map (ren r)) (φ.ren r) := by
  induction h generalizing r with
  | ax s h => rw [ren_ren]; exact .ax _ h
  | hyp h => exact .hyp (List.mem_map.2 ⟨_, h, rfl⟩)
  | impI _ ih => exact .impI (ih r)
  | impE _ _ h1 h2 => exact .impE (h1 r) (h2 r)
  | raa _ ih => exact .raa (ih r)
  | @allI Γ φ _ ih =>
    refine .allI ?_
    have := ih (up r)
    rw [List.map_map] at this ⊢
    have e : (ren (up r) ∘ ren Nat.succ) = (ren Nat.succ ∘ ren r) := by
      funext ψ; simp only [Function.comp, ren_ren]; rfl
    rwa [e] at this
  | allE j _ ih => rw [inst_ren]; exact .allE _ (ih r)
  | eqI i => exact .eqI _
  | eqE φ _ _ h1 h2 =>
    have := h2 r
    rw [inst_ren] at this ⊢
    exact .eqE _ (h1 r) this

/-- Generalization on a variable that is fresh for the hypotheses and the formula. -/
theorem gen {Γ : List Fml} {φ : Fml} {c : Nat} (h : Prf T Γ (φ.inst c))
    (hΓ : ∀ ψ ∈ Γ, ψ.bd ≤ c) (hφ : φ.bd ≤ c + 1) : Prf T Γ (.all φ) := by
  refine .allI ?_
  have := h.rename fun n => if n = c then 0 else n + 1
  have e1 : Γ.map (ren fun n => if n = c then 0 else n + 1) = Γ.map (ren Nat.succ) :=
    List.map_congr_left fun ψ hψ => ren_congr ψ fun i hi => by
      have := hΓ ψ hψ
      show (if i = c then 0 else i + 1) = i + 1
      split <;> omega
  have e2 : (φ.inst c).ren (fun n => if n = c then 0 else n + 1) = φ := by
    rw [ren_ren]
    refine (ren_congr (s := id) φ fun i hi => ?_).trans (ren_id φ)
    cases i with
    | zero => simp [cons]
    | succ i =>
      show (if i = c then 0 else i + 1) = i + 1
      split <;> omega
  rwa [e1, e2] at this

theorem exf {Γ φ} (h : Prf T Γ .bot) : Prf T Γ φ := .raa (h.weak fun _ h => .tail _ h)

theorem cut {Γ φ ψ} (h : Prf T (φ :: Γ) ψ) (h' : Prf T Γ φ) : Prf T Γ ψ := .impE (.impI h) h'
end Prf

end TTinZFC
