import TTinZFC.Main
import TTinZFC.Tactic
/-!
# Explicit ZFC proofs from derivations

`translate` turns a derivation of the fragment `InFrag` into a ZFC proof of `stmt Γ j`, without
completeness and without models. For now the fragment is `⊢ ⋆ : 1` only.

The proof is made of named lemmas: for `⋆` and `1`, that `tr` defines exactly one set, and for the
rule, its `stmt`.
-/

namespace TTinZFC
open Fml

/-- `GU(u)`, as a formula with a parameter. -/
def GUf : F 1 := ⟨fGU, by
  simp [fGU, fUp, fEmp, fSuc, fPair, bd, Fml.and, Fml.ex, Fml.iff, Fml.or, Fml.ren, pl, up, cons]⟩

@[zsimp] theorem fGU_at (i k : Nat) : fGU.ren (pl [i] k) = GUf.ap [i] := by
  unfold F.ap; apply ren_congr; intro n h
  have : n = 0 := by have := GUf.bd; simp only [GUf] at this; omega
  subst this; rfl

namespace Explicit
open Tac

/-- `⋆ = {z | ⊥}` exists: separation with `⊥`, from any set. -/
def starEx : Thm [] (fml% ∃ e, ∀ z, z ∈ e ↔ ⊥) := by
  zobtain ⟨e, he⟩ := Thm.ax (.sep .bot) [0]
  zexists e
  zintro z
  zsplit
  · zintro h; zobtain ⟨_, h'⟩ := he z h; zexact h'
  · zintro h; zexfalso; zexact h

/-- `⋆` is unique: extensionality. -/
def starUniq : Thm [] (fml% ∀ a, ∀ b, (∀ z, z ∈ a ↔ ⊥) → (∀ z, z ∈ b ↔ ⊥) → a = b) := by
  zintro a b ha hb
  zapply Thm.ax .ext [a, b]
  zintro z; zsplit
  · zintro h; zexfalso; zexact ha z h
  · zintro h; zexfalso; zexact hb z h

/-- `1 = {z | z = ∅}` exists: it is `{e, e}` for the empty set `e`. -/
def unitEx : Thm [] (fml% ∃ o, ∀ z, z ∈ o ↔ ∀ w, w ∉ z) := by
  zobtain ⟨e, he⟩ := Thm.lem "star.ex" starEx
  zobtain ⟨o, ho⟩ := Thm.ax .pair [e, e]
  zexists o
  zintro z; zsplit
  · -- `z ∈ o`, so `z = e`, which is empty
    zintro hz w hw
    zcases ho z hz with h1 h2
    · zhave hwe : fml% w ∈ e
      · zrw h1 using fml%[v] w ∈ v
        zexact hw
      zexact he w hwe
    · zhave hwe : fml% w ∈ e
      · zrw h2 using fml%[v] w ∈ v
        zexact hw
      zexact he w hwe
  · -- `z` is empty, so `z = e` by extensionality
    zintro hz
    zapply ho z
    zleft
    zapply Thm.ax .ext [z, e]
    zintro v; zsplit
    · zintro h; zexfalso; zexact hz v h
    · zintro h; zexfalso; zexact he v h

/-- `1` is unique: extensionality. -/
def unitUniq : Thm [] (fml% ∀ a, ∀ b, (∀ z, z ∈ a ↔ ∀ w, w ∉ z) →
    (∀ z, z ∈ b ↔ ∀ w, w ∉ z) → a = b) := by
  zintro a b ha hb
  zapply Thm.ax .ext [a, b]
  zintro z; zsplit
  · zintro h; zapply hb z; zexact ha z h
  · zintro h; zapply ha z; zexact hb z h

/-- The rule `⊢ ⋆ : 1`, in normal form. -/
def ruleStar' : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∃ y, (∀ z, z ∈ y ↔ ⊥) ∧
    ∃ o, (∀ z, z ∈ o ↔ ∀ w, w ∉ z) ∧ y ∈ o) := by
  zintro u hu
  zobtain ⟨y, hy⟩ := Thm.lem "star.ex" starEx
  zobtain ⟨o, ho⟩ := Thm.lem "unit.ex" unitEx
  zexists y; zsplit
  · zexact hy
  · zexists o; zsplit
    · zexact ho
    · zapply ho y; zintro w hw; zexact hy w hw

/-- The rule `⊢ ⋆ : 1`. -/
def ruleStar : Thm [] (stmt [] (.tm .star .unit)) :=
  .cast (by simp only [stmt, close, body, tr, inT, setOf, fEmp, List.length_nil, zsimp])
    (Thm.lem "rule.star" ruleStar')

end Explicit

/-! ### The fragment, and the translation -/

/-- The derivations that are translated. -/
inductive InFrag : {Γ : List Tm} → {j : J} → Der Γ j → Prop
  | star : InFrag .star

/-- **The translation of derivations into ZFC proofs.** It is `none` outside the fragment. -/
def translate {Γ : List Tm} {j : J} : Der Γ j → Option (Thm [] (stmt Γ j))
  | .star => some Explicit.ruleStar
  | _ => none

/-- A proof that is a `Thm` checks. -/
theorem Thm.check_ok {φ : Fml} (t : Thm [] φ) : check t.pf [] φ = true :=
  decide_eq_true (t.ok _)

/-- **The translation of a derivation of the fragment checks.** -/
theorem translate_check {Γ : List Tm} {j : J} {d : Der Γ j} (h : InFrag d) :
    ∃ t, translate d = some t ∧ check t.pf [] (stmt Γ j) = true := by
  cases h
  exact ⟨_, rfl, Thm.check_ok _⟩

/-- So a derivation of the fragment gives a ZFC proof, explicitly. -/
theorem interpretation_explicit {Γ : List Tm} {j : J} {d : Der Γ j} (h : InFrag d) :
    Prf ZFC [] (stmt Γ j) :=
  have ⟨_, _, hc⟩ := translate_check h
  check_sound hc

end TTinZFC
