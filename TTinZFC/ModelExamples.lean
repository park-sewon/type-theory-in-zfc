import TTinZFC.Model
import TTinZFC.Print
/-! # The interpretation in the category with families: derivations, translated and checked -/

namespace TTinZFC.ModelExamples
open Model

/-- `⊢ ⋆ : 1`. -/
def dStar : Der [] (.tm .star .unit) := .star
/-- `x : 1 ⊢ x ≡ ⋆ : 1`. -/
def dEta : Der [.unit] (.eqtm (.var 0) .star .unit) := .unitEta (.var (.el .unit))
/-- `⊢ ⋆ : 1` again: `x : 1, y : 1 ⊢ x : 1` by `var` and `wk`; then `sub` with `⋆` twice (for the
first, `⋆` weakened by `wk`). -/
def dSubWk : Der [] (.tm .star .unit) :=
  .sub (.sub (.wk (.wk (.el .unit) (.el .unit)) (.var (.el .unit))) (.wk (.el .unit) .star)) .star

/-- `⊢ λx:1. x : Π x:1. 1`. -/
def dLam : Der [] (.tm (.lam .unit (.var 0)) (.pi .unit .unit)) := .lam (.el .unit) (.var (.el .unit))
/-- `⊢ (λx:1. x) ⋆ ≡ ⋆ : 1`. -/
def dBeta : Der [] (.eqtm (.app (.lam .unit (.var 0)) .star) .star .unit) :=
  .beta (.var (.el .unit)) .star
/-- `f : Π x:1. 1 ⊢ λx:1. f x ≡ f : Π x:1. 1`. -/
def dEtaPi : Der [.pi .unit .unit]
    (.eqtm (.lam .unit (.app (.var 1) (.var 0))) (.var 0) (.pi .unit .unit)) :=
  .eta (.var (.pi (.el .unit) (.el (.wk (.el .unit) .unit))))

/-- Whether the proof of a derivation checks, and its steps and lemmas. -/
def report {Γ : List Raw} {j : J} (d : Der Γ j) : Option (Bool × Nat × Nat) :=
  (proof d).map fun t => (check t.pf [] (judg Γ j), t.pf.steps, t.pf.lemmas)

#eval report dStar
#eval report dEta
#eval report dSubWk
#eval report dLam
#eval report dBeta
#eval report dEtaPi

#eval (proof dStar).map fun t => Print.stepsByLemma t.pf

/-- The substitution lemma under a binder: `(λy:1. x)[⋆/x]`, in the empty context. -/
def substLam := instLemma (Γ := []) (A := .unit) (a := .star) ⟨CwF.Emp_fun _, CwF.star_into _⟩
  (.lam .unit (.var 1))
/-- Whether a closed theorem's proof checks, and its steps. -/
def thmReport {φ : Fml} (t : Thm [] φ) : Bool × Nat := (check t.pf [] φ, t.pf.steps)
#eval thmReport substLam

#print axioms proof_check

end TTinZFC.ModelExamples
