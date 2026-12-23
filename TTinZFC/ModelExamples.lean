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
/-- `⊢ Π x:1. 1 type`. -/
def dPi : Der [] (.ty (.pi .unit .unit)) := .pi (.el .unit) (.el (.wk (.el .unit) .unit))
/-- `f : Π x:1. 1 ⊢ λx:1. f x ≡ f : Π x:1. 1`. -/
def dEtaPi : Der [.pi .unit .unit]
    (.eqtm (.lam .unit (.app (.var 1) (.var 0))) (.var 0) (.pi .unit .unit)) :=
  .eta (.el (.wk dPi .unit)) (.el (.wk (.el (.wk dPi .unit)) (.wk dPi .unit))) (.var dPi)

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

/-! ### Printed proofs -/

/-- `⟦t⟧`, printed as `y = ⟦t⟧(x)`. -/
def named (t : Raw) (s : String) : Print.Tmpl := ⟨den t, 3, .defn 1 fun v => s!"⟦{s}⟧({v[0]!})"⟩
def idLam : Raw := .lam .unit (.var 0)
def abbrevs : List Print.Tmpl :=
  [named (.app idLam .star) "(λx:1. x) ⋆", named idLam "λx:1. x", named (.pi .unit .unit) "Π x:1. 1",
    ⟨Cat.In (ctx [.unit]), 2, .prop fun v => s!"{v[0]!} ∈ ⟦x:1⟧"⟩]

/-- Print the summary of the proof of a derivation. -/
def summary {Γ : List Raw} {j : J} (d : Der Γ j) : IO Unit :=
  match proof d with
  | some t => IO.println (Print.summary abbrevs t.pf)
  | none => IO.println "outside the fragment"

#eval summary dStar
#eval summary dLam
#eval summary dBeta

/-- Print the readable proof of a derivation, with the lemmas `shown` and their proofs. -/
def readable {Γ : List Raw} {j : J} (shown : List String) (d : Der Γ j) : IO Unit :=
  match proof d with
  | some t => IO.println (Print.readable abbrevs shown t.pf)
  | none => IO.println "outside the fragment"

#eval readable ["lam.fun", "lam.into"] dLam
#eval readable [] dStar

#print axioms proof_check
#print axioms Model.interpretation

end TTinZFC.ModelExamples
