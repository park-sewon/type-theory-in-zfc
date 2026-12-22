import TTinZFC.Print
/-! # Explicit ZFC proofs, printed and checked -/

namespace TTinZFC.ExplicitExamples
open Tm

/-- `⊢ ⋆ : 1`. -/
def starProof : Pf := (translate (Der.star)).getD (.eqI 0)

#eval check starProof [] (stmt [] (.tm star unit))
#eval (starProof.steps, Print.stepsByLemma starProof)
#eval IO.println (Print.pf starProof)

#print axioms translate_check

end TTinZFC.ExplicitExamples
