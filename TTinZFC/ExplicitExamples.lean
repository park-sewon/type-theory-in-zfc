import TTinZFC.Print
/-! # Explicit ZFC proofs, printed and checked -/

namespace TTinZFC.ExplicitExamples
open Tm

/-- `⊢ ⋆ : 1`. -/
def starProof : Pf := Explicit.ruleStar.pf

#eval check starProof [] (stmt [] (.tm star unit))
#eval (starProof.steps, starProof.lemmas, Print.stepsByLemma starProof)
#eval IO.println (Print.pf starProof)

/-- The spike's library, for comparison: the lemmas `star.uniq` and `unit.uniq` as well. -/
def spikeLib : Pf :=
  (Thm.cut (Γ := []) (Thm.lem "star.uniq" Explicit.starUniq)
    (Thm.cut (Thm.lem "unit.uniq" Explicit.unitUniq) (Thm.wk (Δ := []) (by simp) Explicit.ruleStar))).pf

#eval (spikeLib.steps, Print.stepsByLemma spikeLib)

#print axioms translate_check

end TTinZFC.ExplicitExamples
