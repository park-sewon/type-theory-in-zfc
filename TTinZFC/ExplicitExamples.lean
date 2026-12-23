import TTinZFC.Print
import TTinZFC.Lib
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

open Lib in
/-- The library, with the schemas at `x = y`; checked, with its steps per lemma. -/
def libProof : Thm [] (fml% ⊥ → ⊥) := by
  zintro h
  zhave l0 := graph (fml%[x, y] x = y)
  zhave l1 := fstPair
  zhave l2 := sndPair
  zhave l3 := prodUniq
  zhave l4 := oneUniq
  zhave l5 := oneEx
  zexact h

#eval check libProof.pf [] (fml% ⊥ → ⊥)
#eval (libProof.pf.steps, Print.stepsByLemma libProof.pf)

#print axioms translate_check

end TTinZFC.ExplicitExamples
