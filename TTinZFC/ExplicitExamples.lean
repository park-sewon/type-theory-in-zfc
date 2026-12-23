import TTinZFC.Print
import TTinZFC.Lib
import TTinZFC.CwF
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

/-- Check a closed proof, and count its steps. -/
def chk {φ : Fml} (t : Thm [] φ) : Bool × Nat := (check t.pf [] φ, t.pf.steps)

section
open Cat CwF
/-! The category of sets: the laws at `{∅}`, checked. -/
#eval chk (EqH.id_comp (bang unit))
#eval chk (EqH.comp_id (bang unit))
#eval chk (EqH.assoc (bang unit) (id unit) (bang unit))
#eval chk (EqH.comp_congr (FEq.refl _ _ : EqH (id unit) (id unit)) (bang_uniq (id unit)))
#eval chk (bang_uniq (comp (id unit) (bang unit)))

/-! The category with families: `1.1`, with `p`, `q`, `⟨id, ⋆⟩`, and the laws. -/
def one1 : Obj := ext unit (Unit unit)
def idStar : Hom unit one1 := pair (id unit) ((star unit).conv (FEq.symm (Ty.sub_id _)))
#eval chk one1.ex
#eval chk (EqH.pair_pq (Unit unit))
#eval chk (EqH.p_pair (id unit) ((star unit).conv (FEq.symm (Ty.sub_id (Unit unit)))))
#eval chk (q_pair' (id unit) ((star unit).conv (FEq.symm (Ty.sub_id (Unit unit)))))
#eval chk (EqH.pair_comp (id unit) ((star unit).conv (FEq.symm (Ty.sub_id (Unit unit)))) (bang one1))
#eval chk (unit_eta (q (Unit unit)).ex ((q (Unit unit)).mem.congrTy (Unit_sub (p (Unit unit)))))
#eval chk (Unit_sub idStar)
#eval chk (emptyU one1).mem
#eval chk (unitU one1).mem
end

#print axioms translate_check

end TTinZFC.ExplicitExamples
