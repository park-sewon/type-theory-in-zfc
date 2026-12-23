import TTinZFC.Translation
import TTinZFC.Print
/-! # Derivations, translated into ZFC and checked

Derivations in the annotated syntax (`TypeTheory.lean`), translated by `proof` (`Translation.lean`).
`report d` says whether the proof of `d` checks, with its steps and lemmas, as `checkSize` counts
them (`Proof.lean`). -/

namespace TTinZFC.ModelExamples
open Raw

/-- Whether the proof of a derivation checks, and its steps and lemmas. -/
def report {Γ : List Raw} {j : J} (d : Der Γ j) : Bool × Nat × Nat :=
  let t := proof d
  checkSize t.pf [] (judg Γ j)

/-- `⊢ ⋆ : 1`. -/
def dStar : Der [] (.tm star unit) := .star
/-- `x : 1 ⊢ x ≡ ⋆ : 1`. -/
def dEta : Der [unit] (.eqtm (var 0) star unit) := .unitEta (.var (.el .unit))
/-- `⊢ ⋆ : 1` again: `x : 1, y : 1 ⊢ x : 1` by `var` and `wk`; then `sub` with `⋆` twice (for the
first, `⋆` weakened by `wk`). -/
def dSubWk : Der [] (.tm star unit) :=
  .sub (.sub (.wk (.wk (.el .unit) (.el .unit)) (.var (.el .unit))) (.wk (.el .unit) .star)) .star

/-- `⊢ λx:1. x : Π x:1. 1`. -/
def dLam : Der [] (.tm (lam unit unit (var 0)) (pi unit unit)) := .lam (.el .unit) (.var (.el .unit))
/-- `⊢ (λx:1. x) ⋆ ≡ ⋆ : 1`. -/
def dBeta : Der [] (.eqtm (app unit unit (lam unit unit (var 0)) star) star unit) :=
  .beta (.var (.el .unit)) .star
/-- `⊢ Π x:1. 1 type`. -/
def dPi : Der [] (.ty (pi unit unit)) := .pi (.el .unit) (.el (.wk (.el .unit) .unit))
/-- `f : Π x:1. 1 ⊢ λx:1. f x ≡ f : Π x:1. 1`. -/
def dEtaPi : Der [pi unit unit]
    (.eqtm (lam unit unit (app unit unit (var 1) (var 0))) (var 0) (pi unit unit)) :=
  .eta (.el (.wk dPi .unit)) (.el (.wk (.el (.wk dPi .unit)) (.wk dPi .unit))) (.var dPi)

#eval report dStar
#eval report dEta
#eval report dSubWk
#eval report dLam
#eval report dBeta
#eval report dEtaPi

#eval Print.stepsByLemma (proof dStar).pf

/-! ### Polymorphism and identity types

In the contexts below the head is variable `0`; `A : Type` is the last entry. -/

/-- Contexts `[univ]`, `[A, univ]`, `[A, A, univ]`, `[Id A x y, A, A, univ]`. -/
def tyA1 : Der [univ] (.ty (var 0)) := .el (.var .univ)
def tyA2 : Der [var 0, univ] (.ty (var 1)) := .wk tyA1 tyA1
def tyA3 : Der [var 1, var 0, univ] (.ty (var 2)) := .wk tyA2 tyA2
def x3 : Der [var 1, var 0, univ] (.tm (var 1) (var 2)) := .wk tyA2 (.var tyA1)
def y3 : Der [var 1, var 0, univ] (.tm (var 0) (var 2)) := .var tyA2
def tyI3 : Der [var 1, var 0, univ] (.ty (id (var 2) (var 1) (var 0))) := .id tyA3 x3 y3

/-- (a) `⊢ λA:Type. λx:A. x : Π A:Type. Π x:A. A`. -/
def dPolyId : Der [] (.tm (lam univ (pi (var 0) (var 1)) (lam (var 0) (var 1) (var 0)))
    (pi univ (pi (var 0) (var 1)))) :=
  .lam .univ (.lam tyA1 (.var tyA1))

/-- `Id A y x`, in the context `[p : Id A x y, y : A, x : A, A : Type]`. -/
abbrev Iyx : Raw := id (var 3) (var 1) (var 2)
abbrev symmTy3 : Raw := pi (id (var 2) (var 1) (var 0)) Iyx
abbrev symmTy2 : Raw := pi (var 1) symmTy3
abbrev symmTy1 : Raw := pi (var 0) symmTy2

/-- (b) Symmetry: `⊢ λA. λx. λy. λp. refl : Π A:Type. Π x y:A. Id A x y → Id A y x`, by reflection
of `p` and congruence of `Id`. -/
def dSymm : Der [] (.tm
    (lam univ symmTy1 (lam (var 0) symmTy2 (lam (var 1) symmTy3
      (lam (id (var 2) (var 1) (var 0)) Iyx (refl (var 3) (var 1))))))
    (pi univ symmTy1)) :=
  have tyA4 : Der [id (var 2) (var 1) (var 0), var 1, var 0, univ] (.ty (var 3)) := .wk tyI3 tyA3
  have x4 := Der.wk tyI3 x3
  have y4 := Der.wk tyI3 y3
  have e : Der [id (var 2) (var 1) (var 0), var 1, var 0, univ] (.eqtm (var 2) (var 1) (var 3)) :=
    .reflect (.var tyI3) x4 y4
  have body : Der [id (var 2) (var 1) (var 0), var 1, var 0, univ] (.tm (refl (var 3) (var 1)) Iyx) :=
    .conv (.refl y4) (.idEq (.rflTy tyA4) (.rfl y4) (.sym e))
  .lam .univ (.lam tyA1 (.lam tyA2 (.lam tyI3 body)))

/-- The context `[Id A x y, A, A, A → Type, Type]` of transport. -/
abbrev Γt : List Raw := [id (var 3) (var 1) (var 0), var 2, var 1, pi (var 0) univ, univ]
/-- The types of transport under its binders, from inside: `B x → B y`, `Id A x y → B x → B y`,
…, `Π B:A → Type. Π x y:A. Id A x y → B x → B y`. -/
abbrev P6 : Raw := pi (app (var 4) univ (var 3) (var 2)) (app (var 5) univ (var 4) (var 2))
abbrev P5 : Raw := pi (id (var 3) (var 1) (var 0)) P6
abbrev P4 : Raw := pi (var 2) P5
abbrev P3 : Raw := pi (var 1) P4
abbrev P2 : Raw := pi (pi (var 0) univ) P3
/-- The terms of transport under its binders, from inside: `λb. b`, `λp. λb. b`, …. -/
abbrev t6 : Raw := lam (app (var 4) univ (var 3) (var 2)) (app (var 5) univ (var 4) (var 2)) (var 0)
abbrev t5 : Raw := lam (id (var 3) (var 1) (var 0)) P6 t6
abbrev t4 : Raw := lam (var 2) P5 t5
abbrev t3 : Raw := lam (var 1) P4 t4
abbrev t2 : Raw := lam (pi (var 0) univ) P3 t3

/-- (c) Transport: `⊢ λA. λB. λx. λy. λp. λb. b : Π A:Type. Π B:A → Type. Π x y:A. Id A x y →
B x → B y`, by reflection of `p` and congruence of `B`. -/
def dTransport : Der [] (.tm (lam univ P2 t2) (pi univ P2)) :=
  have u1 : Der [univ] (.ty univ) := .wk .univ .univ
  have tyF : Der [univ] (.ty (pi (var 0) univ)) := .pi tyA1 (.wk tyA1 u1)
  have tA2 : Der [pi (var 0) univ, univ] (.ty (var 1)) := .wk tyF tyA1
  have tA3 : Der [var 1, pi (var 0) univ, univ] (.ty (var 2)) := .wk tA2 tA2
  have tA4 : Der [var 2, var 1, pi (var 0) univ, univ] (.ty (var 3)) := .wk tA3 tA3
  have x4 : Der [var 2, var 1, pi (var 0) univ, univ] (.tm (var 1) (var 3)) := .wk tA3 (.var tA2)
  have y4 : Der [var 2, var 1, pi (var 0) univ, univ] (.tm (var 0) (var 3)) := .var tA3
  have tI4 := Der.id tA4 x4 y4
  have tA5 : Der Γt (.ty (var 4)) := .wk tI4 tA4
  have x5 : Der Γt (.tm (var 2) (var 4)) := .wk tI4 x4
  have y5 : Der Γt (.tm (var 1) (var 4)) := .wk tI4 y4
  have B5 : Der Γt (.tm (var 3) (pi (var 4) univ)) := .wk tI4 (.wk tA3 (.wk tA2 (.var tyF)))
  have u5 : Der Γt (.ty univ) := .wk tI4 (.wk tA3 (.wk tA2 (.wk tyF u1)))
  have tA6 : Der (var 4 :: Γt) (.ty (var 5)) := .wk tA5 tA5
  have u6 : Der (var 4 :: Γt) (.ty univ) := .wk tA5 u5
  have Bx : Der Γt (.tm (app (var 4) univ (var 3) (var 2)) univ) := .app tA5 u6 B5 x5
  have Bz : Der (var 4 :: Γt) (.tm (app (var 5) univ (var 4) (var 0)) univ) :=
    .app tA6 (.wk tA6 u6) (.wk tA5 B5) (.var tA5)
  have e : Der Γt (.eqty (app (var 4) univ (var 3) (var 2)) (app (var 4) univ (var 3) (var 1))) :=
    .elEq (.cong Bz x5 y5 (.reflect (.var tI4) x5 y5))
  .lam .univ (.lam tyF (.lam tA2 (.lam tA3 (.lam tI4 (.lam (.el Bx)
    (.conv (.var (.el Bx)) (.wk (.el Bx) e)))))))

#eval report dPolyId
#eval report dSymm
#eval report dTransport

/-! ## The type `2` -/

/-- (d) `⊢ λp. ⋆ : Id 2 tt ff → 0`: under `p : Id 2 tt ff`, reflection gives `tt ≡ ff`, so
`1 ≡ ite tt 1 0 ≡ ite ff 1 0 ≡ 0` by congruence of `ite x 1 0`, and `⋆ : 0`. -/
def dTtNeFf : Der [] (.tm (lam (id bool tt ff) empty star) (pi (id bool tt ff) empty)) :=
  have I : Der [] (.ty (id bool tt ff)) := .id (.el .bool) .tt .ff
  have w : ∀ {j}, Der [] j → Der [id bool tt ff] (j.map wk) := .wk I
  have r : Der [id bool tt ff] (.eqtm tt ff bool) := .reflect (.var I) (w .tt) (w .ff)
  have b : Der [id bool tt ff] (.ty bool) := .el (w .bool)
  have bb : Der [bool, id bool tt ff] (.ty bool) := .wk b b
  have U : Der [bool, bool, id bool tt ff] (.ty univ) := .wk bb (.wk b (w .univ))
  have U' : Der [bool, id bool tt ff] (.ty univ) := .wk b (w .univ)
  have C : Der [bool, id bool tt ff] (.tm (ite univ (var 0) unit empty) univ) :=
    .ite (C := univ) U (.var b) (.wk b (w .unit)) (.wk b (w .empty))
  have e1 : Der [id bool tt ff] (.eqtm (ite univ tt unit empty) unit univ) :=
    .iteT (C := univ) U' (w .unit) (w .empty)
  have e2 : Der [id bool tt ff] (.eqtm (ite univ ff unit empty) empty univ) :=
    .iteF (C := univ) U' (w .unit) (w .empty)
  have e : Der [id bool tt ff] (.eqtm unit empty univ) :=
    .tr (.sym e1) (.tr (.cong C (w .tt) (w .ff) r) e2)
  .lam I (.conv (w .star) (.elEq e))

#eval report dTtNeFf

/-- `A : Type ⊢ A → A : Type`, by `piU`. -/
def dPiU : Der [univ] (.tm (pi (var 0) (var 1)) univ) :=
  .piU (.var .univ) (.wk tyA1 (.var .univ))

#eval report dPiU

/-! ## `Σ` -/

/-- `Σ x:A. B x`, in the context `[B : A → Type, A : Type]`. -/
abbrev sigAB : Raw := sig (var 1) (app (var 2) univ (var 1) (var 0))
/-- `fst p`, in the context `[p : Σ x:A. B x, B, A]`. -/
abbrev fstP : Raw := fst (var 2) (app (var 3) univ (var 2) (var 0)) (var 0)

/-- (e) The first projection: `⊢ λA. λB. λp. fst p : Π A:Type. Π B:A → Type. (Σ x:A. B x) → A`. -/
def dFst : Der [] (.tm
    (lam univ (pi (pi (var 0) univ) (pi sigAB (var 2)))
      (lam (pi (var 0) univ) (pi sigAB (var 2)) (lam sigAB (var 2) fstP)))
    (pi univ (pi (pi (var 0) univ) (pi sigAB (var 2))))) :=
  have u1 : Der [univ] (.ty univ) := .wk .univ .univ
  have tyF : Der [univ] (.ty (pi (var 0) univ)) := .pi tyA1 (.wk tyA1 u1)
  have tA2 : Der [pi (var 0) univ, univ] (.ty (var 1)) := .wk tyF tyA1
  have tA3 : Der [var 1, pi (var 0) univ, univ] (.ty (var 2)) := .wk tA2 tA2
  have u3 : Der [var 1, pi (var 0) univ, univ] (.ty univ) := .wk tA2 (.wk tyF u1)
  have B3 : Der [var 1, pi (var 0) univ, univ] (.tm (var 1) (pi (var 2) univ)) :=
    .wk tA2 (.var tyF)
  have Bx : Der [var 1, pi (var 0) univ, univ] (.tm (app (var 2) univ (var 1) (var 0)) univ) :=
    .app tA3 (.wk tA3 u3) B3 (.var tA2)
  have tyS : Der [pi (var 0) univ, univ] (.ty sigAB) := .sig tA2 (.el Bx)
  -- the premises of `fst`, in the context `[p : Σ x:A. B x, B, A]`
  have tA3' : Der [sigAB, pi (var 0) univ, univ] (.ty (var 2)) := .wk tyS tA2
  have tA4 : Der [var 2, sigAB, pi (var 0) univ, univ] (.ty (var 3)) := .wk tA3' tA3'
  have u4 : Der [var 2, sigAB, pi (var 0) univ, univ] (.ty univ) := .wk tA3' (.wk tyS (.wk tyF u1))
  have B4 : Der [var 2, sigAB, pi (var 0) univ, univ] (.tm (var 2) (pi (var 3) univ)) :=
    .wk tA3' (.wk tyS (.var tyF))
  have Bx4 : Der [var 2, sigAB, pi (var 0) univ, univ]
      (.tm (app (var 3) univ (var 2) (var 0)) univ) :=
    .app tA4 (.wk tA4 u4) B4 (.var tA3')
  .lam .univ (.lam tyF (.lam tyS (.fst tA3' (.el Bx4) (.var tyS))))

#eval report dFst

/-- `⟨⋆, ⋆⟩ : 1 × 1`. -/
abbrev ss : Raw := pair unit unit star star

/-- `⊢ snd ⟨⋆, ⋆⟩ ≡ ⋆ : 1`, and `⊢ ⟨fst p, snd p⟩ ≡ p : 1 × 1` for `p = ⟨⋆, ⋆⟩`. -/
def dSndB : Der [] (.eqtm (snd unit unit ss) star unit) :=
  .sndB (A := unit) (.el (.wk (.el .unit) .unit)) .star .star
def dSigEta : Der [] (.eqtm (pair unit unit (fst unit unit ss) (snd unit unit ss)) ss
    (sig unit unit)) :=
  .sigEta (.el .unit) (.el (.wk (.el .unit) .unit)) (.pair (.el (.wk (.el .unit) .unit)) .star .star)

#eval report dSndB
#eval report dSigEta

/-! ## `Prop` -/

/-- `∀ p : Prop. p → p`, with `p → p` as `∀ _ : PLift p. p`. -/
abbrev idP : Raw := all prop (all (plift (var 0)) (var 1))

def p_var : Der [prop] (.tm (var 0) prop) := .var (.el .prop)
def pp_ty : Der [prop] (.ty (plift (var 0))) := .el (.plift p_var)
def q_var : Der [plift (var 0), prop] (.tm (var 1) prop) := .wk pp_ty p_var

/-- (f) Impredicativity: `⊢ ∀ p:Prop. p → p : Prop`, and it has a proof. -/
def dIdPProp : Der [] (.tm idP prop) := .all (.el .prop) (.all pp_ty q_var)
def dIdPTrue : Der [] (.tm (allI prop (all (plift (var 0)) (var 1))
    (allI (plift (var 0)) (var 1) (var 0))) (plift idP)) :=
  .allI (.el .prop) (.all pp_ty q_var) (.allI pp_ty q_var (.var pp_ty))

/-- (f) `⊢ λh. exf h : PLift ⊥ → 0`. -/
def dBotEmpty : Der [] (.tm (lam (plift bot) empty (exf (var 0))) (pi (plift bot) empty)) :=
  have b : Der [] (.ty (plift bot)) := .el (.plift (.all (.el .prop) p_var))
  .lam b (.exf (.var b))

#eval report dIdPProp
#eval report dIdPTrue
#eval report dBotEmpty

/-! ## W-types -/

/-- (g) The natural numbers, `ℕ = W b:2. if b then 1 else 0`, with zero and successor. -/
abbrev Br : Raw := ite univ (var 0) unit empty
abbrev N : Raw := W bool Br
abbrev zeroF : Raw := lam (ite univ ff unit empty) N (abort N (var 0))
abbrev zero : Raw := sup bool Br ff zeroF
abbrev succ (n : Raw) : Raw := sup bool Br tt (lam (ite univ tt unit empty) N n.wk)

def bool_ty : Der [] (.ty bool) := .el .bool
def br : Der [bool] (.tm Br univ) :=
  .ite (C := univ) (.wk (.wk bool_ty bool_ty) (.wk bool_ty .univ)) (.var bool_ty)
    (.wk bool_ty .unit) (.wk bool_ty .empty)
/-- (g) `⊢ ℕ : Type`. -/
def dN : Der [] (.tm N univ) := .WU .bool br
def N_ty : Der [] (.ty N) := .el dN

def brF : Der [] (.ty (ite univ ff unit empty)) := .el (.sub br .ff)
def brF_eq : Der [] (.eqty (ite univ ff unit empty) empty) :=
  .elEq (.iteF (C := univ) (.wk bool_ty .univ) .unit .empty)
def zero_f : Der [] (.tm zeroF (pi (ite univ ff unit empty) N)) :=
  .lam brF (.abort (.wk brF N_ty) (.conv (.var brF) (.wk brF brF_eq)))
/-- (g) `⊢ 0 : ℕ`. -/
def dZero : Der [] (.tm zero N) := .sup (.el br) .ff zero_f

/-- (g) `⊢ λn. succ n : ℕ → ℕ`. -/
def dSucc : Der [] (.tm (lam N N (succ (var 0))) (pi N N)) :=
  have b : Der [N] (.ty bool) := .wk N_ty bool_ty
  have br' : Der [bool, N] (.tm Br univ) :=
    .ite (C := univ) (.wk (.wk b b) (.wk b (.wk N_ty .univ))) (.var b) (.wk b (.wk N_ty .unit))
      (.wk b (.wk N_ty .empty))
  have brT : Der [N] (.ty (ite univ tt unit empty)) := .el (.sub br' (.wk N_ty .tt))
  .lam N_ty (.sup (.el br') (.wk N_ty .tt) (.lam brT (.wk brT (.var N_ty))))

/-- `isZero n`, by recursion on `n`: the step is `if x then ff else tt`. -/
abbrev isZero (n : Raw) : Raw := wrec bool Br bool (ite bool (var 2) ff tt) n

def isZero_step : Der (stepCtx bool Br bool []) (.tm (ite bool (var 2) ff tt) bool) :=
  have h1 : Der [bool] (.ty (pi Br N.wk.wk)) := .pi (.el br) (.wk (.el br) (.wk bool_ty N_ty))
  have b2 : Der [pi Br N.wk.wk, bool] (.ty bool) := .wk h1 (.wk bool_ty bool_ty)
  have br2 : Der [pi Br N.wk.wk, bool] (.ty Br.wk) := .wk h1 (.el br)
  have h2 : Der [pi Br N.wk.wk, bool] (.ty (pi Br.wk bool)) := .pi br2 (.wk br2 b2)
  have b3 : Der (stepCtx bool Br bool []) (.ty bool) := .wk h2 (.wk h1 (.wk bool_ty bool_ty))
  .ite (C := bool) (.wk b3 b3) (.wk h2 (.wk h1 (.var bool_ty)))
    (.wk h2 (.wk h1 (.wk bool_ty .ff))) (.wk h2 (.wk h1 (.wk bool_ty .tt)))

/-- (g) `⊢ isZero 0 ≡ tt : 2`, by the computation rule of `wrec` and of `ite`. -/
def dIsZero : Der [] (.eqtm (isZero zero) tt bool) :=
  .tr (.wrecB (C := bool) bool_ty (.el br) (.wk N_ty bool_ty) isZero_step .ff zero_f)
    (.iteF (C := bool) (.wk bool_ty bool_ty) .ff .tt)

#eval report dN
#eval report dZero
#eval report dSucc
-- `dIsZero` is checked in `LargeExamples.lean`, which needs more memory and time.

/-- Whether a closed theorem's proof checks, and its steps. -/
def thmReport {φ : Fml} (t : Thm [] φ) : Bool × Nat := let (b, s, _) := checkSize t.pf [] φ; (b, s)

/-! ### The library and the laws of the CwF, checked -/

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
  zhave l6 := twoUniq
  zhave l7 := guTwo
  zhave l8 := guPair
  zhave l9 := guFun
  zhave l10 := guOmega
  zexact h

#eval thmReport libProof
#eval Print.stepsByLemma libProof.pf

section
open Cat CwF
/-! The category of sets: the laws at `{∅}`. -/
#eval thmReport (EqH.id_comp (bang unit))
#eval thmReport (EqH.comp_id (bang unit))
#eval thmReport (EqH.assoc (bang unit) (id unit) (bang unit))
#eval thmReport (EqH.comp_congr (FEq.refl _ _ : EqH (id unit) (id unit)) (bang_uniq (id unit)))
#eval thmReport (bang_uniq (comp (id unit) (bang unit)))

/-! The category with families: `1.1`, with `p`, `q`, `⟨id, ⋆⟩`, and the laws. -/
def one1 : Obj := ext unit (Unit unit)
def idStar : Hom unit one1 := pair (id unit) ((star unit).conv (FEq.symm (Ty.sub_id _)))
#eval thmReport one1.ex
#eval thmReport (EqH.pair_pq (Unit unit))
#eval thmReport (EqH.p_pair (id unit) ((star unit).conv (FEq.symm (Ty.sub_id (Unit unit)))))
#eval thmReport (q_pair' (id unit) ((star unit).conv (FEq.symm (Ty.sub_id (Unit unit)))))
#eval thmReport (EqH.pair_comp (id unit) ((star unit).conv (FEq.symm (Ty.sub_id (Unit unit))))
  (bang one1))
#eval thmReport (unit_eta (q (Unit unit)).ex ((q (Unit unit)).mem.congrTy (Unit_sub (p (Unit unit)))))
#eval thmReport (Unit_sub idStar)
#eval thmReport (emptyU one1).mem
#eval thmReport (unitU one1).mem
end

/-! ### Printed proofs -/

/-- `⟦t⟧`, printed as `y = ⟦t⟧(x)`. -/
def named (t : Raw) (s : String) : Print.Tmpl := ⟨den t, 3, .defn 1 fun v => s!"⟦{s}⟧({v[0]!})"⟩
def idLam : Raw := lam unit unit (var 0)
def abbrevs : List Print.Tmpl :=
  [named (app unit unit idLam star) "(λx:1. x) ⋆", named idLam "λx:1. x",
    named (pi unit unit) "Π x:1. 1",
    ⟨Cat.In (ctx [unit]), 2, .prop fun v => s!"{v[0]!} ∈ ⟦x:1⟧"⟩,
    named (lam univ (pi (var 0) (var 1)) (lam (var 0) (var 1) (var 0))) "λA:Type. λx:A. x",
    named (pi univ (pi (var 0) (var 1))) "Π A:Type. Π x:A. A",
    named (lam (var 0) (var 1) (var 0)) "λx:A. x", named (pi (var 0) (var 1)) "Π x:A. A",
    ⟨Cat.In (ctx [univ]), 2, .prop fun v => s!"{v[0]!} ∈ ⟦A:Type⟧"⟩,
    ⟨Cat.In (ctx [var 0, univ]), 2, .prop fun v => s!"{v[0]!} ∈ ⟦A:Type, x:A⟧"⟩]

/-- Print the summary of the proof of a derivation. -/
def summary {Γ : List Raw} {j : J} (d : Der Γ j) : IO Unit :=
  IO.println (Print.summary abbrevs (proof d).pf)

#eval summary dStar
#eval summary dLam
#eval summary dBeta

/-- Print the readable proof of a derivation, with the lemmas `shown` and their proofs. -/
def readable {Γ : List Raw} {j : J} (shown : List String) (d : Der Γ j) : IO Unit :=
  IO.println (Print.readable abbrevs shown (proof d).pf)

#eval readable ["lam.fun", "lam.into"] dLam
#eval readable [] dStar
#eval readable ["lam.fun", "lam.into"] dPolyId

#print axioms soundness
#print axioms coherence
#print axioms interpretation
#print axioms proof_check
#print axioms consistency

end TTinZFC.ModelExamples
