import Coherence.Formers
/-!
# The recursion on W-types

The structure `TTModel` adds to the type formers (`Formers`) the recursion on `W`. Its step is a
term over the context `Γ, x : A, f : B(x) → W A B, h : Π b : B(x). C(f b)` (`stepObj`), of type
`C(sup x f)`. The types of `f` and `h` and the points `f b` and `sup x f` are built from the
formers (`stepF`, `subF`, `stepH`, `supH`).
-/

namespace TTinZFC.Coherence

universe u v w u' v' w'

variable {C : ECat.{u, v, w}} {M : ECwF.{u, v, w, u', v', w'} C}

namespace Formers
variable (S : Formers M) {Γ : C.Obj} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A))

/-- `W[p][p]` over `Γ.A.B`. -/
abbrev wpp : M.Ty (M.ext (M.ext Γ A) B) := M.subTy (M.subTy (S.W A B) (M.p A)) (M.p B)

/-- The type `B → W A B` of `f`, over `Γ.A`. -/
def stepF : M.Ty (M.ext Γ A) := S.Pi B (S.wpp A B)

/-- `Γ.A.F`. -/
abbrev objF : C.Obj := M.ext (M.ext Γ A) (S.stepF A B)

/-- `B[p]` over `Γ.A.F`. -/
abbrev bF : M.Ty (S.objF A B) := M.subTy B (M.p (S.stepF A B))

/-- `p ∘ p : Γ.A.F → Γ`. -/
abbrev p2 : C.Hom (S.objF A B) Γ := C.comp (M.p A) (M.p (S.stepF A B))

/-- `p³ : Γ.A.F.B[p] → Γ`. -/
abbrev pb : C.Hom (M.ext (S.objF A B) (S.bF A B)) Γ := C.comp (S.p2 A B) (M.p (S.bF A B))

/-- `f`, over `Γ.A.F.B[p]`, as a function on `B[p][p]` into `W[p³]`. -/
def fAt : M.Tm (M.ext (S.objF A B) (S.bF A B))
    (S.Pi (M.subTy (S.bF A B) (M.p _)) (M.subTy (M.subTy (S.W A B) (S.pb A B)) (M.p _))) :=
  M.conv (M.tyTrans (tySub (S.Pi_sub B (S.wpp A B) (M.p _)) _) (M.tyTrans (S.Pi_sub _ _ _)
    (S.Pi_congr (M.tyRefl _)
      (M.tyTrans (subSubR (subSubR (subSub _ _ _) _) _)
        (M.tyTrans (tyHom _ (C.trans (C.comp_congr (compLift (M.p A) B _) (C.refl _))
          (C.trans (compLift (S.p2 A B) (S.bF A B) _) (C.symm (compExtEq _ _)))))
          (M.tySymm (subSubR (subSub _ _ _) _)))))))
    (M.subTm (M.q (S.stepF A B)) (M.p (S.bF A B)))

/-- The point `⟨γ, f b⟩ : Γ.W` of `Γ, x, f, b`. -/
def subF : C.Hom (M.ext (S.objF A B) (S.bF A B)) (M.ext Γ (S.W A B)) :=
  M.pair (S.pb A B) (M.conv (cstSec _ _) (S.app (S.fAt A B) (M.q _)))

/-- `q[⟨γ, f b⟩] = f b`. -/
def subF_q : TmH M (M.subTm (M.q (S.W A B)) (S.subF A B)) (S.app (S.fAt A B) (M.q _)) :=
  TmH.trans (TmH.qPair _ _) (TmH.conv _ _)

variable (T : M.Ty (M.ext Γ (S.W A B)))

/-- The type `Π b : B(x). T(f b)` of the induction hypothesis, over `Γ.A.F`. -/
def stepH : M.Ty (S.objF A B) := S.Pi (S.bF A B) (M.subTy T (S.subF A B))

/-- The context `Γ, x : A, f : B(x) → W A B, h : Π b : B(x). T(f b)` of the step. -/
abbrev stepObj : C.Obj := M.ext (S.objF A B) (S.stepH A B T)

/-- `p³ : Γ.A.F.H → Γ`. -/
abbrev p3 : C.Hom (S.stepObj A B T) Γ := C.comp (S.p2 A B) (M.p (S.stepH A B T))

/-- `x`, over the context of the step. -/
def xAt : M.Tm (S.stepObj A B T) (M.subTy A (S.p3 A B T)) :=
  M.conv (subSubR (subSub _ _ _) _) (M.subTm (M.subTm (M.q A) (M.p (S.stepF A B))) (M.p _))

/-- `p ∘ p = ⟨p³, x⟩ ∘ … `: the variable `x` and `p²` give `p ∘ p : Γ.A.F.H → Γ.A`. -/
def xAt_hom : C.Eq (C.comp (M.p (S.stepF A B)) (M.p (S.stepH A B T)))
    (C.comp (lift M (S.p3 A B T) A) (sec M (S.xAt A B T))) :=
  homExt
    (C.trans (C.assoc _ _ _) (C.symm (C.trans (C.assoc _ _ _)
      (C.trans (C.comp_congr (lift_p _ A) (C.refl _)) (compSec _ _)))))
    (TmH.trans (TmH.subComp _ _ _) (TmH.symm (TmH.trans (TmH.subComp _ _ _)
      (TmH.trans (TmH.sub (lift_q _ A) _) (TmH.trans (sec_q _) (TmH.conv _ _))))))

/-- `f`, over the context of the step, as a function on `B[x]` into `W A[p³] B[p³.A]`. -/
def fAtH : M.Tm (S.stepObj A B T)
    (S.Pi (M.subTy (M.subTy B (lift M (S.p3 A B T) A)) (sec M (S.xAt A B T)))
      (M.subTy (S.W (M.subTy A (S.p3 A B T)) (M.subTy B (lift M (S.p3 A B T) A))) (M.p _))) :=
  let e := M.tyTrans (subSub B _ _) (M.tyTrans (tyHom B (S.xAt_hom A B T)) (M.tySymm (subSub B _ _)))
  M.conv (M.tyTrans (tySub (S.Pi_sub B (S.wpp A B) (M.p _)) _)
    (M.tyTrans (S.Pi_sub _ _ _) (S.Pi_congr e
      (M.tyTrans (subSubR (subSubR (subSub _ _ _) _) _)
        (M.tyTrans (tyHom _ (C.trans (C.comp_congr (compLift (M.p A) B _) (C.refl _))
          (C.trans (compLift (S.p2 A B) (S.bF A B) _) (C.symm (compExtEq _ e)))))
        (M.tySymm (subSubR (subSubR (M.tySymm (S.W_sub A B (S.p3 A B T))) _) _)))))))
    (M.subTm (M.q (S.stepF A B)) (M.p (S.stepH A B T)))

/-- The point `⟨γ, sup x f⟩ : Γ.W` of the context of the step. -/
def supH : C.Hom (S.stepObj A B T) (M.ext Γ (S.W A B)) :=
  M.pair (S.p3 A B T) (M.conv (M.tySymm (S.W_sub A B (S.p3 A B T))) (S.sup (S.xAt A B T) (S.fAtH A B T)))

/-- `q[⟨γ, sup x f⟩] = sup x f`. -/
def supH_q : TmH M (M.subTm (M.q (S.W A B)) (S.supH A B T)) (S.sup (S.xAt A B T) (S.fAtH A B T)) :=
  TmH.trans (TmH.qPair _ _) (TmH.conv _ _)

end Formers

/-! ## Naturality of the context of the step

Along `σ : Δ → Γ`, with `A' = A[σ]`, `B' = B[σ.A]` and `W A' B' = (W A B)[σ]`, the types of the
step are reindexed: `F' = F[σ.A]` (`stepF_sub`), `B'[p] = B[p][σ.A.F]` (`bF_sub`) and
`H' = H[σ.A.F]` (`stepH_sub`), and the points `f b` and `sup x f` commute with the liftings of
`σ` (`subF_nat`, `supH_nat`). -/

namespace Formers
variable (S : Formers M)

/-- `Π D T[p] = Π D' T'[p]` for `D = D'` and `T = T'`. -/
def piCst_congr {X : C.Obj} {D D' T T' : M.Ty X} (eD : M.TyEq D D') (eT : M.TyEq T T') :
    M.TyEq (S.Pi D (M.subTy T (M.p D))) (S.Pi D' (M.subTy T' (M.p D'))) :=
  S.Pi_congr eD (M.tyTrans (tySub eT _) (M.tySymm (subSubHom T' _ _ (extEq_p eD))))

section
variable {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
  {A' : M.Ty Δ} {B' : M.Ty (M.ext Δ A')} (eA : M.TyEq A' (M.subTy A σ))
  (eB : M.TyEq B' (M.subTy B (liftE σ eA)))

/-- `Π A' B' = (Π A B)[σ]` for `A' = A[σ]` and `B' = B[σ.A]`. -/
def Pi_subE : M.TyEq (S.Pi A' B') (M.subTy (S.Pi A B) σ) :=
  M.tyTrans (S.Pi_congr eA (codStep σ eA eB)) (M.tySymm (S.Pi_sub A B σ))

/-- `W A' B' = (W A B)[σ]` for `A' = A[σ]` and `B' = B[σ.A]`. -/
def W_subE : M.TyEq (S.W A' B') (M.subTy (S.W A B) σ) :=
  M.tyTrans (S.W_congr eA (codStep σ eA eB)) (M.tySymm (S.W_sub A B σ))

/-- `sup a' f' = (sup a f)[σ]` for `a' = a[σ]` and `f' = f[σ]`, with any annotations. -/
def sup_subR {a : M.Tm Γ A} {f : M.Tm Γ (S.Pi (M.subTy B (sec M a)) (M.subTy (S.W A B) (M.p _)))}
    {a' : M.Tm Δ A'} {f' : M.Tm Δ (S.Pi (M.subTy B' (sec M a')) (M.subTy (S.W A' B') (M.p _)))}
    (ha : TmH M a' (M.subTm a σ)) (hf : TmH M f' (M.subTm f σ)) :
    TmH M (S.sup a' f') (M.subTm (S.sup a f) σ) :=
  let eB' := codStep σ eA eB
  let ha' : TmH M a' (M.conv eA a') := TmH.symm (TmH.conv eA a')
  TmH.trans
    (S.sup_congr eA eB' ha'
      (TmH.symm (TmH.conv (S.piCst_congr (appTyCongr eA eB' ha') (S.W_congr eA eB')) f')))
    (S.sup_sub σ (TmH.trans (TmH.conv _ _) ha) (TmH.trans (TmH.conv _ _) hf))

end

/-- An application of a function into the constant family `T[ν]`, reindexed along `θ`. -/
def appCstSub {Y Y' Z Z' : C.Obj} (T : M.Ty Z) (ν : C.Hom Y Z) {D : M.Ty Y}
    (f : M.Tm Y (S.Pi D (M.subTy (M.subTy T ν) (M.p D)))) (a : M.Tm Y D) (θ : C.Hom Y' Y)
    {T' : M.Ty Z'} {ν' : C.Hom Y' Z'} {D' : M.Ty Y'}
    {f' : M.Tm Y' (S.Pi D' (M.subTy (M.subTy T' ν') (M.p D')))} {a' : M.Tm Y' D'}
    (eν : M.TyEq (M.subTy T' ν') (M.subTy T (C.comp ν θ))) (eD : M.TyEq (M.subTy D θ) D')
    (hf : TmH M (M.subTm f θ) f') (ha : TmH M (M.subTm a θ) a') :
    TmH M (M.subTm (S.app f a) θ) (S.app f' a') :=
  TmH.trans (S.app_sub f a θ) (S.app_congr eD
    (M.tyTrans (M.tyTrans (subSubR (subSub T ν (M.p D)) (lift M θ D)) (tyHom T (compLift ν D θ)))
      (M.tySymm (M.tyTrans (subSubHom _ _ _ (extEq_p eD)) (subSubR eν _))))
    (TmH.convL _ hf) ha)

section
variable {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
  {A' : M.Ty Δ} {B' : M.Ty (M.ext Δ A')} (eA : M.TyEq A' (M.subTy A σ))
  (eB : M.TyEq B' (M.subTy B (liftE σ eA))) (eW : M.TyEq (S.W A' B') (M.subTy (S.W A B) σ))

/-- `F' = F[σ.A]`. -/
def stepF_sub : M.TyEq (S.stepF A' B') (M.subTy (S.stepF A B) (liftE σ eA)) :=
  M.tyTrans (S.Pi_congr eB (M.tyTrans (subSubR (subSubR eW _) _) (M.tySymm (M.tyTrans
    (subSubR (subSubR (subSub _ _ _) _) _)
    (tyHom _ (C.trans (C.comp_congr (compLift (M.p A) B _) (C.refl _))
      (C.trans (compExtEq _ eB) (C.comp_congr (liftE_p σ eA) (C.refl _)))))))))
    (M.tySymm (S.Pi_sub B (S.wpp A B) (liftE σ eA)))

variable (eF : M.TyEq (S.stepF A' B') (M.subTy (S.stepF A B) (liftE σ eA)))

/-- `σ.A.F : Δ.A'.F' → Γ.A.F`. -/
abbrev liftF : C.Hom (S.objF A' B') (S.objF A B) := liftE (liftE σ eA) eF

/-- `B'[p] = B[p][σ.A.F]`. -/
def bF_sub : M.TyEq (S.bF A' B') (M.subTy (S.bF A B) (S.liftF σ eA eF)) :=
  M.tyTrans (subSubR eB _) (M.tySymm (subSubHom B _ _ (liftE_p _ eF)))

/-- `σ.A.F.B[p] : Δ.A'.F'.B'[p] → Γ.A.F.B[p]`. -/
abbrev liftB : C.Hom (M.ext (S.objF A' B') (S.bF A' B')) (M.ext (S.objF A B) (S.bF A B)) :=
  liftE (S.liftF σ eA eF) (S.bF_sub σ eA eB eF)

def p2_nat : C.Eq (C.comp (S.p2 A B) (S.liftF σ eA eF)) (C.comp σ (S.p2 A' B')) :=
  C.trans (compLiftE (M.p A) _ eF)
    (C.trans (C.comp_congr (liftE_p σ eA) (C.refl _)) (C.symm (C.assoc _ _ _)))

def pb_nat : C.Eq (C.comp (S.pb A B) (S.liftB σ eA eB eF)) (C.comp σ (S.pb A' B')) :=
  C.trans (compLiftE (S.p2 A B) _ _)
    (C.trans (C.comp_congr (S.p2_nat σ eA eF) (C.refl _)) (C.symm (C.assoc _ _ _)))

include eW in
/-- `(f b)[σ.A.F.B] = f' b`. -/
def appF_nat : TmH M (M.subTm (S.app (S.fAt A B) (M.q (S.bF A B))) (S.liftB σ eA eB eF))
    (S.app (S.fAt A' B') (M.q (S.bF A' B'))) :=
  S.appCstSub (S.W A B) (S.pb A B) (S.fAt A B) (M.q _) (S.liftB σ eA eB eF)
    (M.tyTrans (subSubR eW _) (tyHom _ (C.symm (S.pb_nat σ eA eB eF))))
    (M.tyTrans (subSubHom _ _ _ (liftE_p _ _)) (M.tySymm (subSubR (S.bF_sub σ eA eB eF) _)))
    (TmH.trans (TmH.sub (TmH.conv _ _) _) (TmH.trans (TmH.symm (TmH.subComp _ _ _))
      (TmH.trans (TmH.subHom _ (liftE_p _ _)) (TmH.trans (TmH.subComp _ _ _)
        (TmH.trans (TmH.sub (liftE_q _ eF) _) (TmH.symm (TmH.conv _ _)))))))
    (liftE_q _ _)

/-- `f b` commutes with the liftings of `σ`. -/
def subF_nat :
    C.Eq (C.comp (S.subF A B) (S.liftB σ eA eB eF)) (C.comp (liftE σ eW) (S.subF A' B')) :=
  homExt
    (C.trans (C.trans (C.assoc _ _ _) (C.comp_congr (M.p_pair _ _) (C.refl _)))
      (C.trans (S.pb_nat σ eA eB eF)
        (C.symm (C.trans (C.assoc _ _ _) (C.trans (C.comp_congr (liftE_p σ eW) (C.refl _))
          (C.trans (C.symm (C.assoc _ _ _)) (C.comp_congr (C.refl σ) (M.p_pair _ _))))))))
    (TmH.trans (TmH.subComp _ _ _) (TmH.trans (TmH.sub (S.subF_q A B) _)
      (TmH.trans (S.appF_nat σ eA eB eW eF)
        (TmH.symm (TmH.trans (TmH.subComp (M.q (S.W A B)) (liftE σ eW) (S.subF A' B'))
          (TmH.trans (TmH.sub (liftE_q σ eW) _) (S.subF_q A' B')))))))

variable (T : M.Ty (M.ext Γ (S.W A B))) {T' : M.Ty (M.ext Δ (S.W A' B'))}
  (eT : M.TyEq T' (M.subTy T (liftE σ eW)))

/-- `H' = H[σ.A.F]`. -/
def stepH_sub : M.TyEq (S.stepH A' B' T') (M.subTy (S.stepH A B T) (S.liftF σ eA eF)) :=
  S.Pi_subE (S.liftF σ eA eF) (S.bF_sub σ eA eB eF)
    (M.tyTrans (subSubR eT _) (M.tyTrans (tyHom T (C.symm (S.subF_nat σ eA eB eW eF)))
      (M.tySymm (subSub T _ _))))

variable (eH : M.TyEq (S.stepH A' B' T') (M.subTy (S.stepH A B T) (S.liftF σ eA eF)))

/-- `σ.A.F.H : Δ.A'.F'.H' → Γ.A.F.H`. -/
abbrev liftH : C.Hom (S.stepObj A' B' T') (S.stepObj A B T) := liftE (S.liftF σ eA eF) eH

def p3_nat : C.Eq (C.comp (S.p3 A B T) (S.liftH σ eA eF T eH)) (C.comp σ (S.p3 A' B' T')) :=
  C.trans (compLiftE (S.p2 A B) _ _)
    (C.trans (C.comp_congr (S.p2_nat σ eA eF) (C.refl _)) (C.symm (C.assoc _ _ _)))

/-- `x' = x[σ.A.F.H]`. -/
def xAt_nat : TmH M (S.xAt A' B' T') (M.subTm (S.xAt A B T) (S.liftH σ eA eF T eH)) :=
  TmH.trans (TmH.conv _ _)
    (TmH.trans (TmH.sub (TmH.sub (TmH.symm (liftE_q σ eA)) _) _)
      (TmH.trans (TmH.sub (liftE_old (liftE σ eA) eF (M.q A)) _)
        (TmH.trans (liftE_old (S.liftF σ eA eF) eH _) (TmH.symm (TmH.sub (TmH.conv _ _) _)))))

/-- `f' = f[σ.A.F.H]`. -/
def fAtH_nat : TmH M (S.fAtH A' B' T') (M.subTm (S.fAtH A B T) (S.liftH σ eA eF T eH)) :=
  TmH.trans (TmH.conv _ _)
    (TmH.trans (TmH.sub (TmH.symm (liftE_q (liftE σ eA) eF)) _)
      (TmH.trans (liftE_old (S.liftF σ eA eF) eH (M.q _)) (TmH.symm (TmH.sub (TmH.conv _ _) _))))

include eB in
/-- `sup x f` commutes with the liftings of `σ`. -/
def supH_nat :
    C.Eq (C.comp (S.supH A B T) (S.liftH σ eA eF T eH)) (C.comp (liftE σ eW) (S.supH A' B' T')) :=
  let eA3 := liftSquareTy (S.p3_nat σ eA eF T eH) eA
  let eB3 : M.TyEq (M.subTy B' (lift M (S.p3 A' B' T') A'))
      (M.subTy (M.subTy B (lift M (S.p3 A B T) A)) (liftE (S.liftH σ eA eF T eH) eA3)) :=
    M.tyTrans (subSubR eB _) (M.tyTrans (tyHom B (liftSquare (S.p3_nat σ eA eF T eH) eA eA3))
      (M.tySymm (subSub B _ _)))
  homExt
    (C.trans (C.trans (C.assoc _ _ _) (C.comp_congr (M.p_pair _ _) (C.refl _)))
      (C.trans (S.p3_nat σ eA eF T eH)
        (C.symm (C.trans (C.assoc _ _ _) (C.trans (C.comp_congr (liftE_p σ eW) (C.refl _))
          (C.trans (C.symm (C.assoc _ _ _)) (C.comp_congr (C.refl σ) (M.p_pair _ _))))))))
    (TmH.trans (TmH.subComp _ _ _) (TmH.trans (TmH.sub (S.supH_q A B T) _)
      (TmH.trans (TmH.symm (S.sup_subR (S.liftH σ eA eF T eH) eA3 eB3
          (S.xAt_nat σ eA eF T eH) (S.fAtH_nat σ eA eF T eH)))
        (TmH.symm (TmH.trans (TmH.subComp (M.q (S.W A B)) (liftE σ eW) (S.supH A' B' T'))
          (TmH.trans (TmH.sub (liftE_q σ eW) _) (S.supH_q A' B' T')))))))

end

end Formers

/-! ## The structure

`TTModel` adds the recursion on `W` to the formers. Its laws are stability under substitution and
β; both are stated, like `sup_sub`, for any annotations that are equal to the reindexed ones. In β
the recursive call `λ b. wrec T₁ d₁ (f b)` is over `Γ.B[a]`, with the annotations weakened. -/

/-- A CwF with all type formers of the theory: `Formers` and the recursion on `W`. -/
structure TTModel (M : ECwF.{u, v, w, u', v', w'} C) extends Formers M where
  /-- `wrec T d w : T[w]`, for the step `d : T[sup x f]` over `Γ, x, f, h`. -/
  wrec {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (T : M.Ty (M.ext Γ (W A B))) :
    M.Tm (toFormers.stepObj A B T) (M.subTy T (toFormers.supH A B T)) →
    (w : M.Tm Γ (W A B)) → M.Tm Γ (M.subTy T (sec M w))
  /-- `(wrec T d w)[σ] = wrec T' d' w'` for `T' = T[σ.W]`, `d' = d[σ.A.F.H]` and `w' = w[σ]`. -/
  wrec_sub {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {A' : M.Ty Δ}
    {B' : M.Ty (M.ext Δ A')} (eA : M.TyEq A' (M.subTy A σ))
    (eB : M.TyEq B' (M.subTy B (liftE σ eA))) (eW : M.TyEq (W A' B') (M.subTy (W A B) σ))
    {T : M.Ty (M.ext Γ (W A B))} {T' : M.Ty (M.ext Δ (W A' B'))}
    (eT : M.TyEq T' (M.subTy T (liftE σ eW)))
    (eF : M.TyEq (toFormers.stepF A' B') (M.subTy (toFormers.stepF A B) (liftE σ eA)))
    (eH : M.TyEq (toFormers.stepH A' B' T')
      (M.subTy (toFormers.stepH A B T) (toFormers.liftF σ eA eF)))
    {d : M.Tm (toFormers.stepObj A B T) (M.subTy T (toFormers.supH A B T))}
    {d' : M.Tm (toFormers.stepObj A' B' T') (M.subTy T' (toFormers.supH A' B' T'))}
    {w : M.Tm Γ (W A B)} {w' : M.Tm Δ (W A' B')} :
    TmH M d' (M.subTm d (toFormers.liftH σ eA eF T eH)) → TmH M w' (M.subTm w σ) →
    TmH M (wrec T' d' w') (M.subTm (wrec T d w) σ)
  /-- β: `wrec T d (sup a f) = d[a, f, λ b. wrec T₁ d₁ (f b)]`, for `T₁ = T[p.W]`, `d₁ = d[p.A.F.H]`
  over `Γ.B[a]`. -/
  wrec_beta {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {T : M.Ty (M.ext Γ (W A B))}
    {d : M.Tm (toFormers.stepObj A B T) (M.subTy T (toFormers.supH A B T))} {a : M.Tm Γ A}
    {f : M.Tm Γ (Pi (M.subTy B (sec M a)) (M.subTy (W A B) (M.p _)))}
    {A₁ : M.Ty (M.ext Γ (M.subTy B (sec M a)))} {B₁ : M.Ty (M.ext _ A₁)}
    (eA : M.TyEq A₁ (M.subTy A (M.p _))) (eB : M.TyEq B₁ (M.subTy B (liftE (M.p _) eA)))
    (eW : M.TyEq (W A₁ B₁) (M.subTy (W A B) (M.p _))) {T₁ : M.Ty (M.ext _ (W A₁ B₁))}
    (eT : M.TyEq T₁ (M.subTy T (liftE (M.p _) eW)))
    (eF : M.TyEq (toFormers.stepF A₁ B₁) (M.subTy (toFormers.stepF A B) (liftE (M.p _) eA)))
    (eH : M.TyEq (toFormers.stepH A₁ B₁ T₁)
      (M.subTy (toFormers.stepH A B T) (toFormers.liftF (M.p _) eA eF)))
    {d₁ : M.Tm (toFormers.stepObj A₁ B₁ T₁) (M.subTy T₁ (toFormers.supH A₁ B₁ T₁))}
    {w₁ : M.Tm _ (W A₁ B₁)} {f₁ : M.Tm Γ (M.subTy (toFormers.stepF A B) (sec M a))}
    {r : M.Tm Γ (M.subTy (toFormers.stepH A B T) (M.pair (sec M a) f₁))} :
    TmH M d₁ (M.subTm d (toFormers.liftH (M.p _) eA eF T eH)) →
    TmH M w₁ (app (M.conv (Pi_sub _ _ (M.p _)) (M.subTm f (M.p _))) (M.q _)) →
    TmH M f₁ f → TmH M r (lam (wrec T₁ d₁ w₁)) →
    TmH M (wrec T d (sup a f)) (M.subTm d (M.pair (M.pair (sec M a) f₁) r))

end TTinZFC.Coherence
