import Coherence.Soundness
/-!
# (e) Soundness of the recursion on W

The rules `wrec`, `wrecEq` and `wrecB`. The step `d` of `wrec A B C d w` is a term in the context
`stepCtx A B C Γ = Γ, x : A, f : B → W A B, h : Π b : B. C(f b)`. An interpretation of `wrec`
takes `d` over the context of the step of the structure (`stepObj`, `stepEnv`), so the premise on
`d` is used through an interpretation of the raw context `stepCtx` whose types are equal to those
of `stepObj` (`stepFI`, `stepHI`), and a morphism that respects the variables (`stepRespects`).
The type `C[sup x f]` of `d` is then `C[supH]` (`stepSup`).
-/

namespace TTinZFC.Coherence

universe u v w u' v' w'

variable {C : ECat.{u, v, w}} {M : ECwF.{u, v, w, u', v', w'} C}

/-! ## Environments -/

/-- Morphisms that respect the variables compose. -/
def Respects.comp {X Y Z : C.Obj} {σ : C.Hom Y X} {τ : C.Hom Z Y} {ρ : Env M X} {ρ' : Env M Y}
    {ρ'' : Env M Z} (R : Respects σ ρ ρ') (R' : Respects τ ρ' ρ'') : Respects (C.comp σ τ) ρ ρ'' :=
  ⟨⟨R'.1.down.trans R.1.down⟩, fun i h =>
    let a := R.2 i h
    let b := R'.2 i a.1.down
    ⟨b.1, TmH.trans b.2 (TmH.trans (TmH.sub a.2 τ) (TmH.symm (TmH.subComp _ _ _)))⟩⟩

/-- The variable `i + 3` of an environment extended three times is `ρ[i]`, weakened. -/
def Env.get3 {X : C.Obj} (ρ : Env M X) (D₁ : M.Ty X) (D₂ : M.Ty (M.ext X D₁))
    (D₃ : M.Ty (M.ext (M.ext X D₁) D₂)) (i : Nat) (h : i < ρ.length) :
    (h' : PLift (i + 3 < (((ρ.ext D₁).ext D₂).ext D₃).length)) ×
      TmH M ((((ρ.ext D₁).ext D₂).ext D₃)[i + 3]'h'.down).2
        (M.subTm (ρ[i]'h).2 (C.comp (C.comp (M.p D₁) (M.p D₂)) (M.p D₃))) :=
  have h₁ : i < (ρ.ext D₁).length - 1 := by simp [Env.length_ext, h]
  have h₂ : i + 1 < ((ρ.ext D₁).ext D₂).length - 1 := by simp [Env.length_ext, h]
  ⟨⟨by simp [Env.length_ext, h]⟩,
    TmH.trans (TmH.ofSigmaEq (Env.get_ext_succ _ D₃ (i + 2) (by simp [Env.length_ext, h])))
      (TmH.trans (TmH.sub (TmH.ofSigmaEq (Env.get_ext_succ _ D₂ (i + 1) (by simp [Env.length_ext, h]))) _)
        (TmH.trans (TmH.sub (TmH.sub (TmH.ofSigmaEq (Env.get_ext_succ ρ D₁ i h)) _) _)
          (TmH.symm (TmH.trans (TmH.subComp _ _ _) (TmH.sub (TmH.subComp _ _ _) _)))))⟩

/-- Weakening three times interprets `· + 3`. -/
def Renames.wk3 {X : C.Obj} (ρ : Env M X) (D₁ : M.Ty X) (D₂ : M.Ty (M.ext X D₁))
    (D₃ : M.Ty (M.ext (M.ext X D₁) D₂)) :
    Renames (C.comp (C.comp (M.p D₁) (M.p D₂)) (M.p D₃)) (· + 3) ρ (((ρ.ext D₁).ext D₂).ext D₃) :=
  fun i h => let g := Env.get3 ρ D₁ D₂ D₃ i h; ⟨g.1, g.2⟩

section
variable (S : TTModel M)

/-- `⟨p³, t⟩` interprets the substitution `at3 t = t, 3, 4, …`. -/
def Interprets.at3 {X : C.Obj} {ρ : Env M X} {T : M.Ty X} {D₁ : M.Ty X} {D₂ : M.Ty (M.ext X D₁)}
    {D₃ : M.Ty (M.ext (M.ext X D₁) D₂)} {t : Raw}
    (xt : (ITm S t _ (((ρ.ext D₁).ext D₂).ext D₃)).Carrier)
    (et : M.TyEq ((ITm S t _ _).ty xt) (M.subTy T (C.comp (C.comp (M.p D₁) (M.p D₂)) (M.p D₃)))) :
    Interprets S (M.pair _ (M.conv et ((ITm S t _ _).tm xt))) (Raw.at3 t) (ρ.ext T)
      (((ρ.ext D₁).ext D₂).ext D₃)
  | 0, _ => ⟨xt, TmH.symm (TmH.trans (TmH.qPair _ _) (TmH.conv et _))⟩
  | i + 1, h =>
    have hi : i < ρ.length := by simpa [Env.length_ext] using h
    let g := Env.get3 ρ D₁ D₂ D₃ i hi
    ⟨⟨g.1⟩, TmH.trans g.2 (TmH.symm (TmH.trans (TmH.subSigmaEq (Env.get_ext_succ ρ T i hi) _)
      (TmH.trans (TmH.symm (TmH.subComp _ _ _)) (TmH.subHom _ (M.p_pair _ _)))))⟩

/-- Weakening of an interpretation as a type. -/
def wkTy {X : C.Obj} {ρ : Env M X} (D : M.Ty X) {t : Raw} (y : (ITy S t X ρ).Carrier) :
    (y' : (ITy S t.wk _ (ρ.ext D)).Carrier) ×
      M.TyEq ((ITy S t.wk _ _).ty y') (M.subTy ((ITy S t X ρ).ty y) (M.p D)) :=
  (renameI S (M.p D) Nat.succ (Renames.wk ρ D) t).2 y

/-- Weakening of an interpretation as a term. -/
def wkTm {X : C.Obj} {ρ : Env M X} (D : M.Ty X) {t : Raw} (x : (ITm S t X ρ).Carrier) :
    (x' : (ITm S t.wk _ (ρ.ext D)).Carrier) ×
      TmH M ((ITm S t.wk _ _).tm x') (M.subTm ((ITm S t X ρ).tm x) (M.p D)) :=
  (renameI S (M.p D) Nat.succ (Renames.wk ρ D) t).1 x

/-- `T[σ₁][σ₂][σ₃] = T[(σ₁ ∘ σ₂) ∘ σ₃]`. -/
def sub3 {X₀ X₁ X₂ X₃ : C.Obj} (T : M.Ty X₀) (σ₁ : C.Hom X₁ X₀) (σ₂ : C.Hom X₂ X₁)
    (σ₃ : C.Hom X₃ X₂) :
    M.TyEq (M.subTy (M.subTy (M.subTy T σ₁) σ₂) σ₃) (M.subTy T (C.comp (C.comp σ₁ σ₂) σ₃)) :=
  M.tyTrans (tySub (subSub T σ₁ σ₂) σ₃) (subSub T _ σ₃)

end

/-! ## The morphisms between the two contexts of the step

For `F' = F` over `X.A` and `H' = H[θF]` over `X.A.F'`: `θF : X.A.F' → X.A.F`, its inverse
`θF'`, and `θH : X.A.F.H → X.A.F'.H'`. -/

section
variable (S : TTModel M) {X : C.Obj} (A : M.Ty X) (B : M.Ty (M.ext X A)) {F' : M.Ty (M.ext X A)}
  (eF : M.TyEq F' (S.stepF A B))

abbrev eF1 : M.TyEq F' (M.subTy (S.stepF A B) (C.id _)) := M.tyTrans eF (M.tySymm (M.subTy_id _))
abbrev eF2 : M.TyEq (S.stepF A B) (M.subTy F' (C.id _)) :=
  M.tyTrans (M.tySymm eF) (M.tySymm (M.subTy_id _))
abbrev θF : C.Hom (M.ext (M.ext X A) F') (S.objF A B) := liftE (C.id _) (eF1 S A B eF)
abbrev θF' : C.Hom (S.objF A B) (M.ext (M.ext X A) F') := liftE (C.id _) (eF2 S A B eF)

variable (T : M.Ty (M.ext X (S.W A B))) {H' : M.Ty (M.ext (M.ext X A) F')}
  (eH : M.TyEq H' (M.subTy (S.stepH A B T) (θF S A B eF)))

def eH2 : M.TyEq (S.stepH A B T) (M.subTy H' (θF' S A B eF)) :=
  M.tySymm (M.tyTrans (tySub eH _)
    (M.tyTrans (subSubHom _ _ _ (liftE_id_inv (eF1 S A B eF) (eF2 S A B eF))) (M.subTy_id _)))

abbrev θH : C.Hom (S.stepObj A B T) (M.ext (M.ext (M.ext X A) F') H') :=
  liftE (θF' S A B eF) (eH2 S A B eF T eH)

/-- `θH` respects the variables. -/
def stepRespects (ρ : Env M X) :
    Respects (θH S A B eF T eH) (((ρ.ext A).ext F').ext H') (stepEnv S ρ A B T) :=
  ((Respects.id (ρ.ext A)).up (eF2 S A B eF)).up (eH2 S A B eF T eH)

end

/-- The type of an interpretation as a type. -/
abbrev tyI (S : TTModel M) {t : Raw} {X : C.Obj} {ρ : Env M X} (y : (ITy S t X ρ).Carrier) : M.Ty X :=
  (ITy S t X ρ).ty y

/-! ## The point `f b`, along a lifting -/

section
variable (S : TTModel M) {X Y : C.Obj} {A : M.Ty X} {B : M.Ty (M.ext X A)}
  (ζ : C.Hom Y (S.objF A B)) {D : M.Ty Y} (eD : M.TyEq D (M.subTy (S.bF A B) ζ))

/-- `p ∘ (⟨γ, f b⟩ ∘ ζ.B) = (p² ∘ ζ) ∘ p`. -/
def subF_pAt :
    C.Eq (C.comp (M.p (S.W A B)) (C.comp (S.subF A B) (liftE ζ eD))) (C.comp (C.comp (S.p2 A B) ζ) (M.p D)) :=
  C.trans (C.assoc _ _ _) (C.trans (C.comp_congr (M.p_pair _ _) (C.refl _)) (compLiftE _ _ _))

/-- `q[⟨γ, f b⟩ ∘ ζ.B] = f' a'` for `f' = f[ζ][p]` and `a' = q`. -/
def subF_qAt {D' : M.Ty (M.ext Y D)} {T' : M.Ty (M.ext _ D')} {f' : M.Tm _ (S.Pi D' T')} {a' : M.Tm _ D'}
    (eDom : M.TyEq D' (M.subTy D (M.p D)))
    (eCod : M.TyEq T' (M.subTy (S.W A B) (C.comp (C.comp (C.comp (S.p2 A B) ζ) (M.p D)) (M.p D'))))
    (hf : TmH M f' (M.subTm (M.subTm (M.q (S.stepF A B)) ζ) (M.p D))) (ha : TmH M a' (M.q D)) :
    TmH M (M.subTm (M.q (S.W A B)) (C.comp (S.subF A B) (liftE ζ eD))) (S.app f' a') :=
  let L := liftE ζ eD
  have hL : C.Eq (C.comp (M.p (S.bF A B)) L) (C.comp ζ (M.p D)) := liftE_p ζ eD
  let e : M.TyEq (M.subTy (M.subTy (S.bF A B) (M.p (S.bF A B))) L) D' :=
    M.tyTrans (subSubHom _ _ _ hL) (M.tyTrans (M.tySymm (subSubR eD _)) (M.tySymm eDom))
  TmH.trans (TmH.subComp _ _ _) (TmH.trans (TmH.sub (S.subF_q A B) L) (TmH.trans (S.app_sub _ _ L)
    (S.app_congr e
      (M.tyTrans (subSubR (subSub _ _ _) _)
        (M.tyTrans (tyHom _ (C.trans (compLift _ _ _) (C.comp_congr (compLiftE _ _ _) (C.refl _))))
          (M.tySymm (M.tyTrans (tySub eCod _) (M.tyTrans (subSub _ _ _) (tyHom _ (compExtEq _ e)))))))
      (TmH.trans (TmH.conv _ _) (TmH.trans (TmH.sub (TmH.conv _ _) _) (TmH.trans
        (TmH.symm (TmH.subComp _ _ _)) (TmH.trans (TmH.subHom _ hL)
          (TmH.trans (TmH.subComp _ _ _) (TmH.symm hf))))))
      (TmH.trans (liftE_q ζ eD) (TmH.symm ha)))))

end

/-! ## The interpretation of the context of the step -/

/-- An interpretation of the context `stepCtx A B K` over `ρ`, for interpretations of `A`, `B`
and `K`: the types of `f` and `h` are equal to those of the structure. -/
structure StepI (S : TTModel M) {X : C.Obj} (ρ : Env M X) (A B K : Raw) (Ai : M.Ty X)
    (Bi : M.Ty (M.ext X Ai)) (Ci : M.Ty (M.ext X (S.W Ai Bi))) : Type w' where
  F : (ITy S (.pi B (Raw.W A B).wk.wk) _ (ρ.ext Ai)).Carrier
  eF : M.TyEq (tyI S F) (S.stepF Ai Bi)
  H : (ITy S (.pi B.wk (Raw.atSub A B K)) _ ((ρ.ext Ai).ext (tyI S F))).Carrier
  eH : M.TyEq (tyI S H) (M.subTy (S.stepH Ai Bi Ci) (θF S Ai Bi eF))

section
variable (S : TTModel M) {X : C.Obj} {ρ : Env M X} {A B K : Raw}
  (yA : (ITy S A X ρ).Carrier) (yB : (ITy S B _ (ρ.ext (tyI S yA))).Carrier)

/-- `W A B`, from interpretations of `A` and `B`. -/
abbrev wI : (ITy S (.W A B) X ρ).Carrier := .inl ⟨yA, yB⟩

/-- `W A B`, weakened by `A`. -/
abbrev wk1 := wkTy S (tyI S yA) (wI S yA yB)
/-- `W A B`, weakened by `A` and `B`. -/
abbrev wk2 := wkTy S (tyI S yB) (wk1 S yA yB).1

/-- The type `B → W A B` of `f`. -/
abbrev FI : (ITy S (.pi B (Raw.W A B).wk.wk) _ (ρ.ext (tyI S yA))).Carrier := .inl ⟨yB, (wk2 S yA yB).1⟩

def eFI : M.TyEq (tyI S (FI S yA yB)) (S.stepF (tyI S yA) (tyI S yB)) :=
  S.Pi_congr (M.tyRefl _)
    (M.tyTrans (wk2 S yA yB).2 (M.tyTrans (tySub (wk1 S yA yB).2 _) (extEqRefl _ _)))

/-- `B`, weakened by `f`. -/
abbrev BwI := wkTy S (tyI S (FI S yA yB)) yB
/-- `B`, weakened by `f` and `b`. -/
abbrev BwwI := wkTy S (tyI S (BwI S yA yB).1) (BwI S yA yB).1
/-- `W A B`, weakened by `A`, `f`, `b` and `b'`. -/
abbrev w2I := wkTy S (tyI S (FI S yA yB)) (wk1 S yA yB).1
abbrev w3I := wkTy S (tyI S (BwI S yA yB).1) (w2I S yA yB).1
abbrev w4I := wkTy S (tyI S (BwwI S yA yB).1) (w3I S yA yB).1

/-- `X.A.F'.B[p]`. -/
abbrev obj3I : C.Obj :=
  M.ext (M.ext (M.ext X (tyI S yA)) (tyI S (FI S yA yB))) (tyI S (BwI S yA yB).1)

/-- `p³ : X.A.F'.B[p] → X`. -/
abbrev m3I : C.Hom (obj3I S yA yB) X :=
  C.comp (C.comp (M.p (tyI S yA)) (M.p (tyI S (FI S yA yB)))) (M.p (tyI S (BwI S yA yB).1))

def eW4 : M.TyEq (tyI S (w4I S yA yB).1)
    (M.subTy (S.W (tyI S yA) (tyI S yB)) (C.comp (m3I S yA yB) (M.p (tyI S (BwwI S yA yB).1)))) :=
  M.tyTrans (w4I S yA yB).2 (subSubR (M.tyTrans (w3I S yA yB).2
    (subSubR (M.tyTrans (w2I S yA yB).2 (subSubR (wk1 S yA yB).2 _)) _)) _)

/-- `f b`, over `ρ.A.F'.B[p]`. -/
def appI : (ITm S (.app B.wk.wk (Raw.W A B).wk.wk.wk.wk (.var 1) (.var 0)) _
    (((ρ.ext (tyI S yA)).ext (tyI S (FI S yA yB))).ext (tyI S (BwI S yA yB).1))).Carrier :=
  let n := C.comp (M.p (tyI S (FI S yA yB))) (M.p (tyI S (BwI S yA yB).1))
  let eD : M.TyEq (tyI S (BwwI S yA yB).1) (M.subTy (tyI S yB) n) :=
    M.tyTrans (BwwI S yA yB).2 (subSubR (BwI S yA yB).2 _)
  let eT : M.TyEq (tyI S (w4I S yA yB).1) (M.subTy (tyI S (wk2 S yA yB).1) (liftE n eD)) :=
    M.tyTrans (eW4 S yA yB) (M.tySymm (M.tyTrans
      (subSubR (M.tyTrans (wk2 S yA yB).2 (subSubR (wk1 S yA yB).2 _)) _)
      (tyHom _ (C.trans (compLiftE _ _ _) (C.comp_congr (C.assoc _ _ _) (C.refl _))))))
  { A := (BwwI S yA yB).1, B := (w4I S yA yB).1, f := ⟨⟨by simp [Env.length_ext]⟩⟩,
    a := ⟨⟨by simp [Env.length_ext]⟩⟩,
    ef := M.tyTrans (subSub _ _ _) (M.tySymm (S.Pi_subE n eD eT)),
    ea := M.tySymm (BwwI S yA yB).2 }

def eAppI : M.TyEq ((ITm S _ _ _).ty (appI S yA yB)) (M.subTy (S.W (tyI S yA) (tyI S yB)) (m3I S yA yB)) :=
  M.tyTrans (subSubR (eW4 S yA yB) _) (tyHom _ (compSec _ _))

/-- `⟨p³, f b⟩ : X.A.F'.B[p] → X.W`. -/
abbrev tauI : C.Hom (obj3I S yA yB) (M.ext X (S.W (tyI S yA) (tyI S yB))) :=
  M.pair (m3I S yA yB) (M.conv (eAppI S yA yB) ((ITm S _ _ _).tm (appI S yA yB)))

/-- `p² ∘ θF = p ∘ p`. -/
def p2θ {X : C.Obj} (Ai : M.Ty X) (Bi : M.Ty (M.ext X Ai)) {F' : M.Ty (M.ext X Ai)}
    (eF : M.TyEq F' (S.stepF Ai Bi)) :
    C.Eq (C.comp (S.p2 Ai Bi) (θF S Ai Bi eF)) (C.comp (M.p Ai) (M.p F')) :=
  C.trans (compLiftE _ _ _) (C.comp_congr (C.comp_id _) (C.refl _))

/-- `B[p] = B[p][θF]`. -/
def eDI : M.TyEq (tyI S (BwI S yA yB).1)
    (M.subTy (S.bF (tyI S yA) (tyI S yB)) (θF S _ _ (eFI S yA yB))) :=
  M.tyTrans (BwI S yA yB).2 (M.tySymm (subSubHom _ _ _ (C.trans (liftE_p _ _) (C.id_comp _))))

/-- `⟨p³, f b⟩ = ⟨γ, f b⟩ ∘ θF.B`. -/
def tauI_eq : C.Eq (tauI S yA yB)
    (C.comp (S.subF (tyI S yA) (tyI S yB)) (liftE (θF S _ _ (eFI S yA yB)) (eDI S yA yB))) :=
  let hθ := p2θ S _ _ (eFI S yA yB)
  homExt
    (C.trans (M.p_pair _ _) (C.symm (C.trans (subF_pAt S _ _) (C.comp_congr hθ (C.refl _)))))
    (TmH.trans (TmH.trans (TmH.qPair _ _) (TmH.conv _ _)) (TmH.symm (subF_qAt S _ (eDI S yA yB)
      (BwwI S yA yB).2
      (M.tyTrans (eW4 S yA yB)
        (tyHom _ (C.comp_congr (C.comp_congr (C.symm hθ) (C.refl _)) (C.refl _))))
      (TmH.convL _ (TmH.sub (TmH.symm (liftE_q _ _)) _)) (TmH.conv _ _))))

variable (yC : (ITy S K _ (ρ.ext (S.W (tyI S yA) (tyI S yB)))).Carrier)

/-- `K` at `f b`. -/
def atSubI := (reindexing S _ _ (Interprets.at3 S (appI S yA yB) (eAppI S yA yB)) K).2 yC

/-- **The interpretation of the context of the step.** -/
def stepI : StepI S ρ A B K (tyI S yA) (tyI S yB) (tyI S yC) where
  F := FI S yA yB
  eF := eFI S yA yB
  H := .inl ⟨(BwI S yA yB).1, (atSubI S yA yB yC).1⟩
  eH := S.Pi_subE _ (eDI S yA yB)
    (M.tyTrans (atSubI S yA yB yC).2 (M.tyTrans (tyHom _ (tauI_eq S yA yB)) (M.tySymm (subSub _ _ _))))

end

/-! ## The type `K(sup x f)` of the step -/

section
variable (S : TTModel M) {X : C.Obj} {ρ : Env M X} {A B K : Raw}
  (yA : (ITy S A X ρ).Carrier) (yB : (ITy S B _ (ρ.ext (tyI S yA))).Carrier)
  {F' : M.Ty (M.ext X (tyI S yA))} (eF : M.TyEq F' (S.stepF (tyI S yA) (tyI S yB)))
  {H' : M.Ty (M.ext (M.ext X (tyI S yA)) F')}

/-- `p³ : X.A.F'.H' → X`. -/
abbrev m3H : C.Hom (M.ext (M.ext (M.ext X (tyI S yA)) F') H') X :=
  C.comp (C.comp (M.p (tyI S yA)) (M.p F')) (M.p H')

/-- `A`, weakened by `x`, `f` and `h`. -/
abbrev a3I := wkTy S H' (wkTy S F' (wkTy S (tyI S yA) yA).1).1

def eA3 : M.TyEq (tyI S (a3I S yA (H' := H')).1) (M.subTy (tyI S yA) (m3H S yA (H' := H'))) :=
  M.tyTrans (a3I S yA).2 (subSubR (M.tyTrans (wkTy S F' (wkTy S (tyI S yA) yA).1).2
    (subSubR (wkTy S (tyI S yA) yA).2 _)) _)

/-- `B`, renamed by `upR (· + 3)`. -/
abbrev b3I :=
  (renameI S (liftE (m3H S yA (H' := H')) (eA3 S yA)) (Raw.upR (· + 3))
    (Renames.up (Renames.wk3 ρ (tyI S yA) F' H') (eA3 S yA)) B).2 yB

/-- `x`, over `X.A.F'.H'`, converted to `A[p³]`. -/
abbrev xI : M.Tm (M.ext (M.ext (M.ext X (tyI S yA)) F') H') (tyI S (a3I S yA (H' := H')).1) :=
  M.conv (M.tyTrans (sub3 _ _ _ _) (M.tySymm (eA3 S yA)))
    (M.subTm (M.subTm (M.q (tyI S yA)) (M.p F')) (M.p H'))

/-- `B[p³.A] ∘ ⟨id, x⟩ = p ∘ p`. -/
def m3Sec : C.Eq (C.comp (liftE (m3H S yA (H' := H')) (eA3 S yA)) (sec M (xI S yA (H' := H'))))
    (C.comp (M.p F') (M.p H')) :=
  homExt
    (C.trans (C.assoc _ _ _) (C.trans (C.comp_congr (liftE_p _ _) (C.refl _))
      (C.trans (compSec _ _) (C.symm (C.assoc _ _ _)))))
    (TmH.trans (qComp (liftE_q _ _) _) (TmH.trans (sec_q _)
      (TmH.trans (TmH.conv _ _) (TmH.symm (TmH.subComp _ _ _)))))

def eSup : M.TyEq (S.W (tyI S (a3I S yA (H' := H')).1) (tyI S (b3I S yA yB (H' := H')).1))
    (M.subTy (S.W (tyI S yA) (tyI S yB)) (m3H S yA (H' := H'))) :=
  S.W_subE _ (eA3 S yA) (b3I S yA yB).2

/-- `sup x f`, over `ρ.A.F'.H'`. -/
def supI : (ITm S (.sup A.wk.wk.wk (B.ren (Raw.upR (· + 3))) (.var 2) (.var 1)) _
    (((ρ.ext (tyI S yA)).ext F').ext H')).Carrier :=
  let n := C.comp (M.p F') (M.p H')
  let eD : M.TyEq (M.subTy (tyI S (b3I S yA yB (H' := H')).1) (sec M (xI S yA (H' := H'))))
      (M.subTy (tyI S yB) n) :=
    M.tyTrans (subSubR (b3I S yA yB).2 _) (tyHom _ (m3Sec S yA))
  let eT : M.TyEq (M.subTy (S.W (tyI S (a3I S yA (H' := H')).1) (tyI S (b3I S yA yB (H' := H')).1)) (M.p _))
      (M.subTy (S.wpp (tyI S yA) (tyI S yB)) (liftE n eD)) :=
    M.tyTrans (subSubR (eSup S yA yB) _) (M.tySymm (M.tyTrans (sub3 _ _ _ _)
      (tyHom _ (C.trans (compLiftE _ _ _) (C.comp_congr (C.assoc _ _ _) (C.refl _))))))
  { A := (a3I S yA).1, B := (b3I S yA yB).1, a := ⟨⟨by simp [Env.length_ext]⟩⟩,
    ea := M.tyTrans (sub3 _ _ _ _) (M.tySymm (eA3 S yA)), f := ⟨⟨by simp [Env.length_ext]⟩⟩,
    ef := M.tyTrans (tySub (tySub eF _) _) (M.tyTrans (subSub _ _ _) (M.tySymm (S.Pi_subE n eD eT))) }

/-- `⟨p³, sup x f⟩ : X.A.F'.H' → X.W`. -/
abbrev tau3 : C.Hom (M.ext (M.ext (M.ext X (tyI S yA)) F') H') (M.ext X (S.W (tyI S yA) (tyI S yB))) :=
  M.pair (m3H S yA) (M.conv (eSup S yA yB) ((ITm S _ _ _).tm (supI S yA yB eF (H' := H'))))

variable (yC : (ITy S K _ (ρ.ext (S.W (tyI S yA) (tyI S yB)))).Carrier)

/-- `K` at `sup x f`. -/
def atSupI := (reindexing S _ _ (Interprets.at3 S (supI S yA yB eF (H' := H')) (eSup S yA yB)) K).2 yC

variable (eH : M.TyEq H' (M.subTy (S.stepH (tyI S yA) (tyI S yB) (tyI S yC)) (θF S _ _ eF)))

/-- `p³ ∘ θH = p³`. -/
def m3θ : C.Eq (C.comp (m3H S yA) (θH S _ _ eF _ eH)) (S.p3 (tyI S yA) (tyI S yB) (tyI S yC)) :=
  C.trans (compLiftE _ _ _) (C.comp_congr (C.trans (compLiftE _ _ _) (C.comp_congr (C.comp_id _) (C.refl _)))
    (C.refl _))

/-- `⟨p³, sup x f⟩ ∘ θH = ⟨p³, sup x f⟩` of the structure. -/
def tau3_eq : C.Eq (C.comp (tau3 S yA yB eF) (θH S _ _ eF _ eH)) (S.supH (tyI S yA) (tyI S yB) (tyI S yC)) :=
  let Mp := m3θ S yA yB eF yC eH
  let E'' : M.TyEq (M.subTy (tyI S yA) (S.p3 _ _ (tyI S yC))) (M.subTy (tyI S yA) (C.comp (m3H S yA) (θH S _ _ eF _ eH))) :=
    tyHom _ (C.symm Mp)
  let eAs := M.tySymm (M.tyTrans (subSubR (eA3 S yA) (θH S _ _ eF _ eH)) (tyHom _ Mp))
  let eBs := M.tySymm (M.tyTrans (subSubR (b3I S yA yB).2 _) (tyHom (tyI S yB)
    (C.trans (liftE_comp _ _ (eA3 S yA) eAs E'')
      (C.trans (liftE_congr Mp E'' (M.tyRefl _)) (C.symm (lift_liftE _ _))))))
  let θF' := liftE (C.id _) (eF2 S _ _ eF)
  homExt
    (C.trans (C.assoc _ _ _) (C.trans (C.comp_congr (M.p_pair _ _) (C.refl _))
      (C.trans Mp (C.symm (M.p_pair _ _)))))
    (TmH.trans (qComp (TmH.trans (TmH.qPair _ _) (TmH.conv _ _)) _)
      (TmH.trans (TmH.symm (S.sup_subR (θH S _ _ eF _ eH) eAs eBs
        (TmH.trans (TmH.conv _ _) (TmH.symm (TmH.trans (TmH.sub (TmH.conv _ _) _)
          (TmH.trans (TmH.symm (liftE_old θF' (eH2 S _ _ eF _ eH) _))
            (TmH.sub (TmH.trans (TmH.symm (liftE_old (C.id _) (eF2 S _ _ eF) _)) (TmH.sub (TmH.subId _) _))
              _)))))
        (TmH.trans (TmH.conv _ _) (TmH.symm (TmH.trans (TmH.sub (TmH.conv _ _) _)
          (TmH.trans (TmH.symm (liftE_old θF' (eH2 S _ _ eF _ eH) _))
            (TmH.sub (liftE_q _ (eF2 S _ _ eF)) _)))))))
        (TmH.symm (S.supH_q _ _ _))))

/-- The type of the step, transported along `θH`, is `K[⟨p³, sup x f⟩]`. -/
def stepTy {d : Raw} (xd : (ITm S d _ (((ρ.ext (tyI S yA)).ext F').ext H')).Carrier)
    (yd : (ITy S (Raw.atSup A B K) _ (((ρ.ext (tyI S yA)).ext F').ext H')).Carrier)
    (ed : M.TyEq ((ITm S d _ _).ty xd) (tyI S yd)) :
    M.TyEq (M.subTy ((ITm S d _ _).ty xd) (θH S _ _ eF _ eH))
      (M.subTy (tyI S yC) (S.supH (tyI S yA) (tyI S yB) (tyI S yC))) :=
  let r := atSupI S yA yB eF yC
  M.tyTrans (tySub (M.tyTrans ed (M.tyTrans (cohTy S _ r.1 yd) r.2)) _)
    (subSubHom _ _ _ (tau3_eq S yA yB eF yC eH))

end

/-! ## The rule `wrec` -/

namespace Sound
variable (S : TTModel M)

def wrec {Γ A B K d w} (rA : SoundG S Γ (.ty A)) (rB : SoundG S (A :: Γ) (.ty B))
    (rK : SoundG S (.W A B :: Γ) (.ty K))
    (rd : SoundG S (Raw.stepCtx A B K Γ) (.tm d (Raw.atSup A B K)))
    (rw : SoundG S Γ (.tm w (.W A B))) : SoundG S Γ (.tm (.wrec A B K d w) (K.inst w)) :=
  (rA.1, fun c =>
    let yA := rA.2 c
    let yB := rB.2 ⟨c, yA⟩
    let yC := rK.2 ⟨c, wI S yA yB⟩
    let st := stepI S yA yB yC
    let ⟨xd, yd, ed⟩ := rd.2 ⟨⟨⟨c, yA⟩, st.F⟩, st.H⟩
    let td := (transport S (stepRespects S _ _ st.eF _ st.eH (en S c)) d).1 xd
    let ⟨xw, yw, ew⟩ := rw.2 c
    let ew' := M.tyTrans ew (cohTy S (.W A B) (wI S yA yB) yw)
    let r := (reindexing S _ _ (Interprets.single S xw ew') K).2 yC
    ⟨⟨yA, yB, yC, td.1, M.tyTrans td.2.1 (stepTy S yA yB st.eF yC st.eH xd yd ed), xw, ew'⟩,
      r.1, M.tySymm r.2⟩)

end Sound

/-! ## Naturality of the type of the step -/

section
variable (S : TTModel M) {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
  {A' : M.Ty Δ} {B' : M.Ty (M.ext Δ A')} (eA : M.TyEq A' (M.subTy A σ))
  (eB : M.TyEq B' (M.subTy B (liftE σ eA))) (eW : M.TyEq (S.W A' B') (M.subTy (S.W A B) σ))
  {T : M.Ty (M.ext Γ (S.W A B))} {T' : M.Ty (M.ext Δ (S.W A' B'))}
  (eT : M.TyEq T' (M.subTy T (liftE σ eW)))
  (eF : M.TyEq (S.stepF A' B') (M.subTy (S.stepF A B) (liftE σ eA)))
  (eH : M.TyEq (S.stepH A' B' T') (M.subTy (S.stepH A B T) (S.liftF σ eA eF)))

/-- A type equal to `T[sup x f]` is, along `σ.A.F.H`, equal to `T'[sup x f]`. -/
def supTyNat {T₀ : M.Ty (S.stepObj A B T)} (e : M.TyEq T₀ (M.subTy T (S.supH A B T))) :
    M.TyEq (M.subTy T₀ (S.liftH σ eA eF T eH)) (M.subTy T' (S.supH A' B' T')) :=
  M.tyTrans (tySub e _) (M.tyTrans (subSub _ _ _)
    (M.tyTrans (tyHom T (S.supH_nat σ eA eB eW eF T eH))
      (M.tyTrans (M.tySymm (subSub _ _ _)) (tySub (M.tySymm eT) _))))

end

namespace Sound
variable (S : TTModel M)

def wrecEq {Γ A A' B B' K K' d d' w} (_rK : SoundG S (.W A B :: Γ) (.ty K))
    (rA : SoundG S Γ (.eqty A A')) (rB : SoundG S (A :: Γ) (.eqty B B'))
    (rK : SoundG S (.W A B :: Γ) (.eqty K K'))
    (_rd : SoundG S (Raw.stepCtx A B K Γ) (.tm d (Raw.atSup A B K)))
    (rdd : SoundG S (Raw.stepCtx A B K Γ) (.eqtm d d' (Raw.atSup A B K)))
    (rw : SoundG S Γ (.tm w (.W A B))) :
    SoundG S Γ (.eqtm (.wrec A B K d w) (.wrec A' B' K' d' w) (K.inst w)) :=
  (rA.1, fun c =>
    let ⟨yA, yA', eA⟩ := rA.2 c
    let ⟨yB, yB'', eB⟩ := rB.2 ⟨c, yA⟩
    let eA1 := swapE eA
    let tB := (transport S (Respects.up (Respects.id (en S c)) eA1) B').2 yB''
    let eB1 := M.tyTrans tB.2 (tySub (M.tySymm eB) _)
    let eW1 := S.W_subE (C.id _) eA1 eB1
    let ⟨yC, yC'', eC⟩ := rK.2 ⟨c, wI S yA yB⟩
    let tC := (transport S (Respects.up (Respects.id (en S c)) eW1) K').2 yC''
    let eC1 := M.tyTrans tC.2 (tySub (M.tySymm eC) _)
    let eF1 := S.stepF_sub (C.id _) eA1 eB1 eW1
    let eH1 := S.stepH_sub (C.id _) eA1 eB1 eW1 eF1 _ eC1
    let st := stepI S yA yB yC
    let R := stepRespects S _ _ st.eF _ st.eH (en S c)
    let ⟨xd, xd'', zd, ed, hd⟩ := rdd.2 ⟨⟨⟨c, yA⟩, st.F⟩, st.H⟩
    let td := (transport S R d).1 xd
    let edθ := stepTy S yA yB st.eF yC st.eH xd zd ed
    let td' := (transport S (R.comp ((((Respects.id (en S c)).up eA1).up eF1).up eH1)) d').1 xd''
    let edR := M.tyTrans td'.2.1 (M.tyTrans (tySub (M.tySymm hd.1) _)
      (M.tyTrans (M.tySymm (subSub _ _ _)) (supTyNat S (C.id _) eA1 eB1 eW1 eC1 eF1 eH1 edθ)))
    let ⟨xw, yw, ew⟩ := rw.2 c
    let ew' := M.tyTrans ew (cohTy S (.W A B) (wI S yA yB) yw)
    let ewR := M.tyTrans ew' (M.tySymm (M.tyTrans eW1 (M.subTy_id _)))
    let r := (reindexing S _ _ (Interprets.single S xw ew') K).2 yC
    ⟨⟨yA, yB, yC, td.1, M.tyTrans td.2.1 edθ, xw, ew'⟩, ⟨yA', tB.1, tC.1, td'.1, edR, xw, ewR⟩,
      r.1, M.tySymm r.2,
      TmH.symm (TmH.trans (S.wrec_sub (C.id _) eA1 eB1 eW1 eC1 eF1 eH1
        (TmH.convSub _ _ (TmH.trans td'.2 (TmH.trans (TmH.sub (TmH.symm hd) _)
          (TmH.trans (TmH.subComp _ _ _) (TmH.sub (TmH.symm td.2) _)))))
        (TmH.convSub _ _ (TmH.symm (TmH.subId _)))) (TmH.subId _))⟩)

end Sound

/-! ## The rule `wrecB`

`wrec A B K d (sup A B a f) ≡ d[a, f, recs]`, with `recs = λ b : B[a]. wrec … (f b)`. The
recursive call is interpreted over `ρ.D` for any `D` equal to `B[a]` (`bodyI`): over the
interpretation of `B.inst a` it is the body of the interpretation of `recs`, over `B[a]` itself it
is the recursive call of the law `wrec_beta`, and the two are equal by coherence. -/

/-- The recursion at the identity: `wrec T d w' = wrec T d w` for `w' = w`. -/
def wrecW (S : TTModel M) {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)}
    (T : M.Ty (M.ext Γ (S.W A B))) (d : M.Tm (S.stepObj A B T) (M.subTy T (S.supH A B T)))
    {w w' : M.Tm Γ (S.W A B)} (h : TmH M w' w) : TmH M (S.wrec T d w') (S.wrec T d w) :=
  let eA : M.TyEq A (M.subTy A (C.id Γ)) := M.tySymm (M.subTy_id A)
  let hA := liftE_idE eA
  let eB : M.TyEq B (M.subTy B (liftE (C.id Γ) eA)) :=
    M.tySymm (M.tyTrans (tyHom B hA) (M.subTy_id B))
  let eW : M.TyEq (S.W A B) (M.subTy (S.W A B) (C.id Γ)) := M.tySymm (M.subTy_id _)
  let eT : M.TyEq T (M.subTy T (liftE (C.id Γ) eW)) :=
    M.tySymm (M.tyTrans (tyHom T (liftE_idE eW)) (M.subTy_id T))
  let eF' : M.TyEq (S.stepF A B) (M.subTy (S.stepF A B) (C.id _)) := M.tySymm (M.subTy_id _)
  let eF : M.TyEq (S.stepF A B) (M.subTy (S.stepF A B) (liftE (C.id Γ) eA)) :=
    M.tyTrans eF' (tyHom _ (C.symm hA))
  let hF : C.Eq (S.liftF (C.id Γ) eA eF) (C.id _) := C.trans (liftE_congr hA eF eF') (liftE_idE eF')
  let eH' : M.TyEq (S.stepH A B T) (M.subTy (S.stepH A B T) (C.id _)) := M.tySymm (M.subTy_id _)
  let eH : M.TyEq (S.stepH A B T) (M.subTy (S.stepH A B T) (S.liftF (C.id Γ) eA eF)) :=
    M.tyTrans eH' (tyHom _ (C.symm hF))
  let hH : C.Eq (S.liftH (C.id Γ) eA eF T eH) (C.id _) := C.trans (liftE_congr hF eH eH') (liftE_idE eH')
  TmH.trans (S.wrec_sub (C.id Γ) eA eB eW eT eF eH (TmH.symm (TmH.trans (TmH.subHom d hH) (TmH.subId d)))
    (TmH.trans h (TmH.symm (TmH.subId w)))) (TmH.subId _)

section
variable (S : TTModel M) {X : C.Obj} {ρ : Env M X} {A B K d a f : Raw}
  (yA : (ITy S A X ρ).Carrier) (yB : (ITy S B _ (ρ.ext (tyI S yA))).Carrier)
  (yC : (ITy S K _ (ρ.ext (S.W (tyI S yA) (tyI S yB)))).Carrier)
  (xa : (ITm S a X ρ).Carrier) (ea : M.TyEq ((ITm S a X ρ).ty xa) (tyI S yA))
  (xf : (ITm S f X ρ).Carrier)
  (ef : M.TyEq ((ITm S f X ρ).ty xf)
    (S.Pi (M.subTy (tyI S yB) (sec M (M.conv ea ((ITm S a X ρ).tm xa))))
      (M.subTy (S.W (tyI S yA) (tyI S yB)) (M.p _))))
  (yBa : (ITy S (B.inst a) X ρ).Carrier)
  (eBa : M.TyEq (tyI S yBa) (M.subTy (tyI S yB) (sec M (M.conv ea ((ITm S a X ρ).tm xa)))))
  (xd : (ITm S d _ (stepEnv S ρ (tyI S yA) (tyI S yB) (tyI S yC))).Carrier)
  (ed : M.TyEq ((ITm S d _ _).ty xd)
    (M.subTy (tyI S yC) (S.supH (tyI S yA) (tyI S yB) (tyI S yC))))
  (D : M.Ty X) (eD : M.TyEq D (M.subTy (tyI S yB) (sec M (M.conv ea ((ITm S a X ρ).tm xa)))))

/-- `a`, converted to `A`. -/
abbrev aI : M.Tm X (tyI S yA) := M.conv ea ((ITm S a X ρ).tm xa)

/-- `B[a]`, weakened by `D`. -/
abbrev baW := wkTy S D yBa
/-- `W A B`, weakened by `B[a]`. -/
abbrev wwI := wkTy S (tyI S yBa) (wI S yA yB)
/-- `W A B`, weakened by `B[a]` and renamed by `upR succ`. -/
abbrev wwrI :=
  (renameI S (liftE (M.p D) (baW S yBa D).2) (Raw.upR .succ)
    (Renames.up (Renames.wk ρ D) (baW S yBa D).2) (Raw.W A B).wk).2 (wwI S yA yB yBa).1

def eWwr : M.TyEq (tyI S (wwrI S yA yB yBa D).1)
    (M.subTy (S.W (tyI S yA) (tyI S yB)) (C.comp (M.p D) (M.p (tyI S (baW S yBa D).1)))) :=
  M.tyTrans (wwrI S yA yB yBa D).2 (M.tyTrans (subSubR (wwI S yA yB yBa).2 _) (tyHom _ (liftE_p _ _)))

def eDomI : M.TyEq (tyI S (baW S yBa D).1) (M.subTy (M.subTy (tyI S yB) (sec M (aI S yA xa ea))) (M.p D)) :=
  M.tyTrans (baW S yBa D).2 (tySub eBa _)

/-- `f b`, over `ρ.D`. -/
def recArgI : (ITm S (Raw.recArg A B a f) _ (ρ.ext D)).Carrier :=
  { A := (baW S yBa D).1, B := (wwrI S yA yB yBa D).1, f := (wkTm S D xf).1,
    a := ⟨⟨by simp [Env.length_ext]⟩⟩,
    ef := M.tyTrans (wkTm S D xf).2.1 (M.tyTrans (tySub ef _) (M.tySymm (S.Pi_subE (M.p D)
      (eDomI S yA yB xa ea yBa eBa D)
      (M.tyTrans (eWwr S yA yB yBa D) (M.tySymm (M.tyTrans (subSub _ _ _) (tyHom _ (liftE_p _ _)))))))),
    ea := M.tyTrans (tySub eD _) (M.tySymm (eDomI S yA yB xa ea yBa eBa D)) }

/-- `A`, weakened by `D`. -/
abbrev aB := wkTy S D yA
/-- `B`, renamed by `upR succ`. -/
abbrev bB :=
  (renameI S (liftE (M.p D) (aB S yA D).2) (Raw.upR .succ) (Renames.up (Renames.wk ρ D) (aB S yA D).2) B).2 yB

def eWb : M.TyEq (S.W (tyI S (aB S yA D).1) (tyI S (bB S yA yB D).1))
    (M.subTy (S.W (tyI S yA) (tyI S yB)) (M.p D)) :=
  S.W_subE _ (aB S yA D).2 (bB S yA yB D).2

/-- `K`, renamed by `upR succ`. -/
abbrev cB :=
  (renameI S (liftE (M.p D) (eWb S yA yB D)) (Raw.upR .succ)
    (Renames.up (Renames.wk ρ D) (eWb S yA yB D)) K).2 yC

abbrev eFb := S.stepF_sub (M.p D) (aB S yA D).2 (bB S yA yB D).2 (eWb S yA yB D)
abbrev eHb := S.stepH_sub (M.p D) (aB S yA D).2 (bB S yA yB D).2 (eWb S yA yB D) (eFb S yA yB D) _
  (cB S yA yB yC D).2

/-- `d`, renamed by `upR (upR (upR succ))`. -/
abbrev dB :=
  (renameI S (S.liftH (M.p D) (aB S yA D).2 (eFb S yA yB D) _ (eHb S yA yB yC D))
    (Raw.upR (Raw.upR (Raw.upR .succ)))
    (Renames.up (Renames.up (Renames.up (Renames.wk ρ D) (aB S yA D).2) (eFb S yA yB D))
      (eHb S yA yB yC D)) d).1 xd

def ewB : M.TyEq ((ITm S _ _ _).ty (recArgI S yA yB xa ea xf ef yBa eBa D eD))
    (S.W (tyI S (aB S yA D).1) (tyI S (bB S yA yB D).1)) :=
  M.tyTrans (subSubR (eWwr S yA yB yBa D) _) (M.tyTrans (tyHom _ (compSec _ _)) (M.tySymm (eWb S yA yB D)))

/-- The recursive call `wrec A B K d (f b)`, over `ρ.D`. -/
def bodyI : (ITm S (.wrec A.wk (B.ren (Raw.upR .succ)) (K.ren (Raw.upR .succ))
    (d.ren (Raw.upR (Raw.upR (Raw.upR .succ)))) (Raw.recArg A B a f)) _ (ρ.ext D)).Carrier :=
  { A := (aB S yA D).1, B := (bB S yA yB D).1, C := (cB S yA yB yC D).1,
    d := (dB S yA yB yC xd D).1,
    ed := M.tyTrans (dB S yA yB yC xd D).2.1 (supTyNat S (M.p D) (aB S yA D).2 (bB S yA yB D).2
      (eWb S yA yB D) (cB S yA yB yC D).2 (eFb S yA yB D) (eHb S yA yB yC D) ed),
    w := recArgI S yA yB xa ea xf ef yBa eBa D eD, ew := ewB S yA yB xa ea xf ef yBa eBa D eD }

end

section
variable (S : TTModel M) {X : C.Obj} {ρ : Env M X} {A B K d a f : Raw}
  (yA : (ITy S A X ρ).Carrier) (yB : (ITy S B _ (ρ.ext (tyI S yA))).Carrier)
  (yC : (ITy S K _ (ρ.ext (S.W (tyI S yA) (tyI S yB)))).Carrier)
  (xa : (ITm S a X ρ).Carrier) (ea : M.TyEq ((ITm S a X ρ).ty xa) (tyI S yA))
  (xf : (ITm S f X ρ).Carrier)
  (ef : M.TyEq ((ITm S f X ρ).ty xf)
    (S.Pi (M.subTy (tyI S yB) (sec M (M.conv ea ((ITm S a X ρ).tm xa))))
      (M.subTy (S.W (tyI S yA) (tyI S yB)) (M.p _))))
  (yBa : (ITy S (B.inst a) X ρ).Carrier)
  (eBa : M.TyEq (tyI S yBa) (M.subTy (tyI S yB) (sec M (M.conv ea ((ITm S a X ρ).tm xa)))))
  (xd : (ITm S d _ (stepEnv S ρ (tyI S yA) (tyI S yB) (tyI S yC))).Carrier)
  (ed : M.TyEq ((ITm S d _ _).ty xd)
    (M.subTy (tyI S yC) (S.supH (tyI S yA) (tyI S yB) (tyI S yC))))

/-- `f : (B → W A B)[a]`. -/
def eF₁ : M.TyEq ((ITm S f X ρ).ty xf) (M.subTy (S.stepF (tyI S yA) (tyI S yB)) (sec M (aI S yA xa ea))) :=
  M.tyTrans ef (S.Pi_subE _ (M.tyRefl _) (M.tySymm (M.tyTrans (sub3 _ _ _ _)
    (tyHom _ (C.trans (compLiftE _ _ _) (C.trans (C.comp_congr (sec_p _) (C.refl _)) (C.id_comp _)))))))

/-- `⟨a, f⟩ : X → X.A.F`. -/
abbrev ζ1 : C.Hom X (S.objF (tyI S yA) (tyI S yB)) :=
  M.pair (sec M (aI S yA xa ea)) (M.conv (eF₁ S yA yB xa ea xf ef) ((ITm S f X ρ).tm xf))

def eD1 : M.TyEq (tyI S yBa) (M.subTy (S.bF (tyI S yA) (tyI S yB)) (ζ1 S yA yB xa ea xf ef)) :=
  M.tyTrans eBa (M.tySymm (subSubHom _ _ _ (M.p_pair _ _)))

/-- `(p² ∘ ⟨a, f⟩) ∘ p = p`. -/
def hz : C.Eq (C.comp (C.comp (S.p2 (tyI S yA) (tyI S yB)) (ζ1 S yA yB xa ea xf ef)) (M.p (tyI S yBa)))
    (M.p (tyI S yBa)) :=
  C.trans (C.comp_congr (C.trans (compPair _ _ _) (sec_p _)) (C.refl _)) (C.id_comp _)

/-- `⟨p, f b⟩ = ⟨γ, f b⟩ ∘ ⟨a, f⟩.B`, over `X.B[a]`. -/
def m5 : C.Eq
    (C.comp (liftE (M.p (tyI S yBa)) (eWb S yA yB (tyI S yBa)))
      (sec M (M.conv (ewB S yA yB xa ea xf ef yBa eBa _ eBa)
        ((ITm S _ _ _).tm (recArgI S yA yB xa ea xf ef yBa eBa _ eBa)))))
    (C.comp (S.subF (tyI S yA) (tyI S yB)) (liftE (ζ1 S yA yB xa ea xf ef) (eD1 S yA yB xa ea xf ef yBa eBa))) :=
  let h := hz S yA yB xa ea xf ef yBa
  homExt
    (C.trans (C.trans (C.assoc _ _ _) (C.trans (C.comp_congr (liftE_p _ _) (C.refl _)) (compSec _ _)))
      (C.symm (C.trans (subF_pAt S _ _) h)))
    (TmH.trans (TmH.trans (qComp (liftE_q _ _) _) (TmH.trans (sec_q _) (TmH.conv _ _)))
      (TmH.symm (subF_qAt S _ (eD1 S yA yB xa ea xf ef yBa eBa) (baW S yBa _).2
        (M.tyTrans (eWwr S yA yB yBa _) (tyHom _ (C.comp_congr (C.symm h) (C.refl _))))
        (TmH.convL _ (TmH.trans (wkTm S _ xf).2
          (TmH.sub (TmH.symm (TmH.trans (TmH.qPair _ _) (TmH.conv _ _))) _)))
        (TmH.conv _ _))))

/-- `K[f b]`, over `ρ.B[a]`. -/
abbrev cR :=
  (reindexing S _ _ (Interprets.single S (recArgI S yA yB xa ea xf ef yBa eBa _ eBa)
    (ewB S yA yB xa ea xf ef yBa eBa _ eBa)) (K.ren (Raw.upR .succ))).2 (cB S yA yB yC (tyI S yBa)).1

/-- `recs = λ b : B[a]. wrec … (f b)`. -/
def recsI : (ITm S (Raw.recs A B K d a f) X ρ).Carrier :=
  { a := yBa, b := (cR S yA yB yC xa ea xf ef yBa eBa).1,
    t := bodyI S yA yB yC xa ea xf ef yBa eBa xd ed _ eBa,
    e := M.tySymm (cR S yA yB yC xa ea xf ef yBa eBa).2 }

def eRecs : M.TyEq ((ITm S _ _ _).ty (recsI S yA yB yC xa ea xf ef yBa eBa xd ed))
    (M.subTy (S.stepH (tyI S yA) (tyI S yB) (tyI S yC)) (ζ1 S yA yB xa ea xf ef)) :=
  S.Pi_subE _ (eD1 S yA yB xa ea xf ef yBa eBa)
    (M.tyTrans (cR S yA yB yC xa ea xf ef yBa eBa).2 (M.tyTrans (subSubR (cB S yA yB yC _).2 _)
      (M.tyTrans (tyHom _ (m5 S yA yB xa ea xf ef yBa eBa)) (M.tySymm (subSub _ _ _)))))

/-- `⟨a, f, recs⟩ : X → X.A.F.H`. -/
abbrev ζ3 : C.Hom X (S.stepObj (tyI S yA) (tyI S yB) (tyI S yC)) :=
  M.pair (ζ1 S yA yB xa ea xf ef)
    (M.conv (eRecs S yA yB yC xa ea xf ef yBa eBa xd ed)
      ((ITm S _ _ _).tm (recsI S yA yB yC xa ea xf ef yBa eBa xd ed)))

/-- `⟨a, f, recs⟩` interprets the substitution `sub3 a f recs`. -/
def sub3I : Interprets S (ζ3 S yA yB yC xa ea xf ef yBa eBa xd ed) (Raw.sub3 a f (Raw.recs A B K d a f))
    (stepEnv S ρ (tyI S yA) (tyI S yB) (tyI S yC)) ρ
  | 0, _ => ⟨recsI S yA yB yC xa ea xf ef yBa eBa xd ed, TmH.symm (TmH.trans (TmH.qPair _ _) (TmH.conv _ _))⟩
  | 1, _ => ⟨xf, TmH.symm (TmH.trans (TmH.symm (TmH.subComp _ _ _))
      (TmH.trans (TmH.subHom _ (M.p_pair _ _)) (TmH.trans (TmH.qPair _ _) (TmH.conv _ _))))⟩
  | 2, _ => ⟨xa, TmH.symm (TmH.trans (TmH.symm (TmH.subComp _ _ _))
      (TmH.trans (TmH.subHom _ (M.p_pair _ _)) (TmH.trans (TmH.symm (TmH.subComp _ _ _))
        (TmH.trans (TmH.subHom _ (M.p_pair _ _)) (TmH.trans (sec_q _) (TmH.conv _ _))))))⟩
  | i + 3, h =>
    have hi : i < ρ.length := by simpa [Env.length_ext] using h
    let g := Env.get3 ρ (tyI S yA) (S.stepF (tyI S yA) (tyI S yB)) (S.stepH (tyI S yA) (tyI S yB) (tyI S yC)) i hi
    ⟨⟨⟨hi⟩⟩, TmH.symm (TmH.trans (TmH.sub g.2 _) (TmH.trans (TmH.symm (TmH.subComp _ _ _))
      (TmH.trans (TmH.subHom _ (C.trans (compPair _ _ _) (C.trans (compPair _ _ _) (sec_p _))))
        (TmH.subId _))))⟩

/-- **β**, from the law `wrec_beta`. -/
def betaI : TmH M
    (S.wrec (tyI S yC) (M.conv ed ((ITm S d _ _).tm xd))
      (S.sup (aI S yA xa ea) (M.conv ef ((ITm S f X ρ).tm xf))))
    (M.subTm (M.conv ed ((ITm S d _ _).tm xd)) (ζ3 S yA yB yC xa ea xf ef yBa eBa xd ed)) :=
  let D := M.subTy (tyI S yB) (sec M (aI S yA xa ea))
  S.wrec_beta (aB S yA D).2 (bB S yA yB D).2 (eWb S yA yB D) (cB S yA yB yC D).2 (eFb S yA yB D)
    (eHb S yA yB yC D)
    (TmH.convSub _ _ (dB S yA yB yC xd D).2)
    (TmH.convL _ (S.app_congr (eDomI S yA yB xa ea yBa eBa D)
      (M.tyTrans (eWwr S yA yB yBa D) (M.tySymm (M.tyTrans (sub3 _ _ _ _)
        (tyHom _ (C.trans (C.comp_congr (lift_p _ _) (C.refl _)) (compExtEq _ _))))))
      (TmH.convL _ (TmH.convR _ (TmH.trans (wkTm S D xf).2 (TmH.sub (TmH.symm (TmH.conv _ _)) _))))
      (TmH.conv _ _)))
    (TmH.convL _ (TmH.symm (TmH.conv _ _)))
    (TmH.convL _ (S.lam_congr eBa (TmH.convL _ (swapTmEq eBa
      ((coherence S _ (Respects.up (Respects.id ρ) (swapE eBa)) _).1
        (bodyI S yA yB yC xa ea xf ef yBa eBa xd ed _ eBa)
        (bodyI S yA yB yC xa ea xf ef yBa eBa xd ed D (M.tyRefl _)))))))

end

namespace Sound
variable (S : TTModel M)

def wrecB {Γ A B K d a f} (rA : SoundG S Γ (.ty A)) (rB : SoundG S (A :: Γ) (.ty B))
    (rK : SoundG S (.W A B :: Γ) (.ty K))
    (rd : SoundG S (Raw.stepCtx A B K Γ) (.tm d (Raw.atSup A B K)))
    (ra : SoundG S Γ (.tm a A)) (rf : SoundG S Γ (.tm f (.pi (B.inst a) (Raw.W A B).wk))) :
    SoundG S Γ (.eqtm (.wrec A B K d (.sup A B a f)) (d.sub (Raw.sub3 a f (Raw.recs A B K d a f)))
      (K.inst (.sup A B a f))) :=
  (rA.1, fun c =>
    let yA := rA.2 c
    let yB := rB.2 ⟨c, yA⟩
    let yC := rK.2 ⟨c, wI S yA yB⟩
    let st := stepI S yA yB yC
    let ⟨xd, yd, ed⟩ := rd.2 ⟨⟨⟨c, yA⟩, st.F⟩, st.H⟩
    let td := (transport S (stepRespects S _ _ st.eF _ st.eH (en S c)) d).1 xd
    let ed' := M.tyTrans td.2.1 (stepTy S yA yB st.eF yC st.eH xd yd ed)
    let ⟨xa, ya, ea⟩ := ra.2 c
    let ea1 := M.tyTrans ea (cohTy S A yA ya)
    let ⟨xf, yf, ef⟩ := rf.2 c
    let ef1 := supFunTy S yA yB xa ea1 yf ef
    let yBa := (reindexing S _ _ (Interprets.single S xa ea1) B).2 yB
    let xw : (ITm S (.sup A B a f) _ (en S c)).Carrier := ⟨yA, yB, xa, ea1, xf, ef1⟩
    let r := (reindexing S _ _ (Interprets.single S xw (M.tyRefl _)) K).2 yC
    let y := (reindexing S _ _ (sub3I S yA yB yC xa ea1 xf ef1 yBa.1 yBa.2 td.1 ed') d).1 td.1
    ⟨⟨yA, yB, yC, td.1, ed', xw, M.tyRefl _⟩, y.1, r.1, M.tySymm r.2,
      TmH.trans (wrecW S _ _ (TmH.conv _ _))
        (TmH.trans (betaI S yA yB yC xa ea1 xf ef1 yBa.1 yBa.2 td.1 ed')
          (TmH.trans (TmH.sub (TmH.conv _ _) _) (TmH.symm y.2)))⟩)

end Sound


/-! ## Soundness -/

/-- The stronger statement for every derivation, by recursion on it: one lemma for each rule. -/
def sound (S : TTModel M) : {Γ : List Raw} → {j : J} → Der Γ j → SoundG S Γ j
  | _, _, .var d0 => Sound.var S (sound S d0)
  | _, _, .wk d0 d1 => Sound.wk S (sound S d0) (sound S d1)
  | _, _, .sub d0 d1 => Sound.sub S (sound S d0) (sound S d1)
  | _, _, .rflTy d0 => Sound.rflTy S (sound S d0)
  | _, _, .symTy d0 => Sound.symTy S (sound S d0)
  | _, _, .trTy d0 d1 => Sound.trTy S (sound S d0) (sound S d1)
  | _, _, .rfl d0 => Sound.rfl S (sound S d0)
  | _, _, .sym d0 => Sound.sym S (sound S d0)
  | _, _, .tr d0 d1 => Sound.tr S (sound S d0) (sound S d1)
  | _, _, .conv d0 d1 => Sound.conv S (sound S d0) (sound S d1)
  | _, _, .convEq d0 d1 => Sound.convEq S (sound S d0) (sound S d1)
  | _, _, .congTy d0 d1 d2 d3 => Sound.congTy S (sound S d0) (sound S d1) (sound S d2) (sound S d3)
  | _, _, .cong d0 d1 d2 d3 => Sound.cong S (sound S d0) (sound S d1) (sound S d2) (sound S d3)
  | _, _, .univ => Sound.univ S
  | _, _, .el d0 => Sound.el S (sound S d0)
  | _, _, .elEq d0 => Sound.elEq S (sound S d0)
  | _, _, .empty => Sound.empty S
  | _, _, .abort d0 d1 => Sound.abort S (sound S d0) (sound S d1)
  | _, _, .abortEq d0 d1 => Sound.abortEq S (sound S d0) (sound S d1)
  | _, _, .unit => Sound.unit S
  | _, _, .star => Sound.star S
  | _, _, .unitEta d0 => Sound.unitEta S (sound S d0)
  | _, _, .pi d0 d1 => Sound.pi S (sound S d0) (sound S d1)
  | _, _, .piU d0 d1 => Sound.piU S (sound S d0) (sound S d1)
  | _, _, .piEq d0 d1 => Sound.piEq S (sound S d0) (sound S d1)
  | _, _, .lam d0 d1 => Sound.lam S (sound S d0) (sound S d1)
  | _, _, .lamEq d0 d1 d2 => Sound.lamEq S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .app d0 d1 d2 d3 => Sound.app S (sound S d0) (sound S d1) (sound S d2) (sound S d3)
  | _, _, .appEq d0 d1 d2 d3 => Sound.appEq S (sound S d0) (sound S d1) (sound S d2) (sound S d3)
  | _, _, .beta d0 d1 => Sound.beta S (sound S d0) (sound S d1)
  | _, _, .eta d0 d1 d2 => Sound.eta S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .sig d0 d1 => Sound.sig S (sound S d0) (sound S d1)
  | _, _, .sigU d0 d1 => Sound.sigU S (sound S d0) (sound S d1)
  | _, _, .sigEq d0 d1 => Sound.sigEq S (sound S d0) (sound S d1)
  | _, _, .pair d0 d1 d2 => Sound.pair S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .pairEq d0 d1 d2 d3 => Sound.pairEq S (sound S d0) (sound S d1) (sound S d2) (sound S d3)
  | _, _, .fst d0 d1 d2 => Sound.fst S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .fstEq d0 d1 d2 => Sound.fstEq S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .snd d0 d1 d2 => Sound.snd S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .sndEq d0 d1 d2 => Sound.sndEq S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .fstB d0 d1 d2 => Sound.fstB S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .sndB d0 d1 d2 => Sound.sndB S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .sigEta d0 d1 d2 => Sound.sigEta S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .id d0 d1 d2 => Sound.id S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .idU d0 d1 d2 => Sound.idU S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .idEq d0 d1 d2 => Sound.idEq S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .refl d0 => Sound.refl S (sound S d0)
  | _, _, .reflEq d0 d1 => Sound.reflEq S (sound S d0) (sound S d1)
  | _, _, .reflect d0 d1 d2 => Sound.reflect S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .uip d0 => Sound.uip S (sound S d0)
  | _, _, .bool => Sound.bool S
  | _, _, .tt => Sound.tt S
  | _, _, .ff => Sound.ff S
  | _, _, .ite d0 d1 d2 d3 => Sound.ite S (sound S d0) (sound S d1) (sound S d2) (sound S d3)
  | _, _, .iteEq d0 d1 d2 d3 => Sound.iteEq S (sound S d0) (sound S d1) (sound S d2) (sound S d3)
  | _, _, .iteT d0 d1 d2 => Sound.iteT S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .iteF d0 d1 d2 => Sound.iteF S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .prop => Sound.prop S
  | _, _, .plift d0 => Sound.plift S (sound S d0)
  | _, _, .all d0 d1 => Sound.all S (sound S d0) (sound S d1)
  | _, _, .allEq d0 d1 => Sound.allEq S (sound S d0) (sound S d1)
  | _, _, .allI d0 d1 d2 => Sound.allI S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .allIEq d0 d1 d2 => Sound.allIEq S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .allE d0 d1 d2 => Sound.allE S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .allEEq d0 d1 d2 d3 => Sound.allEEq S (sound S d0) (sound S d1) (sound S d2) (sound S d3)
  | _, _, .irr d0 d1 d2 => Sound.irr S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .exf d0 => Sound.exf S (sound S d0)
  | _, _, .W d0 d1 => Sound.W S (sound S d0) (sound S d1)
  | _, _, .WU d0 d1 => Sound.WU S (sound S d0) (sound S d1)
  | _, _, .WEq d0 d1 => Sound.WEq S (sound S d0) (sound S d1)
  | _, _, .sup d0 d1 d2 => Sound.sup S (sound S d0) (sound S d1) (sound S d2)
  | _, _, .supEq d0 d1 d2 d3 => Sound.supEq S (sound S d0) (sound S d1) (sound S d2) (sound S d3)
  | _, _, .wrec d0 d1 d2 d3 d4 =>
      Sound.wrec S (sound S d0) (sound S d1) (sound S d2) (sound S d3) (sound S d4)
  | _, _, .wrecEq d0 d1 d2 d3 d4 d5 d6 =>
      Sound.wrecEq S (sound S d0) (sound S d1) (sound S d2) (sound S d3) (sound S d4) (sound S d5) (sound S d6)
  | _, _, .wrecB d0 d1 d2 d3 d4 d5 =>
      Sound.wrecB S (sound S d0) (sound S d1) (sound S d2) (sound S d3) (sound S d4) (sound S d5)

/-- **(e) Soundness**: a derivation of `Γ ⊢ j` gives an interpretation of `Γ` and one of `j` over
it, in any CwF with the structure `TTModel`. -/
def soundness (S : TTModel M) : SoundnessStatement S := fun d =>
  let r := sound S d
  ⟨r.1, r.2 r.1⟩

end TTinZFC.Coherence
