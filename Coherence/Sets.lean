import Coherence.Soundness
import TTinZFC.Model
import TTinZFC.ModelExamples
/-!
# 4. The instance in `sets`

* `setsUPi`: the category with families `sets` of `CwF.lean` has a universe and Π-types, from the
  definitions of `CwF.lean` and `Pi.lean` (`U`, `El`, `Pi`, `Pi.U`, `lam`, `app` and their laws).
  Congruence along `extEq` is congruence on `Γ.A`, since `⟨p, q⟩ = id`; congruence of `app` is
  `app_sub` at the identity. The equalities of types of `app` and of the reindexing of `π` are
  derived from the laws of the CwF.
* Soundness applied to `dPolyId`; the ZFC proof of membership is checked with `check`.
* `erase` removes the annotations. The formula of every interpretation of `t` in `sets` is
  `den (erase t)`, over an interpretation of a context, whose formula is `ctx` of the erased
  context (`fml_interp`, `ctx_fml`).
* As a corollary of soundness, every derivation of this fragment gives `Prf ZFC [] (judg Γ j)`
  for the erased judgement (`interpretation`).
-/

namespace TTinZFC.Coherence

universe u v w u' v' w'

open TTinZFC.Cat (Obj Hom FEq FEqC)

/-- Equal arguments. -/
theorem cong₂ {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β} (h₁ : a = a') (h₂ : b = b') :
    f a b = f a' b' := by rw [h₁, h₂]

/-! ## Laws of a CwF for sections and `extEq` -/

section
variable {C : ECat.{u, v, w}} {M : ECwF.{u, v, w, u', v', w'} C} {X Y : C.Obj}

/-- `extEq e ∘ ⟨id, a⟩ = ⟨id, a'⟩` for `a = a'`. -/
def extEq_sec {A A' : M.Ty X} (e : M.TyEq A A') {a : M.Tm X A} {a' : M.Tm X A'}
    (h : TmH M a a') : C.Eq (C.comp (extEq M e) (sec M a)) (sec M a') :=
  homExt (C.trans (pComp (extEq_p e) _) (C.trans (sec_p a) (C.symm (sec_p a'))))
    (TmH.trans (qComp (extEq_q e) _) (TmH.trans (sec_q a) (TmH.trans h (TmH.symm (sec_q a')))))

/-- `⟨id, a⟩ ∘ σ = σ.A ∘ ⟨id, a[σ]⟩`. -/
def sec_comp (σ : C.Hom Y X) {A : M.Ty X} (a : M.Tm X A) :
    C.Eq (C.comp (sec M a) σ) (C.comp (lift M σ A) (sec M (M.subTm a σ))) :=
  homExt
    (C.trans (pComp (sec_p a) σ) (C.trans (C.id_comp σ) (C.symm (C.trans (pComp (lift_p σ A) _)
      (C.trans (C.symm (C.assoc _ _ _)) (C.trans (C.comp_congr (C.refl σ) (sec_p _)) (C.comp_id σ)))))))
    (TmH.trans (qComp (sec_q a) σ) (TmH.symm (TmH.trans (qComp (lift_q σ A) _) (sec_q _))))

/-- `extEq e' ∘ extEq e = id`. -/
def extEq_inv {A A' : M.Ty X} (e : M.TyEq A A') (e' : M.TyEq A' A) :
    C.Eq (C.comp (extEq M e') (extEq M e)) (C.id (M.ext X A)) :=
  homExt (C.trans (pComp (extEq_p e') _) (C.trans (extEq_p e) (C.symm (C.comp_id _))))
    (TmH.trans (qComp (extEq_q e') _) (TmH.trans (extEq_q e) (TmH.symm (TmH.subId _))))

/-- The type of `app f a` respects equality. -/
def appTyCongr {A A' : M.Ty X} {B : M.Ty (M.ext X A)} {B' : M.Ty (M.ext X A')} (e : M.TyEq A A')
    (hB : M.TyEq B (M.subTy B' (extEq M e))) {a : M.Tm X A} {a' : M.Tm X A'} (ha : TmH M a a') :
    M.TyEq (M.subTy B (sec M a)) (M.subTy B' (sec M a')) :=
  M.tyTrans (tySub hB _) (M.tyTrans (M.tySymm (M.subTy_comp B' _ _)) (tyHom B' (extEq_sec e ha)))

/-- The type of `app f a`, reindexed. -/
def appTySub (σ : C.Hom Y X) {A : M.Ty X} (B : M.Ty (M.ext X A)) (a : M.Tm X A) :
    M.TyEq (M.subTy (M.subTy B (sec M a)) σ) (M.subTy (M.subTy B (lift M σ A)) (sec M (M.subTm a σ))) :=
  M.tyTrans (M.tySymm (M.subTy_comp B _ σ)) (M.tyTrans (tyHom B (sec_comp σ a)) (M.subTy_comp B _ _))
end

/-! ## `sets` has a universe and Π -/

namespace Sets

/-- On `Γ.A`, a formula reindexed along `extEq e = ⟨p, q⟩` is unchanged. -/
def extEqFml {Γ : Obj} {A A' : CwF.Ty Γ} (e : CwF.sets.TyEq A A') (T : Fml) :
    FEq (CwF.ext Γ A).fml (Cat.compF T (extEq CwF.sets e).fml) T :=
  FEq.trans (Cat.comp_congrR T (CwF.EqH.pair_pq A)) (Cat.comp_id _ T)

/-- Congruence of `app` on formulas: `app_sub` at the identity. -/
def appFCongr {P f f' a a' : Fml} (hf : FEqC P f f') (ha : FEqC P a a') :
    FEqC P (CwF.appF f a) (CwF.appF f' a') :=
  FEq.trans (FEq.symm (Cat.comp_id P _))
    (FEq.symm (CwF.app_sub (Cat.id_fun P) (FEq.trans (FEq.symm hf) (FEq.symm (Cat.comp_id P _)))
      (FEq.trans (FEq.symm ha) (FEq.symm (Cat.comp_id P _)))))

def piCongr {Γ : Obj} {A A' : CwF.Ty Γ} {B : CwF.Ty (CwF.ext Γ A)} {B' : CwF.Ty (CwF.ext Γ A')}
    (e : CwF.sets.TyEq A A') (h : CwF.sets.TyEq B (CwF.sets.subTy B' (extEq CwF.sets e))) :
    CwF.sets.TyEq (CwF.Pi A B) (CwF.Pi A' B') :=
  CwF.Pi.congr e B B' (FEq.trans h (extEqFml e B'.fml))

/-- `(π a b)[σ] = π a[σ] b[σ.El a]`, as an equality of the types `Π (El a) (El b)`, which have the
same formulas. -/
def piSubTm {Γ Δ : Obj} (a : CwF.Tm Γ (CwF.U Γ)) (b : CwF.Tm (CwF.ext Γ (CwF.El a)) (CwF.U _))
    (σ : Hom Δ Γ) :
    let e₁ : CwF.sets.TyEq (CwF.sets.subTy (CwF.El a) σ) (CwF.El ((a.sub σ).conv (CwF.U_sub σ))) :=
      CwF.El_sub a σ
    let τ := Cat.comp (lift CwF.sets σ (CwF.El a)) (extEq CwF.sets (CwF.sets.tySymm e₁))
    CwF.sets.TyEq (CwF.sets.subTy (CwF.Pi (CwF.El a) (CwF.El b)) σ)
      (CwF.Pi (CwF.El ((a.sub σ).conv (CwF.U_sub σ))) (CwF.El ((b.sub τ).conv (CwF.U_sub τ)))) :=
  let e₁ : CwF.sets.TyEq (CwF.sets.subTy (CwF.El a) σ) (CwF.El ((a.sub σ).conv (CwF.U_sub σ))) :=
    CwF.El_sub a σ
  let H : CwF.setsCat.Eq (Cat.comp (Cat.comp (lift CwF.sets σ (CwF.El a))
      (extEq CwF.sets (CwF.sets.tySymm e₁))) (extEq CwF.sets e₁)) (lift CwF.sets σ (CwF.El a)) :=
    CwF.setsCat.trans (CwF.setsCat.symm (CwF.setsCat.assoc _ _ _))
      (CwF.setsCat.trans (CwF.setsCat.comp_congr (CwF.setsCat.refl _) (extEq_inv e₁ _))
        (CwF.setsCat.comp_id _))
  CwF.sets.tyTrans (CwF.Pi.sub (CwF.El a) (CwF.El b) σ)
    (piCongr e₁ (CwF.sets.tyTrans (tyHom (M := CwF.sets) (CwF.El b) (CwF.setsCat.symm H))
      (CwF.sets.tyTrans (CwF.sets.subTy_comp (CwF.El b) _ _) (tySub (M := CwF.sets) (FEq.refl _ _) _))))

/-- The law `pi_sub` of `UPi`. -/
def piSub {Γ Δ : Obj} (a : CwF.Tm Γ (CwF.U Γ)) (b : CwF.Tm (CwF.ext Γ (CwF.El a)) (CwF.U _))
    (σ : Hom Δ Γ) :
    TmH CwF.sets (CwF.sets.subTm (CwF.Pi.U a b) σ)
      (CwF.Pi.U (CwF.sets.conv (CwF.U_sub σ) (CwF.sets.subTm a σ))
        (CwF.sets.conv (CwF.U_sub _) (CwF.sets.subTm b
          (CwF.setsCat.comp (lift CwF.sets σ (CwF.El a))
            (extEq CwF.sets (CwF.sets.tySymm (B := CwF.El ((a.sub σ).conv (CwF.U_sub σ)))
              (CwF.El_sub a σ))))))) :=
  ⟨CwF.U_sub σ, piSubTm a b σ⟩

end Sets

open Sets in
/-- **`sets` has a universe and Π-types.** -/
def setsUPi : UPi CwF.sets where
  U := CwF.U
  U_sub := CwF.U_sub
  El := CwF.El
  El_congr e := e
  El_sub := CwF.El_sub
  Pi := CwF.Pi
  Pi_congr := piCongr
  Pi_sub := CwF.Pi.sub
  lam := CwF.lam
  app := CwF.app
  lam_congr {_ _ _ _ _ t t'} e h :=
    ⟨piCongr e h.1, CwF.lam.congr e t t' (FEq.trans h.2 (extEqFml e t'.fml))⟩
  app_congr e hB hf ha := ⟨appTyCongr e hB ha, appFCongr hf.2 ha.2⟩
  lam_sub t σ := ⟨CwF.Pi.sub _ _ σ, CwF.lam.sub t σ⟩
  app_sub {_ _ _ B} f a σ := ⟨appTySub σ B a, CwF.app.sub f a σ⟩
  beta := CwF.Pi.beta
  eta {Γ A _} f _ h := ⟨FEq.refl _ _, FEq.trans (CwF.lam_congr Γ.ex A.ex (FEq.refl _ _) h.2) (CwF.Pi.eta f)⟩
  pi := CwF.Pi.U
  El_pi _ _ := FEq.refl _ _
  pi_congr {_ a a' b b'} e h :=
    piCongr (A := CwF.El a) (A' := CwF.El a') (B := CwF.El b) (B' := CwF.El b') e h.2
  pi_sub := piSub

/-! ## Erasure, and the formulas of interpretations -/

/-- Remove the annotations. -/
def erase : Raw → TTinZFC.Tm
  | .var i => .var i
  | .univ => .univ
  | .pi A B => .pi (erase A) (erase B)
  | .lam A _ t => .lam (erase A) (erase t)
  | .app _ _ f a => .app (erase f) (erase a)

def eraseCtx (Γ : List Raw) : List TTinZFC.Tm := Γ.map erase

def eraseJ : J → TTinZFC.J
  | .ty A => .ty (erase A)
  | .tm t A => .tm (erase t) (erase A)
  | .eqty A B => .eqty (erase A) (erase B)
  | .eqtm t s A => .eqtm (erase t) (erase s) (erase A)

/-- The variables of `ρ` have the formulas of the variables of the type theory. -/
def EnvOK {X : Obj} (ρ : Env CwF.sets X) : Prop :=
  ∀ i (h : i < ρ.length), (ρ[i]'h).2.fml = Model.varF i

theorem EnvOK.ext {X : Obj} {ρ : Env CwF.sets X} (hρ : EnvOK ρ) (A : CwF.Ty X) :
    EnvOK (ρ.ext A)
  | 0, _ => rfl
  | i + 1, h =>
    have hi : i < ρ.length := by
      have h' := h
      simp only [Env.ext, List.length_cons, List.length_map] at h'
      omega
    (congrArg (fun x => x.2.fml) (Env.get_ext_succ ρ A i hi)).trans
      (congrArg (fun φ => Cat.compF φ CwF.pF) (hρ i hi))

/-- From terms and direct types to all types. -/
theorem fml_full {X : Obj} {F : TmFam CwF.sets X} {D : TyFam CwF.sets X} {φ : Fml}
    (h₁ : ∀ x, (F.tm x).fml = φ) (h₂ : ∀ x, (D.ty x).fml = φ) :
    ∀ y, ((D.sum (F.el setsUPi)).ty y).fml = φ
  | .inl y => h₂ y
  | .inr y => h₁ y.1

/-- **The formula of every interpretation of `t` in `sets` is `den (erase t)`.** -/
theorem fml_interp : ∀ (t : Raw) {X : Obj} {ρ : Env CwF.sets X}, EnvOK ρ →
    (∀ x, ((ITm setsUPi t X ρ).tm x).fml = Model.den (erase t)) ∧
    (∀ x, ((ITy setsUPi t X ρ).ty x).fml = Model.den (erase t))
  | .var i, _, _, hρ =>
    ⟨fun x => hρ i x.down.down, fml_full (fun x => hρ i x.down.down) (fun x => x.elim)⟩
  | .univ, _, _, _ => ⟨fun x => x.elim, fml_full (fun x => x.elim) (fun _ => rfl)⟩
  | .pi A B, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsUPi (.pi A B) _ _).tm x).fml = _ := fun x =>
      cong₂ CwF.piF ((fml_interp A hρ).1 x.a) ((fml_interp B (hρ.ext _)).1 x.b)
    ⟨h₁, fml_full h₁ (fun x =>
      cong₂ CwF.piF ((fml_interp A hρ).2 x.a) ((fml_interp B (hρ.ext _)).2 x.b))⟩
  | .lam A _ t, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsUPi (.lam A _ t) _ _).tm x).fml = _ := fun x =>
      cong₂ CwF.lamF ((fml_interp A hρ).2 x.a) ((fml_interp t (hρ.ext _)).1 x.t)
    ⟨h₁, fml_full h₁ (fun x => x.elim)⟩
  | .app _ _ f a, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsUPi (.app _ _ f a) _ _).tm x).fml = _ := fun x =>
      cong₂ CwF.appF ((fml_interp f hρ).1 x.f) ((fml_interp a hρ).1 x.a)
    ⟨h₁, fml_full h₁ (fun x => x.elim)⟩

/-- The formula of every interpretation of a context is `ctx` of the erased context, and its
variables have the formulas of the variables. -/
theorem ctx_fml : ∀ (Γ : List Raw) (c : (ctxI setsUPi Γ).1),
    (ob setsUPi c).fml = Model.ctx (eraseCtx Γ) ∧ EnvOK (en setsUPi c)
  | [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | A :: Γ, ⟨c, a⟩ =>
    ⟨cong₂ CwF.extF (ctx_fml Γ c).1 ((fml_interp A (ctx_fml Γ c).2).2 a),
      (ctx_fml Γ c).2.ext _⟩

/-! ## The ZFC proofs -/

section
variable {X X' t t' A A' : Fml}

def funCast {f f' : Fml} (hX : X = X') (hf : f = f') (h : Cat.Fun X f) : Cat.Fun X' f' :=
  hX ▸ hf ▸ h
def isTmCast (hX : X = X') (ht : t = t') (hA : A = A') (h : Model.IsTm X t A) :
    Model.IsTm X' t' A' :=
  hX ▸ ht ▸ hA ▸ h
def feqCast {f f' g g' : Fml} (hX : X = X') (hf : f = f') (hg : g = g') (h : FEq X f g) :
    FEq X' f' g' :=
  hX ▸ hf ▸ hg ▸ h
end

/-- The ZFC theorem of an interpretation of a judgement in `sets`, over an interpretation of the
context. -/
def thmOf {Γ : List Raw} (c : (ctxI setsUPi Γ).1) :
    (j : J) → JI setsUPi (ob setsUPi c) (en setsUPi c) j →
      Thm [] (Model.judg (eraseCtx Γ) (eraseJ j))
  | .ty A, x =>
    funCast (ctx_fml Γ c).1 ((fml_interp A (ctx_fml Γ c).2).2 x) ((ITy setsUPi A _ _).ty x).ex
  | .tm t A, ⟨x, y, e⟩ =>
    Model.tmThm (isTmCast (ctx_fml Γ c).1 ((fml_interp t (ctx_fml Γ c).2).1 x)
      ((fml_interp A (ctx_fml Γ c).2).2 y)
      ⟨((ITm setsUPi t _ _).tm x).ex, (((ITm setsUPi t _ _).tm x).conv e).mem⟩)
  | .eqty A B, ⟨x, y, e⟩ =>
    Model.eqtyThm
      (funCast (ctx_fml Γ c).1 ((fml_interp A (ctx_fml Γ c).2).2 x) ((ITy setsUPi A _ _).ty x).ex)
      (feqCast (ctx_fml Γ c).1 ((fml_interp A (ctx_fml Γ c).2).2 x)
        ((fml_interp B (ctx_fml Γ c).2).2 y) e)
  | .eqtm t s A, ⟨x, y, z, e, h⟩ =>
    Model.eqtmThm (isTmCast (ctx_fml Γ c).1 ((fml_interp t (ctx_fml Γ c).2).1 x)
      ((fml_interp A (ctx_fml Γ c).2).2 z)
      ⟨((ITm setsUPi t _ _).tm x).ex, (((ITm setsUPi t _ _).tm x).conv e).mem⟩)
      (feqCast (ctx_fml Γ c).1 ((fml_interp t (ctx_fml Γ c).2).1 x)
        ((fml_interp s (ctx_fml Γ c).2).1 y) h.2)

/-- The ZFC proof of a derivation, by soundness in `sets`. -/
def proofOf {Γ : List Raw} {j : J} (d : Der Γ j) : Thm [] (Model.judg (eraseCtx Γ) (eraseJ j)) :=
  let r := soundness setsUPi d
  thmOf r.1 j r.2

/-- **The interpretation, as a corollary of soundness.** Every derivation of this fragment gives
a ZFC proof of the erased judgement. -/
theorem interpretation {Γ : List Raw} {j : J} (d : Der Γ j) :
    Prf ZFC [] (Model.judg (eraseCtx Γ) (eraseJ j)) :=
  check_sound (decide_eq_true ((proofOf d).ok _))

/-! ## `⊢ λA:Type. λx:A. x : Π A:Type. Π x:A. A` -/

/-- The erased judgement is that of `dPolyId` in `ModelExamples.lean`. -/
example : eraseJ (.tm (.lam .univ (.pi (.var 0) (.var 1)) (.lam (.var 0) (.var 1) (.var 0)))
    (.pi .univ (.pi (.var 0) (.var 1)))) =
    .tm (.lam .univ (.lam (.var 0) (.var 0))) (.pi .univ (.pi (.var 0) (.var 1))) := rfl

/-- Whether the proof checks, its steps and its lemmas. -/
def reportOf {Γ : List Raw} {j : J} (d : Der Γ j) : Bool × Nat × Nat :=
  let t := proofOf d
  (check t.pf [] (Model.judg (eraseCtx Γ) (eraseJ j)), t.pf.steps, t.pf.lemmas)

-- Soundness applied to `dPolyId`: the ZFC proof of membership checks.
#eval reportOf dPolyId
-- The present translation, for comparison.
#eval ModelExamples.report ModelExamples.dPolyId

end TTinZFC.Coherence
