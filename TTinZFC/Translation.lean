import TTinZFC.SoundnessW
import TTinZFC.W
/-!
# The structure in `sets`, and the translation into ZFC

* `setsModel`: the category with families `sets` of `CwF.lean` has all type formers, from the
  definitions of `CwF.lean`, `Pi.lean`, `Bool.lean`, `Sig.lean`, `Id.lean`, `Prop.lean` and
  `W.lean`. In `sets` equality of types and of terms is equality of formulas, and conversion keeps
  the formula. Congruence along `extEq` is congruence on `Γ.A`, since `⟨p, q⟩ = id`. A congruence
  of a formula operation that has no lemma of its own is its reindexing along the identity. The
  equalities of types are derived from the laws of the CwF (`CwFLaws.lean`).
* `den` and `ctx`: the formulas of the annotated raw terms and contexts, which ignore the
  annotations. The formula of every interpretation of `t` in `sets` is `den t` (`fml_interp`), and
  that of every interpretation of a context `Γ` is `ctx Γ` (`ctx_fml`).
* `translate`: soundness applied to `sets`. `proof` gives a ZFC proof of the closed formula
  `judg Γ j` from a derivation, and `interpretation`, `interpretation_ctx`, `noUniverse` and
  `consistency` follow.
-/

namespace TTinZFC

open TTinZFC.Cat (Obj Hom FEq FEqC FunC)

/-! ## Formula lemmas -/

namespace Sets

/-- On `Γ.A`, a formula reindexed along `extEq e = ⟨p, q⟩` is unchanged. -/
def extEqFml {Γ : Obj} {A A' : CwF.Ty Γ} (e : CwF.sets.TyEq A A') (T : Fml) :
    FEq (CwF.ext Γ A).fml (Cat.compF T (extEq CwF.sets e).fml) T :=
  FEq.trans (Cat.comp_congrR T (CwF.EqH.pair_pq A)) (Cat.comp_id _ T)

/-- Congruence of `app`: `app_sub` at the identity. -/
def appFCongr {P f f' a a' : Fml} (hf : FEqC P f f') (ha : FEqC P a a') :
    FEqC P (CwF.appF f a) (CwF.appF f' a') :=
  FEq.trans (FEq.symm (Cat.comp_id P _))
    (FEq.symm (CwF.app_sub (Cat.id_fun P) (FEq.trans (FEq.symm hf) (FEq.symm (Cat.comp_id P _)))
      (FEq.trans (FEq.symm ha) (FEq.symm (Cat.comp_id P _)))))

/-- Congruence of `ite`: `ite_sub` at the identity. -/
def iteFCongr {P c c' t t' e e' : Fml} (hc : FEqC P c c') (ht : FEqC P t t') (he : FEqC P e e') :
    FEqC P (CwF.IteF c t e) (CwF.IteF c' t' e') :=
  FEq.trans (FEq.symm (Cat.comp_id P _))
    (FEq.symm (CwF.ite_sub (Cat.id_fun P) (FEq.trans (FEq.symm hc) (FEq.symm (Cat.comp_id P _)))
      (FEq.trans (FEq.symm ht) (FEq.symm (Cat.comp_id P _)))
      (FEq.trans (FEq.symm he) (FEq.symm (Cat.comp_id P _)))))

/-- The point `⟨γ, sup x f⟩` of the step at `⟨⟨⟨γ, a⟩, f₁⟩, r⟩` is `⟨γ, sup a f⟩`, for `f₁ = f`. -/
def supHComp {P a f f₁ r : Fml} (ha : FunC P a) (hf₁ : FunC P f₁) (hr : FunC P r)
    (ef : FEqC P f₁ f) :
    FEqC P (Cat.compF CwF.supH (CwF.pairF (CwF.pairF (CwF.pairF Cat.idF a) f₁) r))
      (CwF.pairF Cat.idF (CwF.supF a f)) :=
  let h1 := CwF.pair_fun (Cat.id_fun P) ha
  let h2 := CwF.pair_fun h1 hf₁
  let h3 := CwF.pair_fun h2 hr
  FEq.trans (CwF.pair_comp h3)
    (CwF.pair_congr (FEq.trans (CwF.peel hr) (FEq.trans (CwF.peel hf₁) (CwF.p_pair ha)))
      (FEq.trans (FEq.symm (Cat.assoc _ _ _ _))
        (Cat.comp_congrR _ (FEq.trans (CwF.pair_comp h3) (CwF.pair_congr
          (FEq.trans (CwF.peel hr) (FEq.trans (CwF.peel hf₁) (CwF.q_pair (Cat.id_fun P))))
          (FEq.trans (CwF.peel hr) (FEq.trans (CwF.q_pair h1) ef)))))))

/-! ## Equalities of types -/

/-- Congruence of `Π`, `Σ` or `W` along `extEq`. -/
def bindCongr (K : {Γ : Obj} → (A : CwF.Ty Γ) → CwF.Ty (CwF.ext Γ A) → CwF.Ty Γ)
    (Kc : {Γ : Obj} → {A A' : CwF.Ty Γ} → (eA : CwF.sets.TyEq A A') → (B : CwF.Ty (CwF.ext Γ A)) →
      (B' : CwF.Ty (CwF.ext Γ A')) → FEq (CwF.ext Γ A).fml B.fml B'.fml →
      CwF.sets.TyEq (K A B) (K A' B'))
    {Γ : Obj} {A A' : CwF.Ty Γ} {B : CwF.Ty (CwF.ext Γ A)} {B' : CwF.Ty (CwF.ext Γ A')}
    (e : CwF.sets.TyEq A A') (h : CwF.sets.TyEq B (CwF.sets.subTy B' (extEq CwF.sets e))) :
    CwF.sets.TyEq (K A B) (K A' B') :=
  Kc e B B' (FEq.trans h (extEqFml e B'.fml))

/-- `(K (El a) (El b))[σ] = K (El a[σ]) (El b[σ.El a])`, for `K` one of `Π`, `Σ` and `W`. -/
def bindSubTy (K : {Γ : Obj} → (A : CwF.Ty Γ) → CwF.Ty (CwF.ext Γ A) → CwF.Ty Γ)
    (Kc : {Γ : Obj} → {A A' : CwF.Ty Γ} → (eA : CwF.sets.TyEq A A') → (B : CwF.Ty (CwF.ext Γ A)) →
      (B' : CwF.Ty (CwF.ext Γ A')) → FEq (CwF.ext Γ A).fml B.fml B'.fml →
      CwF.sets.TyEq (K A B) (K A' B'))
    (Ks : {Γ Δ : Obj} → (A : CwF.Ty Γ) → (B : CwF.Ty (CwF.ext Γ A)) → (σ : Hom Δ Γ) →
      CwF.sets.TyEq (CwF.sets.subTy (K A B) σ)
        (K (CwF.sets.subTy A σ) (CwF.sets.subTy B (lift CwF.sets σ A))))
    {Γ Δ : Obj} (a : CwF.Tm Γ (CwF.U Γ)) (b : CwF.Tm (CwF.ext Γ (CwF.El a)) (CwF.U _))
    (σ : Hom Δ Γ) :
    let e₁ : CwF.sets.TyEq (CwF.sets.subTy (CwF.El a) σ) (CwF.El ((a.sub σ).conv (CwF.U_sub σ))) :=
      CwF.El_sub a σ
    let τ := Cat.comp (lift CwF.sets σ (CwF.El a)) (extEq CwF.sets (CwF.sets.tySymm e₁))
    CwF.sets.TyEq (CwF.sets.subTy (K (CwF.El a) (CwF.El b)) σ)
      (K (CwF.El ((a.sub σ).conv (CwF.U_sub σ))) (CwF.El ((b.sub τ).conv (CwF.U_sub τ)))) :=
  let e₁ : CwF.sets.TyEq (CwF.sets.subTy (CwF.El a) σ) (CwF.El ((a.sub σ).conv (CwF.U_sub σ))) :=
    CwF.El_sub a σ
  let H : CwF.setsCat.Eq (Cat.comp (Cat.comp (lift CwF.sets σ (CwF.El a))
      (extEq CwF.sets (CwF.sets.tySymm e₁))) (extEq CwF.sets e₁)) (lift CwF.sets σ (CwF.El a)) :=
    CwF.setsCat.trans (CwF.setsCat.symm (CwF.setsCat.assoc _ _ _))
      (CwF.setsCat.trans (CwF.setsCat.comp_congr (CwF.setsCat.refl _) (extEq_inv e₁ _))
        (CwF.setsCat.comp_id _))
  CwF.sets.tyTrans (Ks (CwF.El a) (CwF.El b) σ)
    (bindCongr K Kc e₁ (CwF.sets.tyTrans (tyHom (M := CwF.sets) (CwF.El b) (CwF.setsCat.symm H))
      (CwF.sets.tyTrans (CwF.sets.subTy_comp (CwF.El b) _ _) (tySub (M := CwF.sets) (FEq.refl _ _) _))))

end Sets

/-! ## `sets` has the type formers -/

open Sets in
/-- **`sets` has the type formers.** -/
def setsFormers : Formers CwF.sets where
  -- The universe
  U := CwF.U
  U_sub := CwF.U_sub
  El := CwF.El
  El_congr e := e
  El_sub := CwF.El_sub
  -- Π
  Pi := CwF.Pi
  Pi_congr := bindCongr CwF.Pi CwF.Pi.congr
  Pi_sub := CwF.Pi.sub
  lam := CwF.lam
  app := CwF.app
  lam_congr {_ _ _ _ _ t t'} e h :=
    ⟨bindCongr CwF.Pi CwF.Pi.congr e h.1, CwF.lam.congr e t t' (FEq.trans h.2 (extEqFml e t'.fml))⟩
  app_congr e hB hf ha := ⟨appTyCongr e hB ha, appFCongr hf.2 ha.2⟩
  lam_sub t σ := ⟨CwF.Pi.sub _ _ σ, CwF.lam.sub t σ⟩
  app_sub {_ _ _ B} f a σ := ⟨appTySub σ B a, CwF.app.sub f a σ⟩
  beta := CwF.Pi.beta
  eta {Γ A _} f _ h :=
    ⟨FEq.refl _ _, FEq.trans (CwF.lam_congr Γ.ex A.ex (FEq.refl _ _) h.2) (CwF.Pi.eta f)⟩
  pi := CwF.Pi.U
  El_pi _ _ := FEq.refl _ _
  pi_congr {_ a a' b b'} e h :=
    bindCongr CwF.Pi CwF.Pi.congr (A := CwF.El a) (A' := CwF.El a') (B := CwF.El b)
      (B' := CwF.El b') e h.2
  pi_sub a b σ := ⟨CwF.U_sub σ, bindSubTy CwF.Pi CwF.Pi.congr CwF.Pi.sub a b σ⟩
  -- 0
  Empty := CwF.Empty
  Empty_sub := CwF.Empty_sub
  abort := CwF.abort
  abort_congr eT _ := ⟨eT, FEq.refl _ _⟩
  abort_sub T t σ := ⟨FEq.refl _ _, CwF.abort_sub T t σ _⟩
  emptyU := CwF.emptyU
  El_empty _ := FEq.refl _ _
  emptyU_sub σ := ⟨CwF.U_sub σ, CwF.emptyU_sub σ⟩
  -- 1
  Unit := CwF.Unit
  Unit_sub := CwF.Unit_sub
  star := CwF.star
  unit_eta t := .delay fun _ => CwF.unit_eta t.ex t.mem
  unitU := CwF.unitU
  El_unit _ := FEq.refl _ _
  unitU_sub σ := ⟨CwF.U_sub σ, CwF.unitU_sub σ⟩
  -- 2
  Bool := CwF.BoolT
  Bool_sub σ := .delay fun _ => CwF.const_sub _ σ.ex
  tt := CwF.BoolT.tt
  ff := CwF.BoolT.ff
  tt_sub σ := ⟨.delay fun _ => CwF.const_sub _ σ.ex, .delay fun _ => CwF.const_sub _ σ.ex⟩
  ff_sub σ := ⟨.delay fun _ => CwF.const_sub _ σ.ex, .delay fun _ => CwF.const_sub _ σ.ex⟩
  ite T c t e := CwF.BoolT.ite (C := T) c t e
  ite_congr eT ec ht he :=
    ⟨CwF.sets.subTy_congr eT (secCongr (M := CwF.sets) (TmH.ofEq ec)), iteFCongr ec ht.2 he.2⟩
  ite_sub {_ _ _ _ _ _} σ {_ _ _} hc ht he :=
    ⟨CwF.sets.tySymm (secStepTy σ _ (CwF.sets.tyRefl _) hc),
      .delay fun _ => CwF.ite_sub σ.ex hc.2 ht.2 he.2⟩
  ite_tt _ t e := .delay fun _ => CwF.ite_tt t.fml e.fml
  ite_ff _ t e := .delay fun _ => CwF.ite_ff t.fml e.fml
  boolU := CwF.BoolT.U
  El_bool _ := FEq.refl _ _
  boolU_sub σ := ⟨CwF.U_sub σ, .delay fun _ => CwF.const_sub _ σ.ex⟩
  -- Σ
  Sig := CwF.Sig
  Sig_congr := bindCongr CwF.Sig CwF.Sig.congr
  Sig_sub := CwF.Sig.sub
  pair := CwF.Sig.pair
  fst := CwF.Sig.fst
  snd := CwF.Sig.snd
  pair_congr e hB ha hb :=
    ⟨bindCongr CwF.Sig CwF.Sig.congr e hB, .delay fun _ => CwF.pair_congr ha.2 hb.2⟩
  fst_congr e _ hp := ⟨e, .delay fun _ => Cat.comp_congrR CwF.pF hp.2⟩
  snd_congr e hB hp :=
    ⟨appTyCongr e hB
        (⟨e, .delay fun _ => Cat.comp_congrR CwF.pF hp.2⟩ :
          TmH CwF.sets (CwF.Sig.fst _) (CwF.Sig.fst _)),
      .delay fun _ => Cat.comp_congrR CwF.qF hp.2⟩
  pair_sub {_ _ A B _ _} σ {_ _} ha hb :=
    ⟨FEq.symm (CwF.Sig.sub A B σ), .delay fun _ => CwF.pair_sub σ.ex ha.2 hb.2⟩
  fst_sub _ _ := ⟨FEq.refl _ _, FEq.symm (Cat.assoc _ _ _ _)⟩
  snd_sub {_ _ A B} p σ :=
    ⟨secStepTy σ (CwF.sets.tyRefl _) (tyHom B (lift_liftE σ A))
        (⟨FEq.refl _ _, Cat.assoc _ _ _ _⟩ : TmH CwF.sets
          (CwF.Sig.fst (CwF.sets.conv (CwF.Sig.sub A B σ) (CwF.sets.subTm p σ)))
          (CwF.sets.subTm (CwF.Sig.fst p) σ)),
      FEq.symm (Cat.assoc _ _ _ _)⟩
  fstB := CwF.Sig.fstB
  sndB {_ _ B} a b :=
    ⟨tyHom B (secCongr (M := CwF.sets) (TmH.ofEq (CwF.Sig.fstB a b))), CwF.Sig.sndB a b⟩
  sig_eta := CwF.Sig.eta
  sig := CwF.Sig.U
  El_sig _ _ := FEq.refl _ _
  sig_congr {_ a a' b b'} e h :=
    bindCongr CwF.Sig CwF.Sig.congr (A := CwF.El a) (A' := CwF.El a') (B := CwF.El b)
      (B' := CwF.El b') e h.2
  sig_sub a b σ := ⟨CwF.U_sub σ, bindSubTy CwF.Sig CwF.Sig.congr CwF.Sig.sub a b σ⟩
  -- Id
  Id := CwF.Id
  Id_congr _ ha hb := .delay fun _ => Cat.comp_congrR CwF.IdOp (CwF.pair_congr ha.2 hb.2)
  Id_sub := CwF.Id.sub
  refl := CwF.Id.refl
  reflect := CwF.Id.reflect
  uip p := ⟨.delay fun _ => Cat.comp_congrR CwF.IdOp
      (CwF.pair_congr (FEq.refl _ _) (FEq.symm (CwF.Id.reflect p))),
    CwF.Id.uip p⟩
  idU _ x y := ⟨_, (CwF.Id x y).ex, .delay fun _ => CwF.id_intoU _⟩
  El_id _ _ _ := FEq.refl _ _
  idU_congr _ hx hy := .delay fun _ => Cat.comp_congrR CwF.IdOp (CwF.pair_congr hx.2 hy.2)
  idU_sub _ x y σ := ⟨CwF.U_sub σ, CwF.Id.sub x y σ⟩
  -- Prop
  PropT := CwF.PropT
  PropT_sub σ := .delay fun _ => CwF.const_sub _ σ.ex
  propU := CwF.PropT.U
  El_prop _ := FEq.refl _ _
  propU_sub σ := ⟨CwF.U_sub σ, .delay fun _ => CwF.const_sub _ σ.ex⟩
  PLift := CwF.PLift
  plift_congr e := e
  plift_sub _ σ := ⟨CwF.U_sub σ, FEq.refl _ _⟩
  all := CwF.All
  all_congr {Γ A _ _ P'} e h :=
    .delay fun _ =>
      Cat.comp_congrR CwF.AllOp (CwF.lam_congr Γ.ex A.ex e (FEq.trans h.2 (extEqFml e P'.fml)))
  all_sub _ _ σ := ⟨.delay fun _ => CwF.const_sub _ σ.ex,
    FEq.symm (CwF.op_sub CwF.AllOp (CwF.lam_sub σ.ex (FEq.refl _ _) (FEq.refl _ _)))⟩
  allI := CwF.All.intro
  allE := CwF.All.elim
  irr := CwF.PLift.irr
  exf h := CwF.abort (CwF.Empty _) ⟨_, h.ex, .delay fun _ => CwF.bot_empty h.mem⟩
  exf_congr _ := FEq.refl _ _
  exf_sub {_ _ _} σ {_} _ := ⟨FEq.symm (CwF.Empty_sub σ), FEq.symm (CwF.const_sub _ σ.ex)⟩
  -- W
  W := CwF.WT
  W_congr := bindCongr CwF.WT CwF.WT.congr
  W_sub := CwF.WT.sub
  sup := CwF.WT.sup
  sup_congr e hB ha hf :=
    ⟨bindCongr CwF.WT CwF.WT.congr e hB,
      .delay fun _ => Cat.comp_congrR CwF.SupOp (CwF.pair_congr ha.2 hf.2)⟩
  sup_sub {_ _ A B a f} σ {_ _} ha hf := ⟨FEq.symm (CwF.WT.sub A B σ),
    FEq.trans (Cat.comp_congrR CwF.SupOp (CwF.pair_congr ha.2 hf.2))
      (FEq.symm (CwF.WT.sup_sub a f σ))⟩
  wU := CwF.WT.U
  El_W _ _ := FEq.refl _ _
  wU_congr {_ a a' b b'} e h :=
    bindCongr CwF.WT CwF.WT.congr (A := CwF.El a) (A' := CwF.El a') (B := CwF.El b)
      (B' := CwF.El b') e h.2
  wU_sub a b σ := ⟨CwF.U_sub σ, bindSubTy CwF.WT CwF.WT.congr CwF.WT.sub a b σ⟩

namespace Sets

/-- The hypotheses of `W.lean` on the context of the step, `Γ, x : A, f : B → W A B,
h : Π b : B. T(f b)`: its types are those of `setsFormers`. -/
def whOf {Γ : Obj} (A : CwF.Ty Γ) (B : CwF.Ty (CwF.ext Γ A))
    (T : CwF.Ty (CwF.ext Γ (CwF.WT A B))) :
    CwF.WH Γ.fml A.fml B.fml T.fml (setsFormers.stepF A B).fml (setsFormers.stepH A B T).fml :=
  { hX := Γ.ex, hA := A.ex, hB := B.ex, eFW := FEq.refl _ _, hC := T.ex, eFH := FEq.refl _ _ }

end Sets

open Sets in
/-- **`sets` has the structure**: the type formers, and the recursion on `W` (`recF`). Its
reindexing is `rec_sub` after `rec_eq`, which replaces the annotations by the reindexed ones, and
its β rule is `rec_betaR`. -/
def setsModel : TTModel CwF.sets where
  toFormers := setsFormers
  wrec {_ A B} T d w := ⟨CwF.recF A.fml B.fml d.fml w.fml,
    .delay fun _ => (whOf A B T).rec_fun d.ex d.mem w.ex w.mem,
    .delay fun _ => (whOf A B T).rec_into d.ex d.mem w.mem⟩
  wrec_sub {_ _} σ {_ _ A' B'} eA eB eW {_ T'} eT _ _ {_ d' _ w'} hd hw :=
    ⟨CwF.sets.tySymm (secStepTy σ eW eT hw),
      FEq.trans ((whOf A' B' T').rec_eq d'.ex d'.mem hd.2 eA eB w'.mem)
        (CwF.rec_sub σ.ex (FEq.refl _ _) (FEq.refl _ _) (FEq.refl _ _) hw.2)⟩
  wrec_beta {Γ A B T d a f A₁ B₁} eA eB _ {T₁} _ _ _ {d₁ w₁ f₁ r} hd hw hf hr :=
    let hBa := (CwF.sets.subTy B (sec CwF.sets a)).ex
    ⟨FEq.trans (Cat.comp_congrR T.fml (FEq.symm (supHComp a.ex f₁.ex r.ex hf.2)))
        (Cat.assoc _ _ _ _),
      FEq.trans ((whOf A B T).rec_betaR d.ex d.mem a.ex a.mem f.ex f.mem hBa (FEq.refl _ _)
          (FEq.refl _ _) (FEq.refl _ _) (FEq.refl _ _) (FEq.refl _ _))
        (Cat.comp_congrR d.fml (CwF.pair_congr (CwF.pair_congr (FEq.refl _ _) (FEq.symm hf.2))
          (FEq.symm (FEq.trans hr.2 (CwF.lam_congr Γ.ex hBa (FEq.refl _ _)
            (FEq.trans ((whOf A₁ B₁ T₁).rec_eq d₁.ex d₁.mem hd.2 eA eB w₁.mem)
              (CwF.rec_congrW hw.2)))))))⟩

/-! ## The formulas of terms and contexts -/

/-- Variable `i`: `q[p]…[p]`. -/
def varF : Nat → Fml
  | 0 => CwF.qF
  | i + 1 => Cat.compF (varF i) CwF.pF

/-- The formula `⟦t⟧⟨γ, y, u⟩` of an annotated raw term. The annotations are ignored. -/
def den : Raw → Fml
  | .var i => varF i
  | .univ => CwF.UF
  | .prop => CwF.BoolF
  | .empty => CwF.EmpF
  | .unit => CwF.OneF
  | .bool => CwF.BoolF
  | .pi A B => CwF.piF (den A) (den B)
  | .sig A B => CwF.sigF (den A) (den B)
  | .id _ a b => Cat.compF CwF.IdOp (CwF.pairF (den a) (den b))
  | .lam A _ t => CwF.lamF (den A) (den t)
  | .app _ _ f a => CwF.appF (den f) (den a)
  | .pair _ _ a b => CwF.pairF (den a) (den b)
  | .fst _ _ p => Cat.compF CwF.pF (den p)
  | .snd _ _ p => Cat.compF CwF.qF (den p)
  | .star => CwF.EmpF
  | .refl _ _ => CwF.EmpF
  | .abort _ _ => CwF.BotF
  | .tt => CwF.OneF
  | .ff => CwF.EmpF
  | .ite _ c t e => CwF.IteF (den c) (den t) (den e)
  | .plift p => den p
  | .all A P => CwF.allF (den A) (den P)
  | .allI _ _ _ => CwF.EmpF
  | .allE _ _ _ _ => CwF.EmpF
  | .exf _ => CwF.BotF
  | .W A B => CwF.wF (den A) (den B)
  | .sup _ _ a f => CwF.supF (den a) (den f)
  | .wrec A B _ d w => CwF.recF (den A) (den B) (den d) (den w)

/-- The formula `⟦Γ⟧⟨γ, u⟩` of a raw context: iterated extension of `{∅}`. -/
def ctx : List Raw → Fml
  | [] => Cat.unit.fml
  | A :: Γ => CwF.extF (ctx Γ) (den A)

/-! ## The formulas of interpretations -/

/-- Equal arguments. -/
theorem cong₂ {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β} (h₁ : a = a') (h₂ : b = b') :
    f a b = f a' b' := by rw [h₁, h₂]

/-- Equal arguments. -/
theorem cong₃ {α β γ δ : Type} (f : α → β → γ → δ) {a a' : α} {b b' : β} {c c' : γ} (h₁ : a = a')
    (h₂ : b = b') (h₃ : c = c') : f a b c = f a' b' c' := by rw [h₁, h₂, h₃]

/-- Equal arguments. -/
theorem cong₄ {α β γ δ ε : Type} (f : α → β → γ → δ → ε) {a a' : α} {b b' : β} {c c' : γ}
    {d d' : δ} (h₁ : a = a') (h₂ : b = b') (h₃ : c = c') (h₄ : d = d') :
    f a b c d = f a' b' c' d' := by rw [h₁, h₂, h₃, h₄]

/-- The variables of `ρ` have the formulas of the variables of the type theory. -/
def EnvOK {X : Obj} (ρ : Env CwF.sets X) : Prop :=
  ∀ i (h : i < ρ.length), (ρ[i]'h).2.fml = varF i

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
    ∀ y, ((D.sum (F.el setsModel)).ty y).fml = φ
  | .inl y => h₂ y
  | .inr y => h₁ y.1

/-- From terms to all types, for a term with no direct interpretation as a type. -/
theorem fml_tm {X : Obj} {F : TmFam CwF.sets X} {φ : Fml} (h₁ : ∀ x, (F.tm x).fml = φ) :
    ∀ y, (((emptyTy (M := CwF.sets) X).sum (F.el setsModel)).ty y).fml = φ :=
  fml_full h₁ (fun x => x.elim)

/-- **The formula of every interpretation of `t` in `sets` is `den t`**, as a term and as a type,
over an environment whose variables have the formulas of the variables. -/
theorem fml_interp : ∀ (t : Raw) {X : Obj} {ρ : Env CwF.sets X}, EnvOK ρ →
    (∀ x, ((ITm setsModel t X ρ).tm x).fml = den t) ∧
    (∀ x, ((ITy setsModel t X ρ).ty x).fml = den t)
  | .var i, _, _, hρ =>
    ⟨fun x => hρ i x.down.down, fml_full (fun x => hρ i x.down.down) (fun x => x.elim)⟩
  | .univ, _, _, _ => ⟨fun x => x.elim, fml_full (fun x => x.elim) (fun _ => rfl)⟩
  | .prop, _, _, _ => ⟨fun _ => rfl, fml_full (fun _ => rfl) (fun _ => rfl)⟩
  | .empty, _, _, _ => ⟨fun _ => rfl, fml_full (fun _ => rfl) (fun _ => rfl)⟩
  | .unit, _, _, _ => ⟨fun _ => rfl, fml_full (fun _ => rfl) (fun _ => rfl)⟩
  | .bool, _, _, _ => ⟨fun _ => rfl, fml_full (fun _ => rfl) (fun _ => rfl)⟩
  | .pi A B, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.pi A B) _ _).tm x).fml = _ := fun x =>
      cong₂ CwF.piF ((fml_interp A hρ).1 x.a) ((fml_interp B (hρ.ext _)).1 x.b)
    ⟨h₁, fml_full h₁ (fun x =>
      cong₂ CwF.piF ((fml_interp A hρ).2 x.a) ((fml_interp B (hρ.ext _)).2 x.b))⟩
  | .sig A B, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.sig A B) _ _).tm x).fml = _ := fun x =>
      cong₂ CwF.sigF ((fml_interp A hρ).1 x.a) ((fml_interp B (hρ.ext _)).1 x.b)
    ⟨h₁, fml_full h₁ (fun x =>
      cong₂ CwF.sigF ((fml_interp A hρ).2 x.a) ((fml_interp B (hρ.ext _)).2 x.b))⟩
  | .W A B, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.W A B) _ _).tm x).fml = _ := fun x =>
      cong₂ CwF.wF ((fml_interp A hρ).1 x.a) ((fml_interp B (hρ.ext _)).1 x.b)
    ⟨h₁, fml_full h₁ (fun x =>
      cong₂ CwF.wF ((fml_interp A hρ).2 x.a) ((fml_interp B (hρ.ext _)).2 x.b))⟩
  | .id _ a b, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.id _ a b) _ _).tm x).fml = _ := fun x =>
      congrArg (Cat.compF CwF.IdOp)
        (cong₂ CwF.pairF ((fml_interp a hρ).1 x.a) ((fml_interp b hρ).1 x.b))
    ⟨h₁, fml_full h₁ (fun x => congrArg (Cat.compF CwF.IdOp)
        (cong₂ CwF.pairF ((fml_interp a hρ).1 x.a) ((fml_interp b hρ).1 x.b)))⟩
  | .lam A _ t, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.lam A _ t) _ _).tm x).fml = _ := fun x =>
      cong₂ CwF.lamF ((fml_interp A hρ).2 x.a) ((fml_interp t (hρ.ext _)).1 x.t)
    ⟨h₁, fml_tm h₁⟩
  | .app _ _ f a, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.app _ _ f a) _ _).tm x).fml = _ := fun x =>
      cong₂ CwF.appF ((fml_interp f hρ).1 x.f) ((fml_interp a hρ).1 x.a)
    ⟨h₁, fml_tm h₁⟩
  | .pair _ _ a b, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.pair _ _ a b) _ _).tm x).fml = _ := fun x =>
      cong₂ CwF.pairF ((fml_interp a hρ).1 x.a) ((fml_interp b hρ).1 x.b)
    ⟨h₁, fml_tm h₁⟩
  | .fst _ _ p, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.fst _ _ p) _ _).tm x).fml = _ := fun x =>
      congrArg (Cat.compF CwF.pF) ((fml_interp p hρ).1 x.p)
    ⟨h₁, fml_tm h₁⟩
  | .snd _ _ p, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.snd _ _ p) _ _).tm x).fml = _ := fun x =>
      congrArg (Cat.compF CwF.qF) ((fml_interp p hρ).1 x.p)
    ⟨h₁, fml_tm h₁⟩
  | .star, _, _, _ => ⟨fun _ => rfl, fml_tm (fun _ => rfl)⟩
  | .refl _ _, _, _, _ => ⟨fun _ => rfl, fml_tm (fun _ => rfl)⟩
  | .abort _ _, _, _, _ => ⟨fun _ => rfl, fml_tm (fun _ => rfl)⟩
  | .tt, _, _, _ => ⟨fun _ => rfl, fml_tm (fun _ => rfl)⟩
  | .ff, _, _, _ => ⟨fun _ => rfl, fml_tm (fun _ => rfl)⟩
  | .ite _ c t e, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.ite _ c t e) _ _).tm x).fml = _ := fun x =>
      cong₃ CwF.IteF ((fml_interp c hρ).1 x.c) ((fml_interp t hρ).1 x.t) ((fml_interp e hρ).1 x.e)
    ⟨h₁, fml_tm h₁⟩
  | .plift p, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.plift p) _ _).tm x).fml = _ := fun x => (fml_interp p hρ).1 x.p
    ⟨h₁, fml_tm h₁⟩
  | .all A P, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.all A P) _ _).tm x).fml = _ := fun x =>
      cong₂ CwF.allF ((fml_interp A hρ).2 x.A) ((fml_interp P (hρ.ext _)).1 x.P)
    ⟨h₁, fml_tm h₁⟩
  | .allI _ _ _, _, _, _ => ⟨fun _ => rfl, fml_tm (fun _ => rfl)⟩
  | .allE _ _ _ _, _, _, _ => ⟨fun _ => rfl, fml_tm (fun _ => rfl)⟩
  | .exf _, _, _, _ => ⟨fun _ => rfl, fml_tm (fun _ => rfl)⟩
  | .sup _ _ a f, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.sup _ _ a f) _ _).tm x).fml = _ := fun x =>
      cong₂ CwF.supF ((fml_interp a hρ).1 x.a) ((fml_interp f hρ).1 x.f)
    ⟨h₁, fml_tm h₁⟩
  | .wrec A B _ d w, _, _, hρ =>
    let h₁ : ∀ x, ((ITm setsModel (.wrec A B _ d w) _ _).tm x).fml = _ := fun x =>
      cong₄ CwF.recF ((fml_interp A hρ).2 x.A) ((fml_interp B (hρ.ext _)).2 x.B)
        ((fml_interp d (((hρ.ext _).ext _).ext _)).1 x.d) ((fml_interp w hρ).1 x.w)
    ⟨h₁, fml_tm h₁⟩

/-- The formula of every interpretation of a context `Γ` is `ctx Γ`, and its variables have the
formulas of the variables. -/
theorem ctx_fml : ∀ (Γ : List Raw) (c : (ctxI setsModel Γ).1),
    (ob setsModel c).fml = ctx Γ ∧ EnvOK (en setsModel c)
  | [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | A :: Γ, ⟨c, a⟩ =>
    ⟨cong₂ CwF.extF (ctx_fml Γ c).1 ((fml_interp A (ctx_fml Γ c).2).2 a), (ctx_fml Γ c).2.ext _⟩

/-! ## The translation into ZFC -/

/-- `t` is a term of `A` over `X`. -/
structure IsTm (X t A : Fml) where
  ex : Cat.Fun X t
  mem : CwF.IntoT X t A

/-! The ZFC theorems of the judgements `t : A`, `A ≡ B` and `t ≡ s : A` over a context `X`. -/

section
open Fml Tac Lib Cat CwF
variable {X t s A B : Fml}

def tmThm (ht : IsTm X t A) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In X}⟨γ, u⟩ →
    ∃ y, ({t}⟨γ, y, u⟩ ∧ ∀ y', {t}⟨γ, y', u⟩ → y' = y) ∧ {InT A}⟨γ, y, u⟩) :=
  .lem "judg.tm" (by
  zintro u hu γ hγ
  zobtain ⟨y, hy, hyu⟩ := ht.ex u hu γ hγ
  zexists y; zsplit
  · zsplit
    · zexact hy
    · zexact hyu
  · zexact ht.mem u hu γ hγ y hy)

def eqtyThm (hA : Fun X A) (e : FEq X A B) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In X}⟨γ, u⟩ →
    ∃ y, ({A}⟨γ, y, u⟩ ∧ ∀ y', {A}⟨γ, y', u⟩ → y' = y) ∧
      ({B}⟨γ, y, u⟩ ∧ ∀ y', {B}⟨γ, y', u⟩ → y' = y)) := .lem "judg.eqty" (by
  zhave he := e
  zintro u hu γ hγ
  zobtain ⟨y, hy, hyu⟩ := hA u hu γ hγ
  zexists y; zsplit
  · zsplit
    · zexact hy
    · zexact hyu
  · zsplit
    · zapply he u hu γ hγ y; zexact hy
    · zintro y' k; zapply hyu y'; zapply he u hu γ hγ y'; zexact k)

def eqtmThm (ht : IsTm X t A) (e : FEq X t s) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In X}⟨γ, u⟩ →
    ∃ y, ({t}⟨γ, y, u⟩ ∧ ∀ y', {t}⟨γ, y', u⟩ → y' = y) ∧
      ({s}⟨γ, y, u⟩ ∧ ∀ y', {s}⟨γ, y', u⟩ → y' = y) ∧ {InT A}⟨γ, y, u⟩) := .lem "judg.eqtm" (by
  zhave he := e
  zintro u hu γ hγ
  zobtain ⟨y, hy, hyu⟩ := ht.ex u hu γ hγ
  zexists y; zsplit
  · zsplit
    · zexact hy
    · zexact hyu
  · zsplit
    · zsplit
      · zapply he u hu γ hγ y; zexact hy
      · zintro y' k; zapply hyu y'; zapply he u hu γ hγ y'; zexact k
    · zexact ht.mem u hu γ hγ y hy)
end

section
open Fml

/-- The closed formula that a judgement means. For `Γ ⊢ t : A`: `∀u. GU(u) → ∀γ ∈ ⟦Γ⟧.` there is
exactly one `y` with `⟦t⟧(γ, y)`, and it is in `⟦A⟧(γ)`. For `A ≡ B` and `t ≡ s : A`: both sides have
exactly one value, and it is the same. -/
def judg (Γ : List Raw) : J → Fml
  | .ty A => fml% ∀ u, GUf⟨u⟩ → ∀ γ, {Cat.In (ctx Γ)}⟨γ, u⟩ → ∃! y, {den A}⟨γ, y, u⟩
  | .tm t A => fml% ∀ u, GUf⟨u⟩ → ∀ γ, {Cat.In (ctx Γ)}⟨γ, u⟩ →
      ∃ y, ({den t}⟨γ, y, u⟩ ∧ ∀ y', {den t}⟨γ, y', u⟩ → y' = y) ∧ {CwF.InT (den A)}⟨γ, y, u⟩
  | .eqty A B => fml% ∀ u, GUf⟨u⟩ → ∀ γ, {Cat.In (ctx Γ)}⟨γ, u⟩ →
      ∃ y, ({den A}⟨γ, y, u⟩ ∧ ∀ y', {den A}⟨γ, y', u⟩ → y' = y) ∧
        ({den B}⟨γ, y, u⟩ ∧ ∀ y', {den B}⟨γ, y', u⟩ → y' = y)
  | .eqtm t s A => fml% ∀ u, GUf⟨u⟩ → ∀ γ, {Cat.In (ctx Γ)}⟨γ, u⟩ →
      ∃ y, ({den t}⟨γ, y, u⟩ ∧ ∀ y', {den t}⟨γ, y', u⟩ → y' = y) ∧
        ({den s}⟨γ, y, u⟩ ∧ ∀ y', {den s}⟨γ, y', u⟩ → y' = y) ∧ {CwF.InT (den A)}⟨γ, y, u⟩

variable {X X' t t' A A' : Fml}

def funCast {f f' : Fml} (hX : X = X') (hf : f = f') (h : Cat.Fun X f) : Cat.Fun X' f' :=
  hX ▸ hf ▸ h
def isTmCast (hX : X = X') (ht : t = t') (hA : A = A') (h : IsTm X t A) :
    IsTm X' t' A' :=
  hX ▸ ht ▸ hA ▸ h
def feqCast {f f' g g' : Fml} (hX : X = X') (hf : f = f') (hg : g = g') (h : FEq X f g) :
    FEq X' f' g' :=
  hX ▸ hf ▸ hg ▸ h
def defCast (hX : X = X') (h : Cat.Def X) : Cat.Def X' := hX ▸ h

/-- The ZFC theorem of an interpretation of a judgement in `sets`, over an interpretation of the
context. -/
def thmOf {Γ : List Raw} (c : (ctxI setsModel Γ).1) :
    (j : J) → JI setsModel (ob setsModel c) (en setsModel c) j → Thm [] (judg Γ j)
  | .ty A, x =>
    funCast (ctx_fml Γ c).1 ((fml_interp A (ctx_fml Γ c).2).2 x) ((ITy setsModel A _ _).ty x).ex
  | .tm t A, ⟨x, y, e⟩ =>
    tmThm (isTmCast (ctx_fml Γ c).1 ((fml_interp t (ctx_fml Γ c).2).1 x)
      ((fml_interp A (ctx_fml Γ c).2).2 y)
      ⟨((ITm setsModel t _ _).tm x).ex, (((ITm setsModel t _ _).tm x).conv e).mem⟩)
  | .eqty A B, ⟨x, y, e⟩ =>
    eqtyThm
      (funCast (ctx_fml Γ c).1 ((fml_interp A (ctx_fml Γ c).2).2 x) ((ITy setsModel A _ _).ty x).ex)
      (feqCast (ctx_fml Γ c).1 ((fml_interp A (ctx_fml Γ c).2).2 x)
        ((fml_interp B (ctx_fml Γ c).2).2 y) e)
  | .eqtm t s A, ⟨x, y, z, e, h⟩ =>
    eqtmThm (isTmCast (ctx_fml Γ c).1 ((fml_interp t (ctx_fml Γ c).2).1 x)
      ((fml_interp A (ctx_fml Γ c).2).2 z)
      ⟨((ITm setsModel t _ _).tm x).ex, (((ITm setsModel t _ _).tm x).conv e).mem⟩)
      (feqCast (ctx_fml Γ c).1 ((fml_interp t (ctx_fml Γ c).2).1 x)
        ((fml_interp s (ctx_fml Γ c).2).1 y) h.2)

/-- **The translation: soundness applied to `sets`.** A derivation of `Γ ⊢ j` gives an
interpretation of `Γ` and of `j` in `sets`. -/
def translate : SoundnessStatement setsModel := soundness setsModel

/-- **A derivation, translated into a ZFC proof** of the closed formula `judg Γ j`. -/
def proof {Γ : List Raw} {j : J} (d : Der Γ j) : Thm [] (judg Γ j) :=
  let r := translate d
  thmOf r.1 j r.2

/-- The proof of a derivation checks. -/
theorem proof_check {Γ : List Raw} {j : J} (d : Der Γ j) : check (proof d).pf [] (judg Γ j) = true :=
  decide_eq_true ((proof d).ok _)

/-- **The interpretation.** A derivation gives a ZFC proof of the closed formula `judg Γ j`: the
proof `proof d`, computed from `d`, checks. -/
theorem interpretation {Γ : List Raw} {j : J} (d : Der Γ j) : Prf ZFC [] (judg Γ j) :=
  check_sound (proof_check d)

/-- ZFC proves that `⟦Γ⟧` defines exactly one set: the object of the interpretation of `Γ` given
by `translate d`. -/
theorem interpretation_ctx {Γ : List Raw} {j : J} (d : Der Γ j) :
    Prf ZFC [] (fml% ∀ u, GUf⟨u⟩ → ∃! x, {ctx Γ}⟨x, u⟩) :=
  check_sound (decide_eq_true ((defCast (ctx_fml Γ (translate d).1).1
    (ob setsModel (translate d).1).ex).ok _))

/-! ### Consistency

The type `0` is interpreted by `∅`. A closed term of `0` therefore gives a ZFC proof that there is
no universe. -/

open Tac Lib in
/-- **A closed term of `0` refutes the universe.** From `⊢ t : 0`, a ZFC proof of `¬∃U. GU(U)`: at
`γ = ∅ ∈ {∅} = ⟦[]⟧`, the value of `⟦t⟧(γ)` would be an element of `∅`. -/
def noUniverse {t : Raw} (d : Der [] (.tm t .empty)) : Thm [] (fml% ¬ ∃ u, GUf⟨u⟩) :=
  have p : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {Cat.In Cat.unit.fml}⟨γ, u⟩ →
      ∃ y, ({den t}⟨γ, y, u⟩ ∧ ∀ y', {den t}⟨γ, y', u⟩ → y' = y) ∧
        {CwF.InT CwF.EmpF}⟨γ, y, u⟩) := proof d
  .lem "noUniverse" (by
  zintro h
  zobtain ⟨u, hu⟩ := h
  zobtain ⟨e, he⟩ := empEx
  zobtain ⟨o, ho⟩ := oneEx
  zhave hγ : fml% {Cat.In Cat.unit.fml}⟨e, u⟩
  · zunfold Cat.In
    zexists o; zsplit
    · zexact ho
    · zunfold One_def at ho
      zapply ho e; zexact he
  zobtain ⟨y, _, m⟩ := p u hu e hγ
  zunfold CwF.InT CwF.EmpF at m
  zobtain ⟨s, hs, hys⟩ := m
  zunfold Emp_def at hs
  zexact hs y hys)

/-- ZFC with the axiom `∃U. GU(U)`: there is a Grothendieck universe with an infinite element. -/
def ZFCU (φ : Fml) : Prop := ZFC φ ∨ φ = fml% ∃ u, GUf⟨u⟩

/-- **Consistency.** If ZFC with a universe is consistent, then `0` has no closed term. -/
theorem consistency : ¬ Prf ZFCU [] .bot → ¬ ∃ t, Nonempty (Der [] (.tm t .empty)) := by
  rintro hc ⟨t, ⟨d⟩⟩
  have hn : Prf ZFCU [] (fml% ¬ ∃ u, GUf⟨u⟩) :=
    Prf.mono (fun _ h => Or.inl h) (check_sound (decide_eq_true ((noUniverse d).ok _)))
  have hu : Prf ZFCU [] (fml% ∃ u, GUf⟨u⟩) := by
    have := Prf.ax (T := ZFCU) (Γ := []) id (Or.inr rfl)
    simpa [Fml.ren_id] using this
  exact hc (.impE hn hu)

end

end TTinZFC
