import Coherence.Interp
/-!
# (c) Reindexing

If `σ : Y → X` interprets a substitution `s` from `ρ` to `ρ'` (`Interprets`), then every
interpretation of a raw term `t` over `X` and `ρ` gives one of `t[s]` over `Y` and `ρ'`, equal to
the reindexed one along `σ`.

The proof is one recursion on `t`, `reindexK`, for a *kit*: a relation between `σ`, `s`, `ρ` and
`ρ'` that gives the interpretations of the variables and that is preserved under a binder. Under
a binder, `σ` becomes `liftE σ E : Y.A' → X.A`. For a kit of renamings (`renKit`) this is
`Renames.up`. For the kit of substitutions (`subKit`) it needs the weakening of the
interpretations of `s i`, which is reindexing for the renaming `succ` (`Interprets.up`).

The cases of the formers are lemmas about the CwF (`piCodeStep`, `piTyStep`, `lamStep`,
`appStep`): they are also used for coherence.
-/

namespace TTinZFC.Coherence

universe u v w u' v' w'

variable {C : ECat.{u, v, w}} {M : ECwF.{u, v, w, u', v', w'} C}

/-! ## Renaming as substitution -/

theorem Raw.ups_var (r : Nat → Nat) :
    Raw.ups (fun i => Raw.var (r i)) = fun i => Raw.var (Raw.upR r i) := by
  funext i; cases i <;> rfl

theorem Raw.ren_eq_sub (t : Raw) : ∀ r : Nat → Nat, t.ren r = t.sub (fun i => .var (r i)) := by
  induction t <;> intro r <;> simp only [Raw.ren, Raw.sub, Raw.ups_var, *]

theorem Raw.ups_of_var {s : Nat → Raw} {r : Nat → Nat} (hs : ∀ i, s i = .var (r i)) :
    ∀ i, Raw.ups s i = .var (Raw.upR r i)
  | 0 => rfl
  | i + 1 => by show (s i).wk = _; rw [hs i]; rfl

/-! ## Laws of the CwF for the formers -/

section
variable {X Y : C.Obj}

/-- `liftE σ E = liftE σ E' ∘ extEq e`. -/
def liftE_extEq (σ : C.Hom Y X) {A : M.Ty X} {A' A'' : M.Ty Y} (E : M.TyEq A' (M.subTy A σ))
    (E' : M.TyEq A'' (M.subTy A σ)) (e : M.TyEq A' A'') :
    C.Eq (liftE σ E) (C.comp (liftE σ E') (extEq M e)) :=
  homExt
    (C.trans (liftE_p σ E) (C.symm (C.trans (pComp (liftE_p σ E') _)
      (C.trans (C.symm (C.assoc _ _ _)) (C.comp_congr (C.refl σ) (extEq_p e))))))
    (TmH.trans (liftE_q σ E) (TmH.symm (TmH.trans (qComp (liftE_q σ E') _) (extEq_q e))))

/-- `liftE σ E = (lift σ A ∘ extEq e₁) ∘ extEq e₂`. -/
def liftE_lift2 (σ : C.Hom Y X) {A : M.Ty X} {A' A'' : M.Ty Y} (E : M.TyEq A' (M.subTy A σ))
    (e₁ : M.TyEq A'' (M.subTy A σ)) (e₂ : M.TyEq A' A'') :
    C.Eq (liftE σ E) (C.comp (C.comp (lift M σ A) (extEq M e₁)) (extEq M e₂)) :=
  C.trans (liftE_extEq σ E e₁ e₂) (C.comp_congr (liftE_lift σ e₁) (C.refl _))

/-- `A = A[τ]` along `τ ∘ p` and `p ∘ liftE σ E`: the step of an old variable under a binder. -/
def liftE_old (σ : C.Hom Y X) {A : M.Ty X} {A' : M.Ty Y} (E : M.TyEq A' (M.subTy A σ))
    {T : M.Ty X} (t : M.Tm X T) :
    TmH M (M.subTm (M.subTm t σ) (M.p A')) (M.subTm (M.subTm t (M.p A)) (liftE σ E)) :=
  TmH.trans (TmH.symm (TmH.subComp _ σ (M.p A')))
    (TmH.trans (TmH.subHom _ (C.symm (liftE_p σ E))) (TmH.subComp _ (M.p A) (liftE σ E)))

/-- Converted terms, along `σ`. -/
def TmH.convSub {σ : C.Hom Y X} {A B : M.Ty X} {A' B' : M.Ty Y} (e' : M.TyEq A' B')
    (e : M.TyEq A B) {y : M.Tm Y A'} {x : M.Tm X A} (h : TmH M y (M.subTm x σ)) :
    TmH M (M.conv e' y) (M.subTm (M.conv e x) σ) :=
  TmH.convL e' (TmH.trans h (TmH.sub (TmH.symm (TmH.conv e x)) σ))

/-- The codomain of a Π, along `σ`, as the congruences of Π need it. -/
def codStep (σ : C.Hom Y X) {A : M.Ty X} {B : M.Ty (M.ext X A)} {A' : M.Ty Y}
    {B' : M.Ty (M.ext Y A')} (eA : M.TyEq A' (M.subTy A σ))
    (eB : M.TyEq B' (M.subTy B (liftE σ eA))) :
    M.TyEq B' (M.subTy (M.subTy B (lift M σ A)) (extEq M eA)) :=
  M.tyTrans eB (M.tyTrans (tyHom B (liftE_lift σ eA)) (M.subTy_comp B _ _))

variable (S : UPi M)

/-- Π along `σ`. -/
def piTyStep (σ : C.Hom Y X) {A : M.Ty X} {B : M.Ty (M.ext X A)} {A' : M.Ty Y}
    {B' : M.Ty (M.ext Y A')} (eA : M.TyEq A' (M.subTy A σ))
    (eB : M.TyEq B' (M.subTy B (liftE σ eA))) :
    M.TyEq (S.Pi A' B') (M.subTy (S.Pi A B) σ) :=
  M.tyTrans (S.Pi_congr eA (codStep σ eA eB)) (M.tySymm (S.Pi_sub A B σ))

/-- λ along `σ`. -/
def lamStep (σ : C.Hom Y X) {A : M.Ty X} {B : M.Ty (M.ext X A)} {A' : M.Ty Y}
    {B' : M.Ty (M.ext Y A')} (eA : M.TyEq A' (M.subTy A σ)) {t : M.Tm (M.ext X A) B}
    {t' : M.Tm (M.ext Y A') B'} (ht : TmH M t' (M.subTm t (liftE σ eA))) :
    TmH M (S.lam t') (M.subTm (S.lam t) σ) :=
  TmH.trans
    (S.lam_congr eA (TmH.trans ht (TmH.trans (TmH.subHom t (liftE_lift σ eA)) (TmH.subComp t _ _))))
    (TmH.symm (S.lam_sub t σ))

/-- Application along `σ`. -/
def appStep (σ : C.Hom Y X) {A : M.Ty X} {B : M.Ty (M.ext X A)} {A' : M.Ty Y}
    {B' : M.Ty (M.ext Y A')} (eA : M.TyEq A' (M.subTy A σ))
    (eB : M.TyEq B' (M.subTy B (liftE σ eA))) {f : M.Tm X (S.Pi A B)} {a : M.Tm X A}
    {f' : M.Tm Y (S.Pi A' B')} {a' : M.Tm Y A'} (hf : TmH M f' (M.subTm f σ))
    (ha : TmH M a' (M.subTm a σ)) : TmH M (S.app f' a') (M.subTm (S.app f a) σ) :=
  TmH.trans (S.app_congr eA (codStep σ eA eB) (TmH.convR (S.Pi_sub A B σ) hf) ha)
    (TmH.symm (S.app_sub f a σ))

/-- The code `π` along `σ`. -/
def piCodeStep (σ : C.Hom Y X) {a : M.Tm X (S.U X)} {b : M.Tm (M.ext X (S.El a)) (S.U _)}
    {a' : M.Tm Y (S.U Y)} {b' : M.Tm (M.ext Y (S.El a')) (S.U _)} (ha : TmH M a' (M.subTm a σ))
    (E : M.TyEq (S.El a') (M.subTy (S.El a) σ)) (hb : TmH M b' (M.subTm b (liftE σ E))) :
    TmH M (S.pi a' b') (M.subTm (S.pi a b) σ) :=
  let e := TmH.toEq (TmH.convR (S.U_sub σ) ha)
  TmH.trans
    (TmH.ofEq (S.pi_congr e (TmH.trans hb
      (TmH.trans (TmH.subHom b (liftE_lift2 σ E (M.tySymm (S.El_sub a σ)) (S.El_congr e)))
        (TmH.trans (TmH.subComp b _ _) (TmH.sub (TmH.symm (TmH.conv _ _)) _))))))
    (TmH.symm (S.pi_sub a b σ))

/-- `El` along `σ`: an interpretation as a term of `U`, reindexed, decodes to the reindexed
type. -/
def elStep (σ : C.Hom Y X) {F : TmFam M X} {G : TmFam M Y} (x : (F.el S).Carrier) (y : G.Carrier)
    (h : TmH M (G.tm y) (M.subTm (F.tm x.1) σ)) :
    (e : M.TyEq (G.ty y) (S.U Y)) ×
      M.TyEq (S.El (M.conv e (G.tm y))) (M.subTy (S.El (M.conv x.2 (F.tm x.1))) σ) :=
  let e := M.tyTrans h.1 (M.tyTrans (tySub x.2 σ) (S.U_sub σ))
  ⟨e, elSub S σ (TmH.convSub e x.2 h)⟩

/-! ## Reindexing of interpretations -/

/-- Every interpretation in `F` gives one in `G`, equal to it along `σ`. -/
abbrev RTm (σ : C.Hom Y X) (F : TmFam M X) (G : TmFam M Y) : Type w' :=
  (x : F.Carrier) → (y : G.Carrier) × TmH M (G.tm y) (M.subTm (F.tm x) σ)

/-- Every interpretation in `F` gives one in `G`, equal to it along `σ`. -/
abbrev RTy (σ : C.Hom Y X) (F : TyFam M X) (G : TyFam M Y) : Type w' :=
  (x : F.Carrier) → (y : G.Carrier) × M.TyEq (G.ty y) (M.subTy (F.ty x) σ)

/-- From terms and direct types to all types: those by `El` follow from the terms. -/
def RTy.full (σ : C.Hom Y X) {F : TmFam M X} {G : TmFam M Y} {D : TyFam M X} {D' : TyFam M Y}
    (r : RTm σ F G) (d : RTy σ D (D'.sum (G.el S))) : RTy σ (D.sum (F.el S)) (D'.sum (G.el S))
  | .inl x => d x
  | .inr x =>
    let p := elStep S σ x (r x.1).1 (r x.1).2
    ⟨.inr ⟨(r x.1).1, p.1⟩, p.2⟩

end

variable (S : UPi M)

/-- A kit for reindexing: a relation between `σ`, `s`, `ρ` and `ρ'` that gives the
interpretations of the variables, and is preserved under a binder. -/
structure Kit where
  H : {X Y : C.Obj} → C.Hom Y X → (Nat → Raw) → Env M X → Env M Y → Type w'
  var : {X Y : C.Obj} → {σ : C.Hom Y X} → {s : Nat → Raw} → {ρ : Env M X} → {ρ' : Env M Y} →
    H σ s ρ ρ' → Interprets S σ s ρ ρ'
  up : {X Y : C.Obj} → {σ : C.Hom Y X} → {s : Nat → Raw} → {ρ : Env M X} → {ρ' : Env M Y} →
    H σ s ρ ρ' → {A : M.Ty X} → {A' : M.Ty Y} → (E : M.TyEq A' (M.subTy A σ)) →
    H (liftE σ E) (Raw.ups s) (ρ.ext A) (ρ'.ext A')

/-- What reindexing gives for `t`: the interpretations as terms, and the direct ones as types. -/
abbrev RRes {X Y : C.Obj} (σ : C.Hom Y X) (s : Nat → Raw) (t : Raw) (ρ : Env M X)
    (ρ' : Env M Y) : Type w' :=
  RTm σ (ITm S t X ρ) (ITm S (t.sub s) Y ρ') × RTy σ (interp S t X ρ).2 (ITy S (t.sub s) Y ρ')

/-- **Reindexing**, for a kit, by recursion on the raw term. -/
def reindexK (K : Kit S) : (t : Raw) → {X Y : C.Obj} → (σ : C.Hom Y X) → (s : Nat → Raw) →
    (ρ : Env M X) → (ρ' : Env M Y) → K.H σ s ρ ρ' → RRes S σ s t ρ ρ'
  | .var i, _, _, _, _, _, _, h => (fun x => K.var h i x.down.down, fun x => x.elim)
  | .univ, _, _, σ, _, _, _, _ => (fun x => x.elim, fun _ => ⟨.inl ⟨⟩, M.tySymm (S.U_sub σ)⟩)
  | .pi A B, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let ra := (reindexK K A σ s ρ ρ' h).1 x.a
      let ea := M.tyTrans ra.2.1 (M.tyTrans (tySub x.ea σ) (S.U_sub σ))
      let ha := TmH.convSub ea x.ea ra.2
      let E := elSub S σ ha
      let rb := (reindexK K B _ _ _ _ (K.up h E)).1 x.b
      let eb := M.tyTrans rb.2.1 (M.tyTrans (tySub x.eb _) (S.U_sub _))
      ⟨⟨ra.1, ea, rb.1, eb⟩, piCodeStep S σ ha E (TmH.convSub eb x.eb rb.2)⟩,
     fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.a
      let h' := K.up h rA.2
      let rB := RTy.full S _ (reindexK K B _ _ _ _ h').1 (reindexK K B _ _ _ _ h').2 x.b
      ⟨.inl ⟨rA.1, rB.1⟩, piTyStep S σ rA.2 rB.2⟩)
  | .lam A B t, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.a
      let h' := K.up h rA.2
      let rB := RTy.full S _ (reindexK K B _ _ _ _ h').1 (reindexK K B _ _ _ _ h').2 x.b
      let rt := (reindexK K t _ _ _ _ h').1 x.t
      let e := M.tyTrans rt.2.1 (M.tyTrans (tySub x.e _) (M.tySymm rB.2))
      ⟨⟨rA.1, rB.1, rt.1, e⟩, lamStep S σ rA.2 (TmH.convSub e x.e rt.2)⟩,
     fun x => x.elim)
  | .app A B f a, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.A
      let h' := K.up h rA.2
      let rB := RTy.full S _ (reindexK K B _ _ _ _ h').1 (reindexK K B _ _ _ _ h').2 x.B
      let rf := (reindexK K f σ s ρ ρ' h).1 x.f
      let ra := (reindexK K a σ s ρ ρ' h).1 x.a
      let ef := M.tyTrans rf.2.1 (M.tyTrans (tySub x.ef σ) (M.tySymm (piTyStep S σ rA.2 rB.2)))
      let ea := M.tyTrans ra.2.1 (M.tyTrans (tySub x.ea σ) (M.tySymm rA.2))
      ⟨⟨rA.1, rB.1, rf.1, ra.1, ef, ea⟩,
        appStep S σ rA.2 rB.2 (TmH.convSub ef x.ef rf.2) (TmH.convSub ea x.ea ra.2)⟩,
     fun x => x.elim)
  | .prop, _, _, _, _, _, _, _ | .empty, _, _, _, _, _, _, _ | .unit, _, _, _, _, _, _, _
  | .bool, _, _, _, _, _, _, _ | .sig _ _, _, _, _, _, _, _, _ | .id _ _ _, _, _, _, _, _, _, _
  | .pair _ _ _ _, _, _, _, _, _, _, _ | .fst _ _ _, _, _, _, _, _, _, _
  | .snd _ _ _, _, _, _, _, _, _, _ | .star, _, _, _, _, _, _, _ | .refl _ _, _, _, _, _, _, _, _
  | .abort _ _, _, _, _, _, _, _, _ | .tt, _, _, _, _, _, _, _ | .ff, _, _, _, _, _, _, _
  | .ite _ _ _ _, _, _, _, _, _, _, _ | .plift _, _, _, _, _, _, _, _
  | .all _ _, _, _, _, _, _, _, _ | .allI _ _ _, _, _, _, _, _, _, _
  | .allE _ _ _ _, _, _, _, _, _, _, _ | .exf _, _, _, _, _, _, _, _
  | .W _ _, _, _, _, _, _, _, _ | .sup _ _ _ _, _, _, _, _, _, _, _
  | .wrec _ _ _ _ _, _, _, _, _, _, _, _ => (fun x => x.elim, fun x => x.elim)

/-- Reindexing of all interpretations as types. -/
def reindexTy (K : Kit S) (t : Raw) {X Y : C.Obj} (σ : C.Hom Y X) (s : Nat → Raw) (ρ : Env M X)
    (ρ' : Env M Y) (h : K.H σ s ρ ρ') : RTy σ (ITy S t X ρ) (ITy S (t.sub s) Y ρ') :=
  RTy.full S σ (reindexK S K t σ s ρ ρ' h).1 (reindexK S K t σ s ρ ρ' h).2

/-! ## Renamings -/

/-- Along an equality of raw terms. -/
def castI {Y : C.Obj} {ρ' : Env M Y} {t t' : Raw} (e : t = t') {T : M.Ty Y} {z : M.Tm Y T}
    (p : (y : (ITm S t' Y ρ').Carrier) × TmH M ((ITm S t' Y ρ').tm y) z) :
    (y : (ITm S t Y ρ').Carrier) × TmH M ((ITm S t Y ρ').tm y) z :=
  match t', e with | _, rfl => p

/-- The kit of renamings: `s` is a renaming `r`, interpreted by `σ`. -/
def renKit : Kit S where
  H σ s ρ ρ' := (r : Nat → Nat) × PLift (∀ i, s i = .var (r i)) × Renames σ r ρ ρ'
  var h i hi := castI S (h.2.1.down i) (Interprets.ofRenames S h.2.2 i hi)
  up h _ _ E := ⟨Raw.upR h.1, ⟨Raw.ups_of_var h.2.1.down⟩, Renames.up h.2.2 E⟩

/-- **Reindexing for renamings**: if `σ` interprets the renaming `r`, every interpretation of `t`
gives one of `t.ren r`, equal to it along `σ`. -/
def renameI {X Y : C.Obj} (σ : C.Hom Y X) (r : Nat → Nat) {ρ : Env M X} {ρ' : Env M Y}
    (R : Renames σ r ρ ρ') (t : Raw) :
    RTm σ (ITm S t X ρ) (ITm S (t.ren r) Y ρ') × RTy σ (ITy S t X ρ) (ITy S (t.ren r) Y ρ') :=
  let h : (renKit S).H σ (fun i => .var (r i)) ρ ρ' := ⟨r, ⟨fun _ => rfl⟩, R⟩
  (Raw.ren_eq_sub t r) ▸
    ((reindexK S (renKit S) t σ _ ρ ρ' h).1, reindexTy S (renKit S) t σ _ ρ ρ' h)

/-- Weakening of an interpretation as a term: reindexing along `p` for the renaming `succ`. -/
def weaken {X : C.Obj} {ρ : Env M X} (A : M.Ty X) (t : Raw) :
    RTm (M.p A) (ITm S t X ρ) (ITm S t.wk _ (ρ.ext A)) :=
  (renameI S (M.p A) Nat.succ (Renames.wk ρ A) t).1

/-! ## Substitutions -/

/-- Under a binder: the lifting of `σ` interprets `ups s`. The old variables are weakened. -/
def Interprets.up {X Y : C.Obj} {σ : C.Hom Y X} {s : Nat → Raw} {ρ : Env M X} {ρ' : Env M Y}
    (I : Interprets S σ s ρ ρ') {A : M.Ty X} {A' : M.Ty Y} (E : M.TyEq A' (M.subTy A σ)) :
    Interprets S (liftE σ E) (Raw.ups s) (ρ.ext A) (ρ'.ext A') := fun
  | 0, _ => ⟨⟨⟨by simp [Env.length_ext]⟩⟩, TmH.symm (liftE_q σ E)⟩
  | i + 1, h =>
    have hi : i < ρ.length := by simpa [Env.length_ext] using h
    let y := I i hi
    let w := weaken S A' (s i) y.1
    ⟨w.1, TmH.trans w.2 (TmH.trans (TmH.sub y.2 (M.p A'))
      (TmH.trans (liftE_old σ E _) (TmH.symm (TmH.subSigmaEq (Env.get_ext_succ ρ A i hi) _))))⟩

/-- The kit of substitutions. -/
def subKit : Kit S where
  H σ s ρ ρ' := Interprets S σ s ρ ρ'
  var h := h
  up h _ _ E := Interprets.up S h E

/-- **(c) Reindexing.** -/
def reindexing : ReindexingStatement S := fun {_ _} σ s {ρ ρ'} I t =>
  ((reindexK S (subKit S) t σ s ρ ρ' I).1, reindexTy S (subKit S) t σ s ρ ρ' I)

end TTinZFC.Coherence
