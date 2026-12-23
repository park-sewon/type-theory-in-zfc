import TTinZFC.Coherence
/-!
# (e) Soundness

The soundness of the interpretation of type theory in a category with families, as in Hofmann,
"Syntax and Semantics of Dependent Types", and Streicher, *Semantics of Type Theory*
(`Interpretation.lean`), for an arbitrary `M : ECwF C` with `S : TTModel M`.

A derivation of `Γ ⊢ j` gives an interpretation of `Γ` and one of `j` over it
(`SoundnessStatement`). It is derived from a stronger statement (`SoundG`): `Γ` has an
interpretation, and `j` has one over *every* interpretation of `Γ`. For each rule there is a lemma
(`Sound.lam`, …) that gives the stronger statement for the conclusion from those for the premises.
A rule whose premises extend `Γ` by `A` takes the interpretation of `A` from a premise
`Γ ⊢ A type` or `Γ ⊢ a : A`.

The rules use reindexing (c) for weakening and substitution, and coherence (d) wherever two
premises interpret the same raw term: the interpretations of `A` in `t : A` and in `A ≡ B` are
equal.
-/

namespace TTinZFC

universe u v w u' v' w'

variable {C : ECat.{u, v, w}} {M : ECwF.{u, v, w, u', v', w'} C}

/-! ## Raw lemmas -/

theorem Raw.upR_id : Raw.upR _root_.id = _root_.id := by
  funext i; cases i <;> rfl

theorem Raw.ren_id (t : Raw) : t.ren _root_.id = t := by
  induction t <;> simp only [Raw.ren, Raw.upR_id, _root_.id, *]

variable (S : TTModel M)

/-- Application to a converted function. -/
def appConv {X : C.Obj} {A : M.Ty X} {B : M.Ty (M.ext X A)} (e : M.TyEq (S.Pi A B) (S.Pi A B))
    (f : M.Tm X (S.Pi A B)) (a : M.Tm X A) : TmH M (S.app (M.conv e f) a) (S.app f a) :=
  S.app_congr (M.tyRefl A) (M.tyTrans (M.tySymm (M.subTy_id B)) (tyHom B (C.symm (extEq_id _))))
    (TmH.conv e f) (TmH.refl a)

/-! ## Interpretations -/

/-- The interpretations of `Type` as a type are `U`. -/
def univTy {X : C.Obj} {ρ : Env M X} :
    (y : (ITy S .univ X ρ).Carrier) → M.TyEq ((ITy S .univ X ρ).ty y) (S.U X)
  | .inl _ => M.tyRefl _
  | .inr y => y.1.elim

/-- The interpretations of `0` as a type are `0`. -/
def emptyView {X : C.Obj} {ρ : Env M X} :
    (y : (ITy S .empty X ρ).Carrier) → M.TyEq ((ITy S .empty X ρ).ty y) (S.Empty X)
  | .inl _ => M.tyRefl _
  | .inr y => M.tyTrans (elConv S y.2) (S.El_empty X)

/-- The interpretations of `1` as a type are `1`. -/
def unitView {X : C.Obj} {ρ : Env M X} :
    (y : (ITy S .unit X ρ).Carrier) → M.TyEq ((ITy S .unit X ρ).ty y) (S.Unit X)
  | .inl _ => M.tyRefl _
  | .inr y => M.tyTrans (elConv S y.2) (S.El_unit X)

/-- The interpretations of `2` as a type are `2`. -/
def boolView {X : C.Obj} {ρ : Env M X} :
    (y : (ITy S .bool X ρ).Carrier) → M.TyEq ((ITy S .bool X ρ).ty y) (S.Bool X)
  | .inl _ => M.tyRefl _
  | .inr y => M.tyTrans (elConv S y.2) (S.El_bool X)

/-- An interpretation of `Id A a b` as a type gives ones of `A`, `a` and `b`, and its type is
`Id a b`. -/
def idView {X : C.Obj} {ρ : Env M X} {A a b : Raw} :
    (y : (ITy S (.id A a b) X ρ).Carrier) → (yA : (ITy S A X ρ).Carrier) ×
      (xa : (ITm S a X ρ).Carrier) × (ea : M.TyEq ((ITm S a X ρ).ty xa) ((ITy S A X ρ).ty yA)) ×
      (xb : (ITm S b X ρ).Carrier) × (eb : M.TyEq ((ITm S b X ρ).ty xb) ((ITy S A X ρ).ty yA)) ×
      M.TyEq ((ITy S (.id A a b) X ρ).ty y)
        (S.Id (M.conv ea ((ITm S a X ρ).tm xa)) (M.conv eb ((ITm S b X ρ).tm xb)))
  | .inl y => ⟨y.A, y.a, y.ea, y.b, y.eb, M.tyRefl _⟩
  | .inr y => ⟨.inr ⟨y.1.A, y.1.eA⟩, y.1.a, y.1.ea, y.1.b, y.1.eb, elId S y.2⟩

/-- The interpretations of `Prop` as a type are `Prop`. -/
def propView {X : C.Obj} {ρ : Env M X} :
    (y : (ITy S .prop X ρ).Carrier) → M.TyEq ((ITy S .prop X ρ).ty y) (S.PropT X)
  | .inl _ => M.tyRefl _
  | .inr y => M.tyTrans (elConv S y.2) (S.El_prop X)

/-- `El (PLift Q)`, through conversions. -/
def pliftEl {X : C.Obj} (e : M.TyEq (S.U X) (S.U X)) (e' : M.TyEq (S.PropT X) (S.PropT X))
    (Q : M.Tm X (S.PropT X)) : M.TyEq (S.El (M.conv e (S.PLift (M.conv e' Q)))) (S.El (S.PLift Q)) :=
  M.tyTrans (elConv S e) (S.El_congr (S.plift_congr (TmH.toEq (TmH.conv e' Q))))

/-- The interpretations of `plift P` as a type are `El (PLift P)`. -/
def pliftView {X : C.Obj} {ρ : Env M X} {P : Raw} :
    (y : (ITy S (.plift P) X ρ).Carrier) → (xP : (ITm S P X ρ).Carrier) →
      (eP : M.TyEq ((ITm S P X ρ).ty xP) (S.PropT X)) →
      M.TyEq ((ITy S (.plift P) X ρ).ty y) (S.El (S.PLift (M.conv eP ((ITm S P X ρ).tm xP))))
  | .inl y, _, _ => y.elim
  | .inr y, xP, eP => M.tyTrans (elConv S y.2) (S.El_congr (S.plift_congr
      (TmH.toEq (TmH.convL y.1.ep (TmH.convR eP (cohTm S P xP y.1.p))))))

/-- The interpretation of `plift P` as a type from one of `P`. -/
abbrev pliftOf {X : C.Obj} {ρ : Env M X} {P : Raw} (xP : (ITm S P X ρ).Carrier)
    (eP : M.TyEq ((ITm S P X ρ).ty xP) (S.PropT X)) : (ITy S (.plift P) X ρ).Carrier :=
  .inr ⟨⟨xP, eP⟩, M.tyRefl _⟩

/-- An interpretation of `∀ p : Prop. p` is `⊥`. -/
def botTm {X : C.Obj} {ρ : Env M X} (x : (ITm S Raw.bot X ρ).Carrier) :
    TmH M ((ITm S Raw.bot X ρ).tm x) (botP S) :=
  let e := propView S x.A
  TmH.ofEq (S.all_congr e (TmH.trans (TmH.conv _ _)
    (TmH.trans (TmH.symm (extEq_q e)) (TmH.sub (TmH.symm (TmH.conv _ _)) _))))

/-- The interpretations of `plift ⊥` as a type are `El (PLift ⊥)`. -/
def botView {X : C.Obj} {ρ : Env M X} :
    (y : (ITy S (.plift Raw.bot) X ρ).Carrier) →
      M.TyEq ((ITy S (.plift Raw.bot) X ρ).ty y) (S.El (S.PLift (botP S)))
  | .inl y => y.elim
  | .inr y => M.tyTrans (elConv S y.2)
      (S.El_congr (S.plift_congr (TmH.toEq (TmH.convL y.1.ep (botTm S y.1.p)))))

/-- The section of an interpretation of `a` interprets the substitution `a, 0, 1, …`. -/
def Interprets.single {X : C.Obj} {ρ : Env M X} {a : Raw} (xa : (ITm S a X ρ).Carrier)
    {A : M.Ty X} (E : M.TyEq ((ITm S a X ρ).ty xa) A) :
    Interprets S (sec M (M.conv E ((ITm S a X ρ).tm xa))) (Raw.single a) (ρ.ext A) ρ
  | 0, _ => ⟨xa, TmH.symm (TmH.trans (sec_q _) (TmH.conv E _))⟩
  | i + 1, h =>
    have hi : i < ρ.length := by simpa [Env.length_ext] using h
    ⟨⟨⟨hi⟩⟩, TmH.symm (TmH.trans (TmH.subSigmaEq (Env.get_ext_succ ρ A i hi) _)
      (TmH.trans (TmH.symm (TmH.subComp _ _ _)) (TmH.trans (TmH.subHom _ (sec_p _)) (TmH.subId _))))⟩

/-- Along an equality of the raw terms of the target. -/
def castY {X Y : C.Obj} {σ : C.Hom Y X} {ρ' : Env M Y} {F : TmFam M X} {G : TyFam M X}
    {t₁ t₂ : Raw} (e : t₁ = t₂) (r : RTm σ F (ITm S t₁ Y ρ') × RTy σ G (ITy S t₁ Y ρ')) :
    RTm σ F (ITm S t₂ Y ρ') × RTy σ G (ITy S t₂ Y ρ') :=
  match t₂, e with | _, rfl => r

/-- A morphism that respects the variables reindexes the interpretations of `t` to ones of
`t`. -/
def transport {X Y : C.Obj} {σ : C.Hom Y X} {ρ : Env M X} {ρ' : Env M Y} (R : Respects σ ρ ρ')
    (t : Raw) : RTm σ (ITm S t X ρ) (ITm S t Y ρ') × RTy σ (ITy S t X ρ) (ITy S t Y ρ') :=
  castY S (Raw.ren_id t) (renameI S σ id R.2 t)

/-- The interpretations of a judgement, reindexed along `σ` for a map of raw terms. -/
def JI.map {X Y : C.Obj} {σ : C.Hom Y X} {ρ : Env M X} {ρ' : Env M Y} (f : Raw → Raw)
    (rtm : ∀ t, RTm σ (ITm S t X ρ) (ITm S (f t) Y ρ'))
    (rty : ∀ t, RTy σ (ITy S t X ρ) (ITy S (f t) Y ρ')) : (j : J) → JI S X ρ j → JI S Y ρ' (j.map f)
  | .ty A, x => (rty A x).1
  | .tm t A, ⟨x, y, e⟩ =>
    ⟨(rtm t x).1, (rty A y).1, M.tyTrans (rtm t x).2.1 (M.tyTrans (tySub e σ) (M.tySymm (rty A y).2))⟩
  | .eqty A B, ⟨x, y, e⟩ =>
    ⟨(rty A x).1, (rty B y).1, M.tyTrans (rty A x).2 (M.tyTrans (tySub e σ) (M.tySymm (rty B y).2))⟩
  | .eqtm t s A, ⟨x, y, z, e, h⟩ =>
    ⟨(rtm t x).1, (rtm s y).1, (rty A z).1,
      M.tyTrans (rtm t x).2.1 (M.tyTrans (tySub e σ) (M.tySymm (rty A z).2)),
      TmH.trans (rtm t x).2 (TmH.trans (TmH.sub h σ) (TmH.symm (rtm s y).2))⟩

/-- The object of an interpretation of a context. -/
abbrev ob {Γ : List Raw} (c : (ctxI S Γ).1) : C.Obj := ((ctxI S Γ).2 c).1
/-- The environment of an interpretation of a context. -/
abbrev en {Γ : List Raw} (c : (ctxI S Γ).1) : Env M (ob S c) := ((ctxI S Γ).2 c).2

/-- The stronger statement: an interpretation of `Γ`, and one of `j` over every interpretation
of `Γ`. -/
abbrev SoundG (Γ : List Raw) (j : J) : Type w' :=
  (ctxI S Γ).1 × ((c : (ctxI S Γ).1) → JI S (ob S c) (en S c) j)


/-- A type equal to an interpretation of `B[a]` is equal to `B[a]` for given interpretations of
`B` and `a`. -/
def instTy {X : C.Obj} {ρ : Env M X} {A : M.Ty X} {B a : Raw}
    (yB : (ITy S B (M.ext X A) (ρ.ext A)).Carrier) (xa : (ITm S a X ρ).Carrier)
    (ea : M.TyEq ((ITm S a X ρ).ty xa) A) {T : M.Ty X} (y : (ITy S (B.inst a) X ρ).Carrier)
    (e : M.TyEq T ((ITy S (B.inst a) X ρ).ty y)) :
    M.TyEq T (M.subTy ((ITy S B _ _).ty yB) (sec M (M.conv ea ((ITm S a X ρ).tm xa)))) :=
  let r := (reindexing S _ _ (Interprets.single S xa ea) B).2 yB
  M.tyTrans e (M.tyTrans (cohTy S (B.inst a) r.1 y) r.2)

/-- `B[tt]` and `B[ff]`, for `B` over `X.2`. -/
def caseTy {X : C.Obj} {ρ : Env M X} {B k : Raw} (b : M.Tm X (S.Bool X))
    (hk : (x : (ITm S k X ρ).Carrier) → TmH M ((ITm S k X ρ).tm x) b)
    (xk : (ITm S k X ρ).Carrier) (ek : M.TyEq ((ITm S k X ρ).ty xk) (S.Bool X))
    (yB : (ITy S B _ (ρ.ext (S.Bool X))).Carrier) {T : M.Ty X} (y : (ITy S (B.inst k) X ρ).Carrier)
    (e : M.TyEq T ((ITy S (B.inst k) X ρ).ty y)) :
    M.TyEq T (M.subTy ((ITy S B _ _).ty yB) (sec M b)) :=
  M.tyTrans (instTy S yB xk ek y e) (tyHom _ (secCongr (TmH.convL ek (hk xk))))

/-- From `P ≡ P' : Prop` over `X.A` and `A ≡ A'`: interpretations of `P` and of `P'` over `X.A'`,
equal along `extEq` and along `liftE id`. -/
def allEqData {X : C.Obj} {ρ : Env M X} {A A' P P' : Raw} (yA : (ITy S A X ρ).Carrier)
    (yA' : (ITy S A' X ρ).Carrier) (eA : M.TyEq ((ITy S A X ρ).ty yA) ((ITy S A' X ρ).ty yA'))
    (d : JI S _ (ρ.ext ((ITy S A X ρ).ty yA)) (.eqtm P P' .prop)) :
    (xP : (ITm S P _ (ρ.ext ((ITy S A X ρ).ty yA))).Carrier) ×
      (eP : M.TyEq ((ITm S P _ _).ty xP) (S.PropT _)) ×
      (xP' : (ITm S P' _ (ρ.ext ((ITy S A' X ρ).ty yA'))).Carrier) ×
      (eP' : M.TyEq ((ITm S P' _ _).ty xP') (S.PropT _)) ×
      TmH M (M.conv eP ((ITm S P _ _).tm xP)) (M.subTm (M.conv eP' ((ITm S P' _ _).tm xP')) (extEq M eA)) ×
      TmH M (M.conv eP' ((ITm S P' _ _).tm xP'))
        (M.subTm (M.conv eP ((ITm S P _ _).tm xP)) (liftE (C.id X) (swapE eA))) :=
  let ⟨xP, xP'', zP, eP, hP⟩ := d
  let tP := (transport S (Respects.up (Respects.id ρ) (swapE eA)) P').1 xP''
  let eP1 := M.tyTrans eP (propView S zP)
  let eP2 := M.tyTrans tP.2.1 (M.tyTrans (tySub (M.tyTrans (M.tySymm hP.1) eP1) _) (S.PropT_sub _))
  ⟨xP, eP1, tP.1, eP2,
    TmH.convL eP1 (TmH.trans hP (TmH.trans (swapTmEq eA tP.2) (TmH.sub (TmH.symm (TmH.conv eP2 _)) _))),
    TmH.convL eP2 (TmH.trans tP.2 (TmH.sub (TmH.trans (TmH.symm hP) (TmH.symm (TmH.conv eP1 _))) _))⟩

/-- The interpretations of the type `B[a] → W A B` of `f` in `sup A B a f`, for interpretations of
`A`, `B` and `a`. -/
def supFunTy {X : C.Obj} {ρ : Env M X} {A B a : Raw} (yA : (ITy S A X ρ).Carrier)
    (yB : (ITy S B _ (ρ.ext ((ITy S A X ρ).ty yA))).Carrier) (xa : (ITm S a X ρ).Carrier)
    (ea : M.TyEq ((ITm S a X ρ).ty xa) ((ITy S A X ρ).ty yA))
    (yf : (ITy S (.pi (B.inst a) (Raw.W A B).wk) X ρ).Carrier) {T : M.Ty X}
    (e : M.TyEq T ((ITy S _ X ρ).ty yf)) :
    M.TyEq T (S.Pi (M.subTy ((ITy S B _ _).ty yB) (sec M (M.conv ea ((ITm S a X ρ).tm xa))))
      (M.subTy (S.W ((ITy S A X ρ).ty yA) ((ITy S B _ _).ty yB)) (M.p _))) :=
  let r1 := (reindexing S _ _ (Interprets.single S xa ea) B).2 yB
  let r2 := (renameI S _ Nat.succ (Renames.wk ρ ((ITy S _ X ρ).ty r1.1)) (.W A B)).2 (.inl ⟨yA, yB⟩)
  let z : (ITy S (.pi (B.inst a) (Raw.W A B).wk) X ρ).Carrier := .inl ⟨r1.1, r2.1⟩
  M.tyTrans e (M.tyTrans (cohTy S _ z yf)
    (S.Pi_congr r1.2 (M.tyTrans r2.2 (M.tySymm (subSubHom _ _ _ (extEq_p r1.2))))))

/-! ## The rules

One lemma for each rule: from the stronger statements for the premises, the one for the
conclusion. A rule whose premises extend `Γ` by `A` takes the interpretation of `A` from a premise
about `A` over `Γ`. -/

namespace Sound

/-! ### Structure -/

def var {Γ A} (r : SoundG S Γ (.ty A)) : SoundG S (A :: Γ) (.tm (.var 0) A.wk) :=
  (⟨r.1, r.2 r.1⟩, fun ⟨c, a⟩ =>
    let y := (renameI S _ Nat.succ (Renames.wk (en S c) ((ITy S A _ _).ty a)) A).2 a
    ⟨⟨⟨Nat.zero_lt_succ _⟩⟩, y.1, M.tySymm y.2⟩)

def wk {Γ A j} (rA : SoundG S Γ (.ty A)) (r : SoundG S Γ j) : SoundG S (A :: Γ) (j.map Raw.wk) :=
  (⟨rA.1, rA.2 rA.1⟩, fun ⟨c, a⟩ =>
    let W := Renames.wk (en S c) ((ITy S A _ _).ty a)
    JI.map S Raw.wk (fun t => (renameI S _ _ W t).1) (fun t => (renameI S _ _ W t).2) j (r.2 c))

def sub {Γ A a j} (r : SoundG S (A :: Γ) j) (ra : SoundG S Γ (.tm a A)) :
    SoundG S Γ (j.map (Raw.inst · a)) :=
  (ra.1, fun c =>
    let x := ra.2 c
    let I := Interprets.single S x.1 x.2.2
    JI.map S (Raw.inst · a) (fun t => (reindexing S _ _ I t).1) (fun t => (reindexing S _ _ I t).2)
      j (r.2 ⟨c, x.2.1⟩))

/-! ### Equality -/

def rflTy {Γ A} (r : SoundG S Γ (.ty A)) : SoundG S Γ (.eqty A A) :=
  (r.1, fun c => ⟨r.2 c, r.2 c, M.tyRefl _⟩)

def symTy {Γ A B} (r : SoundG S Γ (.eqty A B)) : SoundG S Γ (.eqty B A) :=
  (r.1, fun c => let x := r.2 c; ⟨x.2.1, x.1, M.tySymm x.2.2⟩)

def trTy {Γ A B C} (r : SoundG S Γ (.eqty A B)) (r' : SoundG S Γ (.eqty B C)) :
    SoundG S Γ (.eqty A C) :=
  (r.1, fun c =>
    let x := r.2 c
    let y := r'.2 c
    ⟨x.1, y.2.1, M.tyTrans x.2.2 (M.tyTrans (cohTy S B y.1 x.2.1) y.2.2)⟩)

def rfl {Γ t A} (r : SoundG S Γ (.tm t A)) : SoundG S Γ (.eqtm t t A) :=
  (r.1, fun c => let x := r.2 c; ⟨x.1, x.1, x.2.1, x.2.2, TmH.refl _⟩)

def sym {Γ t s A} (r : SoundG S Γ (.eqtm t s A)) : SoundG S Γ (.eqtm s t A) :=
  (r.1, fun c =>
    let ⟨x, y, z, e, h⟩ := r.2 c
    ⟨y, x, z, M.tyTrans (M.tySymm h.1) e, TmH.symm h⟩)

def tr {Γ t s r A} (rr : SoundG S Γ (.eqtm t s A)) (rr' : SoundG S Γ (.eqtm s r A)) :
    SoundG S Γ (.eqtm t r A) :=
  (rr.1, fun c =>
    let ⟨x, y, z, e, h⟩ := rr.2 c
    let ⟨y', w, _, _, h'⟩ := rr'.2 c
    ⟨x, w, z, e, TmH.trans h (TmH.trans (cohTm S s y' y) h')⟩)

def conv {Γ t A B} (r : SoundG S Γ (.tm t A)) (r' : SoundG S Γ (.eqty A B)) :
    SoundG S Γ (.tm t B) :=
  (r.1, fun c =>
    let ⟨x, y, e⟩ := r.2 c
    let ⟨y', z, e'⟩ := r'.2 c
    ⟨x, z, M.tyTrans e (M.tyTrans (cohTy S A y' y) e')⟩)

def convEq {Γ t s A B} (r : SoundG S Γ (.eqtm t s A)) (r' : SoundG S Γ (.eqty A B)) :
    SoundG S Γ (.eqtm t s B) :=
  (r.1, fun c =>
    let ⟨x, y, z, e, h⟩ := r.2 c
    let ⟨z', w, e'⟩ := r'.2 c
    ⟨x, y, w, M.tyTrans e (M.tyTrans (cohTy S A z' z) e'), h⟩)

/-- The sections of the interpretations of two equal terms `a ≡ a'` are equal. -/
def secEq {Γ A a a'} (c : (ctxI S Γ).1) (xa : (ITm S a _ (en S c)).Carrier)
    (ya : (ITy S A _ (en S c)).Carrier) (ea : M.TyEq ((ITm S a _ _).ty xa) ((ITy S A _ _).ty ya))
    (xa' : (ITm S a' _ (en S c)).Carrier) (ea' : M.TyEq ((ITm S a' _ _).ty xa') ((ITy S A _ _).ty ya))
    (raa : JI S (ob S c) (en S c) (.eqtm a a' A)) :
    C.Eq (sec M (M.conv ea ((ITm S a _ _).tm xa))) (sec M (M.conv ea' ((ITm S a' _ _).tm xa'))) :=
  let ⟨u, u', _, _, h⟩ := raa
  secCongr (TmH.convL ea (TmH.convR ea' (TmH.trans (cohTm S a u xa) (TmH.trans h (cohTm S a' xa' u')))))

def congTy {Γ A B a a'} (rB : SoundG S (A :: Γ) (.ty B)) (ra : SoundG S Γ (.tm a A))
    (ra' : SoundG S Γ (.tm a' A)) (raa : SoundG S Γ (.eqtm a a' A)) :
    SoundG S Γ (.eqty (B.inst a) (B.inst a')) :=
  (ra.1, fun c =>
    let ⟨xa, ya, ea⟩ := ra.2 c
    let ⟨xa', ya', ea'⟩ := ra'.2 c
    let b := rB.2 ⟨c, ya⟩
    let ea'' := M.tyTrans ea' (cohTy S A ya ya')
    let y := (reindexing S _ _ (Interprets.single S xa ea) B).2 b
    let y' := (reindexing S _ _ (Interprets.single S xa' ea'') B).2 b
    let hs := secEq S c xa ya ea xa' ea'' (raa.2 c)
    ⟨y.1, y'.1, M.tyTrans y.2 (M.tyTrans (tyHom _ hs) (M.tySymm y'.2))⟩)

def cong {Γ A B t a a'} (rt : SoundG S (A :: Γ) (.tm t B)) (ra : SoundG S Γ (.tm a A))
    (ra' : SoundG S Γ (.tm a' A)) (raa : SoundG S Γ (.eqtm a a' A)) :
    SoundG S Γ (.eqtm (t.inst a) (t.inst a') (B.inst a)) :=
  (ra.1, fun c =>
    let ⟨xa, ya, ea⟩ := ra.2 c
    let ⟨xa', ya', ea'⟩ := ra'.2 c
    let ⟨xt, xb, et⟩ := rt.2 ⟨c, ya⟩
    let ea'' := M.tyTrans ea' (cohTy S A ya ya')
    let I := Interprets.single S xa ea
    let yt := (reindexing S _ _ I t).1 xt
    let yt' := (reindexing S _ _ (Interprets.single S xa' ea'') t).1 xt
    let yB := (reindexing S _ _ I B).2 xb
    let hs := secEq S c xa ya ea xa' ea'' (raa.2 c)
    ⟨yt.1, yt'.1, yB.1, M.tyTrans yt.2.1 (M.tyTrans (tySub et _) (M.tySymm yB.2)),
      TmH.trans yt.2 (TmH.trans (TmH.subHom _ hs) (TmH.symm yt'.2))⟩)

/-! ### `Type` -/

def univ : SoundG S [] (.ty .univ) := (⟨⟩, fun _ => .inl ⟨⟩)

def el {Γ A} (r : SoundG S Γ (.tm A .univ)) : SoundG S Γ (.ty A) :=
  (r.1, fun c => let ⟨x, y, e⟩ := r.2 c; .inr ⟨x, M.tyTrans e (univTy S y)⟩)

def elEq {Γ A B} (r : SoundG S Γ (.eqtm A B .univ)) : SoundG S Γ (.eqty A B) :=
  (r.1, fun c =>
    let ⟨x, y, z, e, h⟩ := r.2 c
    let eX := M.tyTrans e (univTy S z)
    let eY := M.tyTrans (M.tySymm h.1) eX
    ⟨.inr ⟨x, eX⟩, .inr ⟨y, eY⟩, S.El_congr (TmH.toEq (TmH.convL eX (TmH.convR eY h)))⟩)

/-! ### Π -/

def pi {Γ A B} (rA : SoundG S Γ (.ty A)) (rB : SoundG S (A :: Γ) (.ty B)) :
    SoundG S Γ (.ty (.pi A B)) :=
  (rA.1, fun c => let a := rA.2 c; .inl ⟨a, rB.2 ⟨c, a⟩⟩)

def piU {Γ A B} (rA : SoundG S Γ (.tm A .univ)) (rB : SoundG S (A :: Γ) (.tm B .univ)) :
    SoundG S Γ (.tm (.pi A B) .univ) :=
  (rA.1, fun c =>
    let ⟨xa, ya, ea⟩ := rA.2 c
    let eA := M.tyTrans ea (univTy S ya)
    let ⟨xb, yb, eb⟩ := rB.2 ⟨c, .inr ⟨xa, eA⟩⟩
    ⟨⟨xa, eA, xb, M.tyTrans eb (univTy S yb)⟩, .inl ⟨⟩, M.tyRefl _⟩)

def piEq {Γ A A' B B'} (rA : SoundG S Γ (.eqty A A')) (rB : SoundG S (A :: Γ) (.eqty B B')) :
    SoundG S Γ (.eqty (.pi A B) (.pi A' B')) :=
  (rA.1, fun c =>
    let ⟨a, a', eA⟩ := rA.2 c
    let ⟨b, b'', eB⟩ := rB.2 ⟨c, a⟩
    let rb := (transport S (Respects.up (Respects.id (en S c)) (swapE eA)) B').2 b''
    ⟨.inl ⟨a, b⟩, .inl ⟨a', rb.1⟩, S.Pi_congr eA (M.tyTrans eB (swapTyEq eA rb.2))⟩)

def lam {Γ A B t} (rA : SoundG S Γ (.ty A)) (rt : SoundG S (A :: Γ) (.tm t B)) :
    SoundG S Γ (.tm (.lam A B t) (.pi A B)) :=
  (rA.1, fun c =>
    let a := rA.2 c
    let ⟨xt, xb, et⟩ := rt.2 ⟨c, a⟩
    ⟨⟨a, xb, xt, et⟩, .inl ⟨a, xb⟩, M.tyRefl _⟩)

def lamEq {Γ A A' B B' t t'} (rA : SoundG S Γ (.eqty A A')) (rB : SoundG S (A :: Γ) (.eqty B B'))
    (rt : SoundG S (A :: Γ) (.eqtm t t' B)) :
    SoundG S Γ (.eqtm (.lam A B t) (.lam A' B' t') (.pi A B)) :=
  (rA.1, fun c =>
    let ⟨a, a', eA⟩ := rA.2 c
    let ⟨b, b'', eB⟩ := rB.2 ⟨c, a⟩
    let ⟨x, x'', z, ex, h⟩ := rt.2 ⟨c, a⟩
    let R := Respects.up (Respects.id (en S c)) (swapE eA)
    let rb := (transport S R B').2 b''
    let rx := (transport S R t').1 x''
    let e1 := M.tyTrans ex (cohTy S B b z)
    let e' := M.tyTrans rx.2.1
      (M.tyTrans (tySub (M.tyTrans (M.tySymm h.1) (M.tyTrans e1 eB)) _) (M.tySymm rb.2))
    ⟨⟨a, b, x, e1⟩, ⟨a', rb.1, rx.1, e'⟩, .inl ⟨a, b⟩, M.tyRefl _,
      S.lam_congr eA (TmH.convL e1 (TmH.trans h
        (TmH.trans (swapTmEq eA rx.2) (TmH.sub (TmH.symm (TmH.conv e' _)) _))))⟩)

def app {Γ A B f a} (rA : SoundG S Γ (.ty A)) (rB : SoundG S (A :: Γ) (.ty B))
    (rf : SoundG S Γ (.tm f (.pi A B))) (ra : SoundG S Γ (.tm a A)) :
    SoundG S Γ (.tm (.app A B f a) (B.inst a)) :=
  (rA.1, fun c =>
    let aT := rA.2 c
    let b := rB.2 ⟨c, aT⟩
    let ⟨xf, yf, ef⟩ := rf.2 c
    let ⟨xa, ya, ea⟩ := ra.2 c
    let ef' := M.tyTrans ef (cohTy S (.pi A B) (.inl ⟨aT, b⟩) yf)
    let ea' := M.tyTrans ea (cohTy S A aT ya)
    let yB := (reindexing S _ _ (Interprets.single S xa ea') B).2 b
    ⟨⟨aT, b, xf, xa, ef', ea'⟩, yB.1, M.tySymm yB.2⟩)

def appEq {Γ A A' B B' f f' a a'} (rA : SoundG S Γ (.eqty A A'))
    (rB : SoundG S (A :: Γ) (.eqty B B')) (rf : SoundG S Γ (.eqtm f f' (.pi A B)))
    (ra : SoundG S Γ (.eqtm a a' A)) :
    SoundG S Γ (.eqtm (.app A B f a) (.app A' B' f' a') (B.inst a)) :=
  (rA.1, fun c =>
    let ⟨aT, aT', eA⟩ := rA.2 c
    let ⟨b, b'', eB⟩ := rB.2 ⟨c, aT⟩
    let ⟨xf, xf', zf, ef, hf⟩ := rf.2 c
    let ⟨xa, xa', za, ea, ha⟩ := ra.2 c
    let rb := (transport S (Respects.up (Respects.id (en S c)) (swapE eA)) B').2 b''
    let eBs := M.tyTrans eB (swapTyEq eA rb.2)
    let ef1 := M.tyTrans ef (cohTy S (.pi A B) (.inl ⟨aT, b⟩) zf)
    let ea1 := M.tyTrans ea (cohTy S A aT za)
    let ef2 := M.tyTrans (M.tySymm hf.1) (M.tyTrans ef1 (S.Pi_congr eA eBs))
    let ea2 := M.tyTrans (M.tySymm ha.1) (M.tyTrans ea1 eA)
    let yB := (reindexing S _ _ (Interprets.single S xa ea1) B).2 b
    ⟨⟨aT, b, xf, xa, ef1, ea1⟩, ⟨aT', rb.1, xf', xa', ef2, ea2⟩, yB.1, M.tySymm yB.2,
      S.app_congr eA eBs (TmH.convL ef1 (TmH.convR ef2 hf)) (TmH.convL ea1 (TmH.convR ea2 ha))⟩)

def beta {Γ A B t a} (rt : SoundG S (A :: Γ) (.tm t B)) (ra : SoundG S Γ (.tm a A)) :
    SoundG S Γ (.eqtm (.app A B (.lam A B t) a) (t.inst a) (B.inst a)) :=
  (ra.1, fun c =>
    let ⟨xa, ya, ea⟩ := ra.2 c
    let ⟨xt, xb, et⟩ := rt.2 ⟨c, ya⟩
    let I := Interprets.single S xa ea
    let yt := (reindexing S _ _ I t).1 xt
    let yB := (reindexing S _ _ I B).2 xb
    ⟨⟨ya, xb, ⟨ya, xb, xt, et⟩, xa, M.tyRefl _, ea⟩, yt.1, yB.1, M.tySymm yB.2,
      TmH.trans (appConv S _ _ _) (TmH.trans (TmH.ofEq (S.beta _ _))
        (TmH.trans (TmH.sub (TmH.conv et _) _) (TmH.symm yt.2)))⟩)

def eta {Γ A B f} (rA : SoundG S Γ (.ty A)) (rB : SoundG S (A :: Γ) (.ty B))
    (rf : SoundG S Γ (.tm f (.pi A B))) :
    SoundG S Γ (.eqtm (.lam A B (.app A.wk (B.ren (Raw.upR .succ)) f.wk (.var 0))) f (.pi A B)) :=
  (rA.1, fun c =>
    let aT := rA.2 c
    let b := rB.2 ⟨c, aT⟩
    let ⟨xf, yf, ef⟩ := rf.2 c
    let ef' := M.tyTrans ef (cohTy S (.pi A B) (.inl ⟨aT, b⟩) yf)
    let W := Renames.wk (en S c) ((ITy S A _ _).ty aT)
    let wa := (renameI S _ _ W A).2 aT
    let wb := (renameI S _ _ (Renames.up W wa.2) B).2 b
    let wf := (renameI S _ _ W f).1 xf
    let ev := M.tySymm wa.2
    let efw := M.tyTrans wf.2.1 (M.tyTrans (tySub ef' _) (M.tySymm (piTyStep S _ wa.2 wb.2)))
    let eL := M.tyTrans (tySub wb.2 _) (M.tyTrans (M.tySymm (M.subTy_comp _ _ _))
      (M.tyTrans (tyHom _ (etaHom wa.2 ev)) (M.subTy_id _)))
    ⟨⟨aT, b, ⟨wa.1, wb.1, wf.1, ⟨⟨Nat.zero_lt_succ _⟩⟩, efw, ev⟩, eL⟩, xf, .inl ⟨aT, b⟩,
      M.tyRefl _,
      TmH.trans (S.eta _ _ (TmH.convL eL (S.app_congr wa.2 (codStep _ wa.2 wb.2)
        (TmH.convR _ (TmH.convSub efw ef' wf.2)) (TmH.conv ev _)))) (TmH.conv ef' _)⟩)

/-! ### 0 -/

def empty : SoundG S [] (.tm .empty .univ) := (⟨⟩, fun _ => ⟨⟨⟩, .inl ⟨⟩, M.tyRefl _⟩)

def abort {Γ C t} (rC : SoundG S Γ (.ty C)) (rt : SoundG S Γ (.tm t .empty)) :
    SoundG S Γ (.tm (.abort C t) C) :=
  (rC.1, fun c =>
    let yC := rC.2 c
    let ⟨xt, yt, et⟩ := rt.2 c
    ⟨⟨yC, xt, M.tyTrans et (emptyView S yt)⟩, yC, M.tyRefl _⟩)

def abortEq {Γ C C' t t'} (rC : SoundG S Γ (.eqty C C')) (rt : SoundG S Γ (.eqtm t t' .empty)) :
    SoundG S Γ (.eqtm (.abort C t) (.abort C' t') C) :=
  (rC.1, fun c =>
    let ⟨yC, yC', eC⟩ := rC.2 c
    let ⟨xt, xt', zt, et, ht⟩ := rt.2 c
    let e1 := M.tyTrans et (emptyView S zt)
    let e2 := M.tyTrans (M.tySymm ht.1) e1
    ⟨⟨yC, xt, e1⟩, ⟨yC', xt', e2⟩, yC, M.tyRefl _,
      S.abort_congr eC (TmH.toEq (TmH.convL e1 (TmH.convR e2 ht)))⟩)

/-! ### 1 -/

def unit : SoundG S [] (.tm .unit .univ) := (⟨⟩, fun _ => ⟨⟨⟩, .inl ⟨⟩, M.tyRefl _⟩)

def star : SoundG S [] (.tm .star .unit) := (⟨⟩, fun _ => ⟨⟨⟩, .inl ⟨⟩, M.tyRefl _⟩)

def unitEta {Γ t} (rt : SoundG S Γ (.tm t .unit)) : SoundG S Γ (.eqtm t .star .unit) :=
  (rt.1, fun c =>
    let ⟨xt, yt, et⟩ := rt.2 c
    let e := M.tyTrans et (unitView S yt)
    ⟨xt, ⟨⟩, yt, et, TmH.trans (TmH.symm (TmH.conv e _)) (TmH.ofEq (S.unit_eta _))⟩)

/-! ### 2 -/

def bool : SoundG S [] (.tm .bool .univ) := (⟨⟩, fun _ => ⟨⟨⟩, .inl ⟨⟩, M.tyRefl _⟩)

def tt : SoundG S [] (.tm .tt .bool) := (⟨⟩, fun _ => ⟨⟨⟩, .inl ⟨⟩, M.tyRefl _⟩)

def ff : SoundG S [] (.tm .ff .bool) := (⟨⟩, fun _ => ⟨⟨⟩, .inl ⟨⟩, M.tyRefl _⟩)

/-- `C[tt]`, for the direct interpretation of `2` in the context. -/
abbrev ttTy {X : C.Obj} {ρ : Env M X} {C : Raw} (yC : (ITy S C _ (ρ.ext (S.Bool X))).Carrier)
    {T : M.Ty X} (y : (ITy S (C.inst .tt) X ρ).Carrier) (e : M.TyEq T ((ITy S _ X ρ).ty y)) :=
  caseTy S (B := C) (k := .tt) (S.tt X) (fun _ => TmH.refl _) ⟨⟩ (M.tyRefl _) yC y e

/-- `C[ff]`, for the direct interpretation of `2` in the context. -/
abbrev ffTy {X : C.Obj} {ρ : Env M X} {C : Raw} (yC : (ITy S C _ (ρ.ext (S.Bool X))).Carrier)
    {T : M.Ty X} (y : (ITy S (C.inst .ff) X ρ).Carrier) (e : M.TyEq T ((ITy S _ X ρ).ty y)) :=
  caseTy S (B := C) (k := .ff) (S.ff X) (fun _ => TmH.refl _) ⟨⟩ (M.tyRefl _) yC y e

def ite {Γ C c t e} (rC : SoundG S (.bool :: Γ) (.ty C)) (rc : SoundG S Γ (.tm c .bool))
    (rt : SoundG S Γ (.tm t (C.inst .tt))) (re : SoundG S Γ (.tm e (C.inst .ff))) :
    SoundG S Γ (.tm (.ite C c t e) (C.inst c)) :=
  (rc.1, fun γ =>
    let yC := rC.2 ⟨γ, .inl ⟨⟩⟩
    let ⟨xc, yc, ec⟩ := rc.2 γ
    let ec' := M.tyTrans ec (boolView S yc)
    let ⟨xt, yt, et⟩ := rt.2 γ
    let ⟨xe, ye, ee⟩ := re.2 γ
    let r := (reindexing S _ _ (Interprets.single S xc ec') C).2 yC
    ⟨⟨yC, xc, ec', xt, ttTy S yC yt et, xe, ffTy S yC ye ee⟩, r.1, M.tySymm r.2⟩)

def iteEq {Γ C C' c c' t t' e e'} (rC : SoundG S (.bool :: Γ) (.eqty C C'))
    (rc : SoundG S Γ (.eqtm c c' .bool)) (rt : SoundG S Γ (.eqtm t t' (C.inst .tt)))
    (re : SoundG S Γ (.eqtm e e' (C.inst .ff))) :
    SoundG S Γ (.eqtm (.ite C c t e) (.ite C' c' t' e') (C.inst c)) :=
  (rc.1, fun γ =>
    let ⟨yC, yC', eC⟩ := rC.2 ⟨γ, .inl ⟨⟩⟩
    let ⟨xc, xc', zc, ec, hc⟩ := rc.2 γ
    let ⟨xt, xt', zt, et, ht⟩ := rt.2 γ
    let ⟨xe, xe', ze, ee, he⟩ := re.2 γ
    let ec1 := M.tyTrans ec (boolView S zc)
    let ec2 := M.tyTrans (M.tySymm hc.1) ec1
    let et1 := ttTy S yC zt et
    let et2 := M.tyTrans (M.tySymm ht.1) (M.tyTrans et1 (tySub eC _))
    let ee1 := ffTy S yC ze ee
    let ee2 := M.tyTrans (M.tySymm he.1) (M.tyTrans ee1 (tySub eC _))
    let r := (reindexing S _ _ (Interprets.single S xc ec1) C).2 yC
    ⟨⟨yC, xc, ec1, xt, et1, xe, ee1⟩, ⟨yC', xc', ec2, xt', et2, xe', ee2⟩, r.1, M.tySymm r.2,
      S.ite_congr eC (TmH.toEq (TmH.convL ec1 (TmH.convR ec2 hc)))
        (TmH.convL et1 (TmH.convR et2 ht)) (TmH.convL ee1 (TmH.convR ee2 he))⟩)

def iteT {Γ C t e} (rC : SoundG S (.bool :: Γ) (.ty C)) (rt : SoundG S Γ (.tm t (C.inst .tt)))
    (re : SoundG S Γ (.tm e (C.inst .ff))) :
    SoundG S Γ (.eqtm (.ite C .tt t e) t (C.inst .tt)) :=
  (rt.1, fun γ =>
    let yC := rC.2 ⟨γ, .inl ⟨⟩⟩
    let ⟨xt, yt, et⟩ := rt.2 γ
    let ⟨xe, ye, ee⟩ := re.2 γ
    let et' := ttTy S yC yt et
    ⟨⟨yC, ⟨⟩, M.tyRefl _, xt, et', xe, ffTy S yC ye ee⟩, xt, yt,
      M.tyTrans (tyHom _ (secCongr (TmH.conv _ _))) (M.tyTrans (M.tySymm et') et),
      TmH.trans (S.ite_congr (M.tyRefl _) (TmH.toEq (TmH.conv _ _)) (TmH.refl _) (TmH.refl _))
        (TmH.trans (TmH.ofEq (S.ite_tt _ _ _)) (TmH.conv _ _))⟩)

def iteF {Γ C t e} (rC : SoundG S (.bool :: Γ) (.ty C)) (rt : SoundG S Γ (.tm t (C.inst .tt)))
    (re : SoundG S Γ (.tm e (C.inst .ff))) :
    SoundG S Γ (.eqtm (.ite C .ff t e) e (C.inst .ff)) :=
  (rt.1, fun γ =>
    let yC := rC.2 ⟨γ, .inl ⟨⟩⟩
    let ⟨xt, yt, et⟩ := rt.2 γ
    let ⟨xe, ye, ee⟩ := re.2 γ
    let ee' := ffTy S yC ye ee
    ⟨⟨yC, ⟨⟩, M.tyRefl _, xt, ttTy S yC yt et, xe, ee'⟩, xe, ye,
      M.tyTrans (tyHom _ (secCongr (TmH.conv _ _))) (M.tyTrans (M.tySymm ee') ee),
      TmH.trans (S.ite_congr (M.tyRefl _) (TmH.toEq (TmH.conv _ _)) (TmH.refl _) (TmH.refl _))
        (TmH.trans (TmH.ofEq (S.ite_ff _ _ _)) (TmH.conv _ _))⟩)

/-! ### Id -/

def id {Γ A a b} (rA : SoundG S Γ (.ty A)) (ra : SoundG S Γ (.tm a A)) (rb : SoundG S Γ (.tm b A)) :
    SoundG S Γ (.ty (.id A a b)) :=
  (rA.1, fun c =>
    let yA := rA.2 c
    let ⟨xa, ya, ea⟩ := ra.2 c
    let ⟨xb, yb, eb⟩ := rb.2 c
    .inl ⟨yA, xa, M.tyTrans ea (cohTy S A yA ya), xb, M.tyTrans eb (cohTy S A yA yb)⟩)

def idU {Γ A a b} (rA : SoundG S Γ (.tm A .univ)) (ra : SoundG S Γ (.tm a A))
    (rb : SoundG S Γ (.tm b A)) : SoundG S Γ (.tm (.id A a b) .univ) :=
  (rA.1, fun c =>
    let ⟨xA, yA, eA⟩ := rA.2 c
    let eA' := M.tyTrans eA (univTy S yA)
    let ⟨xa, ya, ea⟩ := ra.2 c
    let ⟨xb, yb, eb⟩ := rb.2 c
    ⟨⟨xA, eA', xa, M.tyTrans ea (cohTy S A (.inr ⟨xA, eA'⟩) ya),
      xb, M.tyTrans eb (cohTy S A (.inr ⟨xA, eA'⟩) yb)⟩, .inl ⟨⟩, M.tyRefl _⟩)

def idEq {Γ A A' a a' b b'} (rA : SoundG S Γ (.eqty A A')) (ra : SoundG S Γ (.eqtm a a' A))
    (rb : SoundG S Γ (.eqtm b b' A)) : SoundG S Γ (.eqty (.id A a b) (.id A' a' b')) :=
  (rA.1, fun c =>
    let ⟨yA, yA', eA⟩ := rA.2 c
    let ⟨xa, xa', za, ea, ha⟩ := ra.2 c
    let ⟨xb, xb', zb, eb, hb⟩ := rb.2 c
    let ea1 := M.tyTrans ea (cohTy S A yA za)
    let ea2 := M.tyTrans (M.tySymm ha.1) (M.tyTrans ea1 eA)
    let eb1 := M.tyTrans eb (cohTy S A yA zb)
    let eb2 := M.tyTrans (M.tySymm hb.1) (M.tyTrans eb1 eA)
    ⟨.inl ⟨yA, xa, ea1, xb, eb1⟩, .inl ⟨yA', xa', ea2, xb', eb2⟩,
      S.Id_congr eA (TmH.convL ea1 (TmH.convR ea2 ha)) (TmH.convL eb1 (TmH.convR eb2 hb))⟩)

def refl {Γ A a} (ra : SoundG S Γ (.tm a A)) : SoundG S Γ (.tm (.refl A a) (.id A a a)) :=
  (ra.1, fun c =>
    let ⟨xa, ya, ea⟩ := ra.2 c
    ⟨⟨ya, xa, ea⟩, .inl ⟨ya, xa, ea, xa, ea⟩, M.tyRefl _⟩)

def reflEq {Γ A A' a a'} (rA : SoundG S Γ (.eqty A A')) (ra : SoundG S Γ (.eqtm a a' A)) :
    SoundG S Γ (.eqtm (.refl A a) (.refl A' a') (.id A a a)) :=
  (rA.1, fun c =>
    let ⟨yA, yA', eA⟩ := rA.2 c
    let ⟨xa, xa', za, ea, ha⟩ := ra.2 c
    let ea1 := M.tyTrans ea (cohTy S A yA za)
    let ea2 := M.tyTrans (M.tySymm ha.1) (M.tyTrans ea1 eA)
    ⟨⟨yA, xa, ea1⟩, ⟨yA', xa', ea2⟩, .inl ⟨yA, xa, ea1, xa, ea1⟩, M.tyRefl _,
      reflCongr S eA (TmH.convL ea1 (TmH.convR ea2 ha))⟩)

def reflect {Γ A a b p} (rp : SoundG S Γ (.tm p (.id A a b))) (ra : SoundG S Γ (.tm a A))
    (rb : SoundG S Γ (.tm b A)) : SoundG S Γ (.eqtm a b A) :=
  (rp.1, fun c =>
    let ⟨xp, yp, ep⟩ := rp.2 c
    let ⟨_, xa', ea', xb', eb', ev⟩ := idView S yp
    let ⟨xa, ya, ea⟩ := ra.2 c
    let ⟨xb, _, _⟩ := rb.2 c
    ⟨xa, xb, ya, ea,
      TmH.trans (cohTm S a xa' xa) (TmH.trans (TmH.symm (TmH.conv ea' _))
        (TmH.trans (TmH.ofEq (S.reflect (M.conv (M.tyTrans ep ev) ((ITm S p _ _).tm xp))))
          (TmH.trans (TmH.conv eb' _) (cohTm S b xb xb'))))⟩)

def uip {Γ A a b p} (rp : SoundG S Γ (.tm p (.id A a b))) :
    SoundG S Γ (.eqtm p (.refl A a) (.id A a b)) :=
  (rp.1, fun c =>
    let ⟨xp, yp, ep⟩ := rp.2 c
    let ⟨yA, xa, ea, _, _, ev⟩ := idView S yp
    ⟨xp, ⟨yA, xa, ea⟩, yp, ep,
      TmH.trans (TmH.symm (TmH.conv (M.tyTrans ep ev) _)) (S.uip _)⟩)

/-! ### Σ -/

def sig {Γ A B} (rA : SoundG S Γ (.ty A)) (rB : SoundG S (A :: Γ) (.ty B)) :
    SoundG S Γ (.ty (.sig A B)) :=
  (rA.1, fun c => let a := rA.2 c; .inl ⟨a, rB.2 ⟨c, a⟩⟩)

def sigU {Γ A B} (rA : SoundG S Γ (.tm A .univ)) (rB : SoundG S (A :: Γ) (.tm B .univ)) :
    SoundG S Γ (.tm (.sig A B) .univ) :=
  (rA.1, fun c =>
    let ⟨xa, ya, ea⟩ := rA.2 c
    let eA := M.tyTrans ea (univTy S ya)
    let ⟨xb, yb, eb⟩ := rB.2 ⟨c, .inr ⟨xa, eA⟩⟩
    ⟨⟨xa, eA, xb, M.tyTrans eb (univTy S yb)⟩, .inl ⟨⟩, M.tyRefl _⟩)

def sigEq {Γ A A' B B'} (rA : SoundG S Γ (.eqty A A')) (rB : SoundG S (A :: Γ) (.eqty B B')) :
    SoundG S Γ (.eqty (.sig A B) (.sig A' B')) :=
  (rA.1, fun c =>
    let ⟨a, a', eA⟩ := rA.2 c
    let ⟨b, b'', eB⟩ := rB.2 ⟨c, a⟩
    let rb := (transport S (Respects.up (Respects.id (en S c)) (swapE eA)) B').2 b''
    ⟨.inl ⟨a, b⟩, .inl ⟨a', rb.1⟩, S.Sig_congr eA (M.tyTrans eB (swapTyEq eA rb.2))⟩)

def pair {Γ A B a b} (rB : SoundG S (A :: Γ) (.ty B)) (ra : SoundG S Γ (.tm a A))
    (rb : SoundG S Γ (.tm b (B.inst a))) : SoundG S Γ (.tm (.pair A B a b) (.sig A B)) :=
  (ra.1, fun c =>
    let ⟨xa, ya, ea⟩ := ra.2 c
    let yB := rB.2 ⟨c, ya⟩
    let ⟨xb, yb, eb⟩ := rb.2 c
    ⟨⟨ya, yB, xa, ea, xb, instTy S yB xa ea yb eb⟩, .inl ⟨ya, yB⟩, M.tyRefl _⟩)

def pairEq {Γ A A' B B' a a' b b'} (rA : SoundG S Γ (.eqty A A'))
    (rB : SoundG S (A :: Γ) (.eqty B B')) (ra : SoundG S Γ (.eqtm a a' A))
    (rb : SoundG S Γ (.eqtm b b' (B.inst a))) :
    SoundG S Γ (.eqtm (.pair A B a b) (.pair A' B' a' b') (.sig A B)) :=
  (rA.1, fun c =>
    let ⟨yA, yA', eA⟩ := rA.2 c
    let ⟨yB, yB'', eB⟩ := rB.2 ⟨c, yA⟩
    let tB := (transport S (Respects.up (Respects.id (en S c)) (swapE eA)) B').2 yB''
    let eBs := M.tyTrans eB (swapTyEq eA tB.2)
    let ⟨xa, xa', za, ea, ha⟩ := ra.2 c
    let ⟨xb, xb', zb, eb, hb⟩ := rb.2 c
    let ea1 := M.tyTrans ea (cohTy S A yA za)
    let ea2 := M.tyTrans (M.tySymm ha.1) (M.tyTrans ea1 eA)
    let ha' := TmH.convL ea1 (TmH.convR ea2 ha)
    let eb1 := instTy S yB xa ea1 zb eb
    let eb2 := M.tyTrans (M.tySymm hb.1) (M.tyTrans eb1 (appTyCongr eA eBs ha'))
    ⟨⟨yA, yB, xa, ea1, xb, eb1⟩, ⟨yA', tB.1, xa', ea2, xb', eb2⟩, .inl ⟨yA, yB⟩, M.tyRefl _,
      S.pair_congr eA eBs ha' (TmH.convL eb1 (TmH.convR eb2 hb))⟩)

def fst {Γ A B p} (rA : SoundG S Γ (.ty A)) (rB : SoundG S (A :: Γ) (.ty B))
    (rp : SoundG S Γ (.tm p (.sig A B))) : SoundG S Γ (.tm (.fst A B p) A) :=
  (rA.1, fun c =>
    let yA := rA.2 c
    let yB := rB.2 ⟨c, yA⟩
    let ⟨xp, yp, ep⟩ := rp.2 c
    ⟨⟨yA, yB, xp, M.tyTrans ep (cohTy S (.sig A B) (.inl ⟨yA, yB⟩) yp)⟩, yA, M.tyRefl _⟩)

def fstEq {Γ A A' B B' p p'} (rA : SoundG S Γ (.eqty A A')) (rB : SoundG S (A :: Γ) (.eqty B B'))
    (rp : SoundG S Γ (.eqtm p p' (.sig A B))) :
    SoundG S Γ (.eqtm (.fst A B p) (.fst A' B' p') A) :=
  (rA.1, fun c =>
    let ⟨yA, yA', eA⟩ := rA.2 c
    let ⟨yB, yB'', eB⟩ := rB.2 ⟨c, yA⟩
    let rb := (transport S (Respects.up (Respects.id (en S c)) (swapE eA)) B').2 yB''
    let eBs := M.tyTrans eB (swapTyEq eA rb.2)
    let ⟨xp, xp', zp, ep, hp⟩ := rp.2 c
    let ep1 := M.tyTrans ep (cohTy S (.sig A B) (.inl ⟨yA, yB⟩) zp)
    let ep2 := M.tyTrans (M.tySymm hp.1) (M.tyTrans ep1 (S.Sig_congr eA eBs))
    ⟨⟨yA, yB, xp, ep1⟩, ⟨yA', rb.1, xp', ep2⟩, yA, M.tyRefl _,
      S.fst_congr eA eBs (TmH.convL ep1 (TmH.convR ep2 hp))⟩)

/-- `B[fst p]`, for the interpretation of `fst A B p` that gives that of `snd A B p`. -/
def sndTy {X : C.Obj} {ρ : Env M X} {A B p : Raw} (x : (ITm S (.snd A B p) X ρ).Carrier) :
    (y : (ITy S (B.inst (.fst A B p)) X ρ).Carrier) ×
      M.TyEq ((ITm S (.snd A B p) X ρ).ty x) ((ITy S (B.inst (.fst A B p)) X ρ).ty y) :=
  let xf : (ITm S (.fst A B p) X ρ).Carrier := x
  let r := (reindexing S _ _ (Interprets.single S xf (M.tyRefl _)) B).2 x.B
  ⟨r.1, M.tyTrans (tyHom _ (secCongr (TmH.symm (TmH.conv _ _)))) (M.tySymm r.2)⟩

def snd {Γ A B p} (rA : SoundG S Γ (.ty A)) (rB : SoundG S (A :: Γ) (.ty B))
    (rp : SoundG S Γ (.tm p (.sig A B))) : SoundG S Γ (.tm (.snd A B p) (B.inst (.fst A B p))) :=
  (rA.1, fun c =>
    let yA := rA.2 c
    let yB := rB.2 ⟨c, yA⟩
    let ⟨xp, yp, ep⟩ := rp.2 c
    let x : (ITm S (.snd A B p) _ _).Carrier :=
      ⟨yA, yB, xp, M.tyTrans ep (cohTy S (.sig A B) (.inl ⟨yA, yB⟩) yp)⟩
    let y := sndTy S x
    ⟨x, y.1, y.2⟩)

def sndEq {Γ A A' B B' p p'} (rA : SoundG S Γ (.eqty A A')) (rB : SoundG S (A :: Γ) (.eqty B B'))
    (rp : SoundG S Γ (.eqtm p p' (.sig A B))) :
    SoundG S Γ (.eqtm (.snd A B p) (.snd A' B' p') (B.inst (.fst A B p))) :=
  (rA.1, fun c =>
    let ⟨yA, yA', eA⟩ := rA.2 c
    let ⟨yB, yB'', eB⟩ := rB.2 ⟨c, yA⟩
    let rb := (transport S (Respects.up (Respects.id (en S c)) (swapE eA)) B').2 yB''
    let eBs := M.tyTrans eB (swapTyEq eA rb.2)
    let ⟨xp, xp', zp, ep, hp⟩ := rp.2 c
    let ep1 := M.tyTrans ep (cohTy S (.sig A B) (.inl ⟨yA, yB⟩) zp)
    let ep2 := M.tyTrans (M.tySymm hp.1) (M.tyTrans ep1 (S.Sig_congr eA eBs))
    let x : (ITm S (.snd A B p) _ _).Carrier := ⟨yA, yB, xp, ep1⟩
    let y := sndTy S x
    ⟨x, ⟨yA', rb.1, xp', ep2⟩, y.1, y.2,
      S.snd_congr eA eBs (TmH.convL ep1 (TmH.convR ep2 hp))⟩)

def fstB {Γ A B a b} (rB : SoundG S (A :: Γ) (.ty B)) (ra : SoundG S Γ (.tm a A))
    (rb : SoundG S Γ (.tm b (B.inst a))) :
    SoundG S Γ (.eqtm (.fst A B (.pair A B a b)) a A) :=
  (ra.1, fun c =>
    let ⟨xa, ya, ea⟩ := ra.2 c
    let yB := rB.2 ⟨c, ya⟩
    let ⟨xb, yb, eb⟩ := rb.2 c
    let xp : (ITm S (.pair A B a b) _ _).Carrier := ⟨ya, yB, xa, ea, xb, instTy S yB xa ea yb eb⟩
    ⟨⟨ya, yB, xp, M.tyRefl _⟩, xa, ya, M.tyRefl _,
      TmH.trans (S.fst_congr (M.tyRefl _) (extEqRefl _ _) (TmH.conv _ _))
        (TmH.trans (TmH.ofEq (S.fstB _ _)) (TmH.conv ea _))⟩)

def sndB {Γ A B a b} (rB : SoundG S (A :: Γ) (.ty B)) (ra : SoundG S Γ (.tm a A))
    (rb : SoundG S Γ (.tm b (B.inst a))) :
    SoundG S Γ (.eqtm (.snd A B (.pair A B a b)) b (B.inst a)) :=
  (ra.1, fun c =>
    let ⟨xa, ya, ea⟩ := ra.2 c
    let yB := rB.2 ⟨c, ya⟩
    let ⟨xb, yb, eb⟩ := rb.2 c
    let eb' := instTy S yB xa ea yb eb
    let xp : (ITm S (.pair A B a b) _ _).Carrier := ⟨ya, yB, xa, ea, xb, eb'⟩
    let hf := TmH.trans (S.fst_congr (M.tyRefl _) (extEqRefl _ _) (TmH.conv _ _))
      (TmH.ofEq (S.fstB (M.conv ea ((ITm S a _ _).tm xa)) _))
    ⟨⟨ya, yB, xp, M.tyRefl _⟩, xb, yb,
      M.tyTrans (tyHom _ (secCongr hf)) (M.tyTrans (M.tySymm eb') eb),
      TmH.trans (S.snd_congr (M.tyRefl _) (extEqRefl _ _) (TmH.conv _ _))
        (TmH.trans (S.sndB _ _) (TmH.conv eb' _))⟩)

def sigEta {Γ A B p} (rA : SoundG S Γ (.ty A)) (rB : SoundG S (A :: Γ) (.ty B))
    (rp : SoundG S Γ (.tm p (.sig A B))) :
    SoundG S Γ (.eqtm (.pair A B (.fst A B p) (.snd A B p)) p (.sig A B)) :=
  (rA.1, fun c =>
    let yA := rA.2 c
    let yB := rB.2 ⟨c, yA⟩
    let ⟨xp, yp, ep⟩ := rp.2 c
    let ep' := M.tyTrans ep (cohTy S (.sig A B) (.inl ⟨yA, yB⟩) yp)
    let xq : (ITm S (.pair A B (.fst A B p) (.snd A B p)) _ _).Carrier :=
      ⟨yA, yB, ⟨yA, yB, xp, ep'⟩, M.tyRefl _, ⟨yA, yB, xp, ep'⟩,
        tyHom _ (secCongr (TmH.symm (TmH.conv _ _)))⟩
    ⟨xq, xp, .inl ⟨yA, yB⟩, M.tyRefl _,
      TmH.trans (S.pair_congr (M.tyRefl _) (extEqRefl _ _) (TmH.conv _ _) (TmH.conv _ _))
        (TmH.trans (TmH.ofEq (S.sig_eta _)) (TmH.conv ep' _))⟩)

/-! ### Prop -/

def prop : SoundG S [] (.tm .prop .univ) := (⟨⟩, fun _ => ⟨⟨⟩, .inl ⟨⟩, M.tyRefl _⟩)

def plift {Γ p} (rp : SoundG S Γ (.tm p .prop)) : SoundG S Γ (.tm (.plift p) .univ) :=
  (rp.1, fun c =>
    let ⟨xp, yp, ep⟩ := rp.2 c
    ⟨⟨xp, M.tyTrans ep (propView S yp)⟩, .inl ⟨⟩, M.tyRefl _⟩)

def all {Γ A P} (rA : SoundG S Γ (.ty A)) (rP : SoundG S (A :: Γ) (.tm P .prop)) :
    SoundG S Γ (.tm (.all A P) .prop) :=
  (rA.1, fun c =>
    let yA := rA.2 c
    let ⟨xP, yP, eP⟩ := rP.2 ⟨c, yA⟩
    ⟨⟨yA, xP, M.tyTrans eP (propView S yP)⟩, .inl ⟨⟩, M.tyRefl _⟩)

def allEq {Γ A A' P P'} (rA : SoundG S Γ (.eqty A A')) (rP : SoundG S (A :: Γ) (.eqtm P P' .prop)) :
    SoundG S Γ (.eqtm (.all A P) (.all A' P') .prop) :=
  (rA.1, fun c =>
    let ⟨yA, yA', eA⟩ := rA.2 c
    let ⟨xP, eP, xP', eP', hP, _⟩ := allEqData S yA yA' eA (rP.2 ⟨c, yA⟩)
    ⟨⟨yA, xP, eP⟩, ⟨yA', xP', eP'⟩, .inl ⟨⟩, M.tyRefl _, TmH.ofEq (S.all_congr eA hP)⟩)

def allI {Γ A P t} (rA : SoundG S Γ (.ty A)) (rP : SoundG S (A :: Γ) (.tm P .prop))
    (rt : SoundG S (A :: Γ) (.tm t (.plift P))) :
    SoundG S Γ (.tm (.allI A P t) (.plift (.all A P))) :=
  (rA.1, fun c =>
    let yA := rA.2 c
    let ⟨xP, yP, eP⟩ := rP.2 ⟨c, yA⟩
    let eP' := M.tyTrans eP (propView S yP)
    let ⟨xt, yt, et⟩ := rt.2 ⟨c, yA⟩
    let xall : (ITm S (.all A P) _ _).Carrier := ⟨yA, xP, eP'⟩
    ⟨⟨yA, xP, eP', xt, M.tyTrans et (pliftView S yt xP eP')⟩, pliftOf S xall (M.tyRefl _),
      M.tySymm (pliftEl S _ _ _)⟩)

def allIEq {Γ A A' P P' t t'} (rA : SoundG S Γ (.eqty A A'))
    (rP : SoundG S (A :: Γ) (.eqtm P P' .prop)) (rt : SoundG S (A :: Γ) (.eqtm t t' (.plift P))) :
    SoundG S Γ (.eqtm (.allI A P t) (.allI A' P' t') (.plift (.all A P))) :=
  (rA.1, fun c =>
    let ⟨yA, yA', eA⟩ := rA.2 c
    let ⟨xP, eP, xP', eP', hP, hP'⟩ := allEqData S yA yA' eA (rP.2 ⟨c, yA⟩)
    let ⟨xt, xt'', zt, et, ht⟩ := rt.2 ⟨c, yA⟩
    let et1 := M.tyTrans et (pliftView S zt xP eP)
    let tt := (transport S (Respects.up (Respects.id (en S c)) (swapE eA)) t').1 xt''
    let et2 := M.tyTrans tt.2.1 (M.tyTrans (tySub (M.tyTrans (M.tySymm ht.1) et1) _)
      (M.tySymm (elPliftStep S _ hP')))
    let xall : (ITm S (.all A P) _ _).Carrier := ⟨yA, xP, eP⟩
    ⟨⟨yA, xP, eP, xt, et1⟩, ⟨yA', xP', eP', tt.1, et2⟩, pliftOf S xall (M.tyRefl _),
      M.tySymm (pliftEl S _ _ _),
      prfH S (S.El_congr (S.plift_congr (S.all_congr eA hP))) (M.tyRefl _) _ _⟩)

def allE {Γ A P h a} (rP : SoundG S (A :: Γ) (.tm P .prop))
    (rh : SoundG S Γ (.tm h (.plift (.all A P)))) (ra : SoundG S Γ (.tm a A)) :
    SoundG S Γ (.tm (.allE A P h a) (.plift (P.inst a))) :=
  (ra.1, fun c =>
    let ⟨xa, ya, ea⟩ := ra.2 c
    let ⟨xP, yP, eP⟩ := rP.2 ⟨c, ya⟩
    let eP' := M.tyTrans eP (propView S yP)
    let xall : (ITm S (.all A P) _ _).Carrier := ⟨ya, xP, eP'⟩
    let ⟨xh, yh, eh⟩ := rh.2 c
    let eh' := M.tyTrans eh (M.tyTrans (pliftView S yh xall (M.tyRefl _))
      (S.El_congr (S.plift_congr (TmH.toEq (TmH.conv _ _)))))
    let rPa := (reindexing S _ _ (Interprets.single S xa ea) P).1 xP
    let ePa := M.tyTrans rPa.2.1 (M.tyTrans (tySub eP' _) (S.PropT_sub _))
    ⟨⟨ya, xP, eP', xh, eh', xa, ea⟩, pliftOf S rPa.1 ePa,
      M.tyTrans (M.tySymm (elPliftStep S _ (TmH.convSub ePa eP' rPa.2))) (M.tySymm (elConv S _))⟩)

def allEEq {Γ A A' P P' h h' a a'} (rA : SoundG S Γ (.eqty A A'))
    (rP : SoundG S (A :: Γ) (.eqtm P P' .prop)) (rh : SoundG S Γ (.eqtm h h' (.plift (.all A P))))
    (ra : SoundG S Γ (.eqtm a a' A)) :
    SoundG S Γ (.eqtm (.allE A P h a) (.allE A' P' h' a') (.plift (P.inst a))) :=
  (rA.1, fun c =>
    let ⟨yA, yA', eA⟩ := rA.2 c
    let ⟨xP, eP, xP', eP', hP, _⟩ := allEqData S yA yA' eA (rP.2 ⟨c, yA⟩)
    let xall : (ITm S (.all A P) _ _).Carrier := ⟨yA, xP, eP⟩
    let ⟨xh, xh', zh, eh, hh⟩ := rh.2 c
    let eh1 := M.tyTrans eh (M.tyTrans (pliftView S zh xall (M.tyRefl _))
      (S.El_congr (S.plift_congr (TmH.toEq (TmH.conv _ _)))))
    let eh2 := M.tyTrans (M.tySymm hh.1)
      (M.tyTrans eh1 (S.El_congr (S.plift_congr (S.all_congr eA hP))))
    let ⟨xa, xa', za, ea, ha⟩ := ra.2 c
    let ea1 := M.tyTrans ea (cohTy S A yA za)
    let ea2 := M.tyTrans (M.tySymm ha.1) (M.tyTrans ea1 eA)
    let rPa := (reindexing S _ _ (Interprets.single S xa ea1) P).1 xP
    let ePa := M.tyTrans rPa.2.1 (M.tyTrans (tySub eP _) (S.PropT_sub _))
    ⟨⟨yA, xP, eP, xh, eh1, xa, ea1⟩, ⟨yA', xP', eP', xh', eh2, xa', ea2⟩, pliftOf S rPa.1 ePa,
      M.tyTrans (M.tySymm (elPliftStep S _ (TmH.convSub ePa eP rPa.2))) (M.tySymm (elConv S _)),
      prfH S (appTyCongr eA (elPliftStep S _ hP) (TmH.convL ea1 (TmH.convR ea2 ha)))
        (elPliftSub S _ _) _ _⟩)

def irr {Γ p s t} (rp : SoundG S Γ (.tm p .prop)) (rs : SoundG S Γ (.tm s (.plift p)))
    (rt : SoundG S Γ (.tm t (.plift p))) : SoundG S Γ (.eqtm s t (.plift p)) :=
  (rp.1, fun c =>
    let ⟨xp, yp, ep⟩ := rp.2 c
    let ep' := M.tyTrans ep (propView S yp)
    let ⟨xs, ys, es⟩ := rs.2 c
    let ⟨xt, yt, et⟩ := rt.2 c
    let et' := M.tyTrans et (pliftView S yt xp ep')
    ⟨xs, xt, ys, es,
      prfH S (M.tyTrans (M.tyTrans es (pliftView S ys xp ep')) (M.tySymm et')) et' _ _⟩)

def exf {Γ h} (rh : SoundG S Γ (.tm h (.plift Raw.bot))) : SoundG S Γ (.tm (.exf h) .empty) :=
  (rh.1, fun c =>
    let ⟨xh, yh, eh⟩ := rh.2 c
    ⟨⟨xh, M.tyTrans eh (botView S yh)⟩, .inl ⟨⟩, M.tyRefl _⟩)

/-! ### W -/

def W {Γ A B} (rA : SoundG S Γ (.ty A)) (rB : SoundG S (A :: Γ) (.ty B)) :
    SoundG S Γ (.ty (.W A B)) :=
  (rA.1, fun c => let a := rA.2 c; .inl ⟨a, rB.2 ⟨c, a⟩⟩)

def WU {Γ A B} (rA : SoundG S Γ (.tm A .univ)) (rB : SoundG S (A :: Γ) (.tm B .univ)) :
    SoundG S Γ (.tm (.W A B) .univ) :=
  (rA.1, fun c =>
    let ⟨xa, ya, ea⟩ := rA.2 c
    let eA := M.tyTrans ea (univTy S ya)
    let ⟨xb, yb, eb⟩ := rB.2 ⟨c, .inr ⟨xa, eA⟩⟩
    ⟨⟨xa, eA, xb, M.tyTrans eb (univTy S yb)⟩, .inl ⟨⟩, M.tyRefl _⟩)

def WEq {Γ A A' B B'} (rA : SoundG S Γ (.eqty A A')) (rB : SoundG S (A :: Γ) (.eqty B B')) :
    SoundG S Γ (.eqty (.W A B) (.W A' B')) :=
  (rA.1, fun c =>
    let ⟨a, a', eA⟩ := rA.2 c
    let ⟨b, b'', eB⟩ := rB.2 ⟨c, a⟩
    let rb := (transport S (Respects.up (Respects.id (en S c)) (swapE eA)) B').2 b''
    ⟨.inl ⟨a, b⟩, .inl ⟨a', rb.1⟩, S.W_congr eA (M.tyTrans eB (swapTyEq eA rb.2))⟩)

def sup {Γ A B a f} (rB : SoundG S (A :: Γ) (.ty B)) (ra : SoundG S Γ (.tm a A))
    (rf : SoundG S Γ (.tm f (.pi (B.inst a) (Raw.W A B).wk))) :
    SoundG S Γ (.tm (.sup A B a f) (.W A B)) :=
  (ra.1, fun c =>
    let ⟨xa, ya, ea⟩ := ra.2 c
    let yB := rB.2 ⟨c, ya⟩
    let ⟨xf, yf, ef⟩ := rf.2 c
    ⟨⟨ya, yB, xa, ea, xf, supFunTy S ya yB xa ea yf ef⟩, .inl ⟨ya, yB⟩, M.tyRefl _⟩)

def supEq {Γ A A' B B' a a' f f'} (rA : SoundG S Γ (.eqty A A'))
    (rB : SoundG S (A :: Γ) (.eqty B B')) (ra : SoundG S Γ (.eqtm a a' A))
    (rf : SoundG S Γ (.eqtm f f' (.pi (B.inst a) (Raw.W A B).wk))) :
    SoundG S Γ (.eqtm (.sup A B a f) (.sup A' B' a' f') (.W A B)) :=
  (rA.1, fun c =>
    let ⟨yA, yA', eA⟩ := rA.2 c
    let ⟨yB, yB'', eB⟩ := rB.2 ⟨c, yA⟩
    let tB := (transport S (Respects.up (Respects.id (en S c)) (swapE eA)) B').2 yB''
    let eBs := M.tyTrans eB (swapTyEq eA tB.2)
    let ⟨xa, xa', za, ea, ha⟩ := ra.2 c
    let ea1 := M.tyTrans ea (cohTy S A yA za)
    let ea2 := M.tyTrans (M.tySymm ha.1) (M.tyTrans ea1 eA)
    let ha' := TmH.convL ea1 (TmH.convR ea2 ha)
    let ⟨xf, xf', zf, ef, hf⟩ := rf.2 c
    let ef1 := supFunTy S yA yB xa ea1 zf ef
    let ef2 := M.tyTrans (M.tySymm hf.1)
      (M.tyTrans ef1 (S.piCst_congr (appTyCongr eA eBs ha') (S.W_congr eA eBs)))
    ⟨⟨yA, yB, xa, ea1, xf, ef1⟩, ⟨yA', tB.1, xa', ea2, xf', ef2⟩, .inl ⟨yA, yB⟩, M.tyRefl _,
      S.sup_congr eA eBs ha' (TmH.convL ef1 (TmH.convR ef2 hf))⟩)

end Sound

end TTinZFC
