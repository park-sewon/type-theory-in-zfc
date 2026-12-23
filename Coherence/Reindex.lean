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

/-! ## Laws of the formers along a morphism -/

section
variable {X Y : C.Obj} (S : TTModel M)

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

/-- Σ along `σ`. -/
def sigTyStep (σ : C.Hom Y X) {A : M.Ty X} {B : M.Ty (M.ext X A)} {A' : M.Ty Y}
    {B' : M.Ty (M.ext Y A')} (eA : M.TyEq A' (M.subTy A σ))
    (eB : M.TyEq B' (M.subTy B (liftE σ eA))) :
    M.TyEq (S.Sig A' B') (M.subTy (S.Sig A B) σ) :=
  M.tyTrans (S.Sig_congr eA (codStep σ eA eB)) (M.tySymm (S.Sig_sub A B σ))

/-- Pairs along `σ`. -/
def pairStep (σ : C.Hom Y X) {A : M.Ty X} {B : M.Ty (M.ext X A)} {A' : M.Ty Y}
    {B' : M.Ty (M.ext Y A')} (eA : M.TyEq A' (M.subTy A σ))
    (eB : M.TyEq B' (M.subTy B (liftE σ eA))) {a : M.Tm X A} {b : M.Tm X (M.subTy B (sec M a))}
    {a' : M.Tm Y A'} {b' : M.Tm Y (M.subTy B' (sec M a'))} (ha : TmH M a' (M.subTm a σ))
    (hb : TmH M b' (M.subTm b σ)) : TmH M (S.pair a' b') (M.subTm (S.pair a b) σ) :=
  let eB' := codStep σ eA eB
  let ha' : TmH M a' (M.conv eA a') := TmH.symm (TmH.conv eA a')
  TmH.trans (S.pair_congr eA eB' ha' (TmH.symm (TmH.conv (appTyCongr eA eB' ha') b')))
    (S.pair_sub σ (TmH.trans (TmH.conv _ _) ha) (TmH.trans (TmH.conv _ _) hb))

/-- First projections along `σ`. -/
def fstStep (σ : C.Hom Y X) {A : M.Ty X} {B : M.Ty (M.ext X A)} {A' : M.Ty Y}
    {B' : M.Ty (M.ext Y A')} (eA : M.TyEq A' (M.subTy A σ))
    (eB : M.TyEq B' (M.subTy B (liftE σ eA))) {p : M.Tm X (S.Sig A B)} {p' : M.Tm Y (S.Sig A' B')}
    (hp : TmH M p' (M.subTm p σ)) : TmH M (S.fst p') (M.subTm (S.fst p) σ) :=
  TmH.trans (S.fst_congr eA (codStep σ eA eB) (TmH.convR (S.Sig_sub A B σ) hp))
    (TmH.symm (S.fst_sub p σ))

/-- Second projections along `σ`. -/
def sndStep (σ : C.Hom Y X) {A : M.Ty X} {B : M.Ty (M.ext X A)} {A' : M.Ty Y}
    {B' : M.Ty (M.ext Y A')} (eA : M.TyEq A' (M.subTy A σ))
    (eB : M.TyEq B' (M.subTy B (liftE σ eA))) {p : M.Tm X (S.Sig A B)} {p' : M.Tm Y (S.Sig A' B')}
    (hp : TmH M p' (M.subTm p σ)) : TmH M (S.snd p') (M.subTm (S.snd p) σ) :=
  TmH.trans (S.snd_congr eA (codStep σ eA eB) (TmH.convR (S.Sig_sub A B σ) hp))
    (TmH.symm (S.snd_sub p σ))

/-- The code `σ` along `σ`. -/
def sigCodeStep (σ : C.Hom Y X) {a : M.Tm X (S.U X)} {b : M.Tm (M.ext X (S.El a)) (S.U _)}
    {a' : M.Tm Y (S.U Y)} {b' : M.Tm (M.ext Y (S.El a')) (S.U _)} (ha : TmH M a' (M.subTm a σ))
    (E : M.TyEq (S.El a') (M.subTy (S.El a) σ)) (hb : TmH M b' (M.subTm b (liftE σ E))) :
    TmH M (S.sig a' b') (M.subTm (S.sig a b) σ) :=
  let e := TmH.toEq (TmH.convR (S.U_sub σ) ha)
  TmH.trans
    (TmH.ofEq (S.sig_congr e (TmH.trans hb
      (TmH.trans (TmH.subHom b (liftE_lift2 σ E (M.tySymm (S.El_sub a σ)) (S.El_congr e)))
        (TmH.trans (TmH.subComp b _ _) (TmH.sub (TmH.symm (TmH.conv _ _)) _))))))
    (TmH.symm (S.sig_sub a b σ))

/-- The code `W` along `σ`. -/
def wCodeStep (σ : C.Hom Y X) {a : M.Tm X (S.U X)} {b : M.Tm (M.ext X (S.El a)) (S.U _)}
    {a' : M.Tm Y (S.U Y)} {b' : M.Tm (M.ext Y (S.El a')) (S.U _)} (ha : TmH M a' (M.subTm a σ))
    (E : M.TyEq (S.El a') (M.subTy (S.El a) σ)) (hb : TmH M b' (M.subTm b (liftE σ E))) :
    TmH M (S.wU a' b') (M.subTm (S.wU a b) σ) :=
  let e := TmH.toEq (TmH.convR (S.U_sub σ) ha)
  TmH.trans
    (TmH.ofEq (S.wU_congr e (TmH.trans hb
      (TmH.trans (TmH.subHom b (liftE_lift2 σ E (M.tySymm (S.El_sub a σ)) (S.El_congr e)))
        (TmH.trans (TmH.subComp b _ _) (TmH.sub (TmH.symm (TmH.conv _ _)) _))))))
    (TmH.symm (S.wU_sub a b σ))

/-- The type `B[a] → W A B` of `f` in `sup a f`, along `σ`. -/
def supFunStep (σ : C.Hom Y X) {A : M.Ty X} {B : M.Ty (M.ext X A)} {A' : M.Ty Y}
    {B' : M.Ty (M.ext Y A')} (eA : M.TyEq A' (M.subTy A σ))
    (eB : M.TyEq B' (M.subTy B (liftE σ eA))) {a : M.Tm X A} {a' : M.Tm Y A'}
    (ha : TmH M a' (M.subTm a σ)) :
    M.TyEq (S.Pi (M.subTy B' (sec M a')) (M.subTy (S.W A' B') (M.p _)))
      (M.subTy (S.Pi (M.subTy B (sec M a)) (M.subTy (S.W A B) (M.p _))) σ) :=
  let eD := M.tySymm (secStepTy σ eA eB ha)
  S.Pi_subE σ eD (M.tyTrans (subSubR (S.W_subE σ eA eB) _)
    (M.tyTrans (tyHom _ (C.symm (liftE_p σ eD))) (M.tySymm (subSub _ _ _))))

/-- `abort` along `σ`. -/
def abortStep (σ : C.Hom Y X) {T : M.Ty X} {T' : M.Ty Y} (eT : M.TyEq T' (M.subTy T σ))
    {t : M.Tm X (S.Empty X)} {t' : M.Tm Y (S.Empty Y)} (ht : TmH M t' (M.subTm t σ)) :
    TmH M (S.abort T' t') (M.subTm (S.abort T t) σ) :=
  TmH.trans (S.abort_congr eT (TmH.toEq (TmH.convR (S.Empty_sub σ) ht)))
    (TmH.symm (S.abort_sub T t σ))

/-- `⋆` along `σ`, by η. -/
def starStep (σ : C.Hom Y X) : TmH M (S.star Y) (M.subTm (S.star X) σ) :=
  TmH.symm (TmH.trans (TmH.symm (TmH.conv (S.Unit_sub σ) _)) (TmH.ofEq (S.unit_eta _)))

/-- `ite` along `σ`. -/
def iteStep (σ : C.Hom Y X) {T : M.Ty (M.ext X (S.Bool X))} {T' : M.Ty (M.ext Y (S.Bool Y))}
    (eT : M.TyEq T' (M.subTy T (liftE σ (M.tySymm (S.Bool_sub σ))))) {c : M.Tm X (S.Bool X)}
    {c' : M.Tm Y (S.Bool Y)} {t : M.Tm X (M.subTy T (sec M (S.tt X)))}
    {t' : M.Tm Y (M.subTy T' (sec M (S.tt Y)))} {e : M.Tm X (M.subTy T (sec M (S.ff X)))}
    {e' : M.Tm Y (M.subTy T' (sec M (S.ff Y)))} (hc : TmH M c' (M.subTm c σ))
    (ht : TmH M t' (M.subTm t σ)) (he : TmH M e' (M.subTm e σ)) :
    TmH M (S.ite T' c' t' e') (M.subTm (S.ite T c t e) σ) :=
  TmH.trans
    (S.ite_congr eT (M.tmRefl c') (TmH.symm (TmH.conv (tySub eT _) t'))
      (TmH.symm (TmH.conv (tySub eT _) e')))
    (S.ite_sub σ hc (TmH.trans (TmH.conv _ _) ht) (TmH.trans (TmH.conv _ _) he))

/-- `refl` respects equality, by uniqueness. -/
def reflCongr {Z : C.Obj} {A A' : M.Ty Z} {a : M.Tm Z A} {a' : M.Tm Z A'} (eA : M.TyEq A A')
    (ha : TmH M a a') : TmH M (S.refl a) (S.refl a') :=
  TmH.trans (TmH.symm (TmH.conv (S.Id_congr eA ha ha) _)) (S.uip _)

/-- `Id` along `σ`. -/
def idTyStep (σ : C.Hom Y X) {A : M.Ty X} {A' : M.Ty Y} (eA : M.TyEq A' (M.subTy A σ))
    {a b : M.Tm X A} {a' b' : M.Tm Y A'} (ha : TmH M a' (M.subTm a σ))
    (hb : TmH M b' (M.subTm b σ)) : M.TyEq (S.Id a' b') (M.subTy (S.Id a b) σ) :=
  M.tyTrans (S.Id_congr eA ha hb) (M.tySymm (S.Id_sub a b σ))

/-- `refl` along `σ`. -/
def reflStep (σ : C.Hom Y X) {A : M.Ty X} {A' : M.Ty Y} (eA : M.TyEq A' (M.subTy A σ))
    {a : M.Tm X A} {a' : M.Tm Y A'} (ha : TmH M a' (M.subTm a σ)) :
    TmH M (S.refl a') (M.subTm (S.refl a) σ) :=
  TmH.trans (reflCongr S eA ha) (TmH.symm (TmH.trans (TmH.symm (TmH.conv (S.Id_sub a a σ) _)) (S.uip _)))

/-- The code `Id` along `σ`. -/
def idCodeStep (σ : C.Hom Y X) {A : M.Tm X (S.U X)} {A' : M.Tm Y (S.U Y)}
    {a b : M.Tm X (S.El A)} {a' b' : M.Tm Y (S.El A')} (hA : TmH M A' (M.subTm A σ))
    (ha : TmH M a' (M.subTm a σ)) (hb : TmH M b' (M.subTm b σ)) :
    TmH M (S.idU A' a' b') (M.subTm (S.idU A a b) σ) :=
  TmH.trans (TmH.ofEq (S.idU_congr (TmH.toEq (TmH.convR (S.U_sub σ) hA)) (TmH.convR _ ha)
      (TmH.convR _ hb)))
    (TmH.symm (S.idU_sub A a b σ))

/-- `PLift` along `σ`. -/
def pliftStep (σ : C.Hom Y X) {P : M.Tm X (S.PropT X)} {P' : M.Tm Y (S.PropT Y)}
    (hP : TmH M P' (M.subTm P σ)) : TmH M (S.PLift P') (M.subTm (S.PLift P) σ) :=
  TmH.trans (TmH.ofEq (S.plift_congr (TmH.toEq (TmH.convR (S.PropT_sub σ) hP))))
    (TmH.symm (S.plift_sub P σ))

/-- The type of proofs of `P`, along `σ`. -/
def elPliftStep (σ : C.Hom Y X) {P : M.Tm X (S.PropT X)} {P' : M.Tm Y (S.PropT Y)}
    (hP : TmH M P' (M.subTm P σ)) : M.TyEq (S.El (S.PLift P')) (M.subTy (S.El (S.PLift P)) σ) :=
  elSub S σ (pliftStep S σ hP)

/-- `(El (PLift P))[σ] = El (PLift P[σ])`. -/
def elPliftSub (P : M.Tm X (S.PropT X)) (σ : C.Hom Y X) :
    M.TyEq (M.subTy (S.El (S.PLift P)) σ) (S.El (S.PLift (M.conv (S.PropT_sub σ) (M.subTm P σ)))) :=
  M.tySymm (elPliftStep S σ (TmH.conv _ _))

/-- `∀` along `σ`. -/
def allStep (σ : C.Hom Y X) {A : M.Ty X} {A' : M.Ty Y} (eA : M.TyEq A' (M.subTy A σ))
    {P : M.Tm (M.ext X A) (S.PropT _)} {P' : M.Tm (M.ext Y A') (S.PropT _)}
    (hP : TmH M P' (M.subTm P (liftE σ eA))) : TmH M (S.all A' P') (M.subTm (S.all A P) σ) :=
  TmH.trans
    (TmH.ofEq (S.all_congr eA (TmH.trans hP (TmH.trans (TmH.subHom P (liftE_lift σ eA))
      (TmH.trans (TmH.subComp P _ _) (TmH.sub (TmH.symm (TmH.conv _ _)) _))))))
    (TmH.symm (S.all_sub A P σ))

/-- `⊥` along `σ`. -/
def botStep (σ : C.Hom Y X) : TmH M (botP S (X := Y)) (M.subTm (botP S (X := X)) σ) :=
  allStep S σ (M.tySymm (S.PropT_sub σ))
    (TmH.trans (TmH.conv _ _) (TmH.trans (TmH.symm (liftE_q σ _)) (TmH.sub (TmH.symm (TmH.conv _ _)) _)))

/-- Two proofs of equal propositions are equal. -/
def prfH {Z : C.Obj} {T T' : M.Ty Z} {P : M.Tm Z (S.PropT Z)} (e : M.TyEq T T')
    (e' : M.TyEq T' (S.El (S.PLift P))) (s : M.Tm Z T) (s' : M.Tm Z T') : TmH M s s' :=
  TmH.trans (TmH.symm (TmH.conv (M.tyTrans e e') s))
    (TmH.trans (TmH.ofEq (S.irr _ _)) (TmH.conv e' s'))

/-- Proofs along `σ`: a proof over `Y` is equal to every proof over `X`, reindexed, if their types
are equal. -/
def prfStep (σ : C.Hom Y X) {T : M.Ty X} {T' : M.Ty Y} (eT : M.TyEq T' (M.subTy T σ))
    {P : M.Tm Y (S.PropT Y)} (e' : M.TyEq T' (S.El (S.PLift P))) (s : M.Tm X T) (s' : M.Tm Y T') :
    TmH M s' (M.subTm s σ) :=
  prfH S eT (M.tyTrans (M.tySymm eT) e') s' (M.subTm s σ)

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

/-- The recursion on `W` along `σ`, from the reindexing of its parts. -/
def wrecR (σ : C.Hom Y X) {FA : TyFam M X} {FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a))}
    {FC : (a : FA.Carrier) → (b : (FB a).Carrier) → TyFam M (M.ext X (S.W (FA.ty a) ((FB a).ty b)))}
    {Fd : (a : FA.Carrier) → (b : (FB a).Carrier) → (c : (FC a b).Carrier) →
      TmFam M (S.stepObj (FA.ty a) ((FB a).ty b) ((FC a b).ty c))}
    {Fw : TmFam M X} {GA : TyFam M Y} {GB : (a : GA.Carrier) → TyFam M (M.ext Y (GA.ty a))}
    {GC : (a : GA.Carrier) → (b : (GB a).Carrier) → TyFam M (M.ext Y (S.W (GA.ty a) ((GB a).ty b)))}
    {Gd : (a : GA.Carrier) → (b : (GB a).Carrier) → (c : (GC a b).Carrier) →
      TmFam M (S.stepObj (GA.ty a) ((GB a).ty b) ((GC a b).ty c))}
    {Gw : TmFam M Y} (rA : RTy σ FA GA)
    (rB : (a : FA.Carrier) → (a' : GA.Carrier) → (e : M.TyEq (GA.ty a') (M.subTy (FA.ty a) σ)) →
      RTy (liftE σ e) (FB a) (GB a'))
    (rC : (a : FA.Carrier) → (b : (FB a).Carrier) → (a' : GA.Carrier) → (b' : (GB a').Carrier) →
      (e : M.TyEq (S.W (GA.ty a') ((GB a').ty b')) (M.subTy (S.W (FA.ty a) ((FB a).ty b)) σ)) →
      RTy (liftE σ e) (FC a b) (GC a' b'))
    (rd : (a : FA.Carrier) → (b : (FB a).Carrier) → (c : (FC a b).Carrier) → (a' : GA.Carrier) →
      (b' : (GB a').Carrier) → (c' : (GC a' b').Carrier) →
      (eA : M.TyEq (GA.ty a') (M.subTy (FA.ty a) σ)) →
      (eF : M.TyEq (S.stepF (GA.ty a') ((GB a').ty b'))
        (M.subTy (S.stepF (FA.ty a) ((FB a).ty b)) (liftE σ eA))) →
      (eH : M.TyEq (S.stepH (GA.ty a') ((GB a').ty b') ((GC a' b').ty c'))
        (M.subTy (S.stepH (FA.ty a) ((FB a).ty b) ((FC a b).ty c)) (S.liftF σ eA eF))) →
      RTm (liftE (S.liftF σ eA eF) eH) (Fd a b c) (Gd a' b' c'))
    (rw : RTm σ Fw Gw) : RTm σ (wrecFam S FA FB FC Fd Fw) (wrecFam S GA GB GC Gd Gw) := fun x =>
  let a := rA x.A
  let b := rB x.A a.1 a.2 x.B
  let eW := S.W_subE σ a.2 b.2
  let c := rC x.A x.B a.1 b.1 eW x.C
  let eF := S.stepF_sub σ a.2 b.2 eW
  let eH := S.stepH_sub σ a.2 b.2 eW eF _ c.2
  let d := rd x.A x.B x.C a.1 b.1 c.1 a.2 eF eH x.d
  let ed := M.tyTrans d.2.1 (M.tyTrans (tySub x.ed _)
    (M.tyTrans (subSubHom _ _ _ (S.supH_nat σ a.2 b.2 eW eF _ eH))
      (M.tySymm (M.tyTrans (tySub c.2 _) (subSub _ _ _)))))
  let w := rw x.w
  let ew := M.tyTrans w.2.1 (M.tyTrans (tySub x.ew σ) (M.tySymm eW))
  ⟨⟨a.1, b.1, c.1, d.1, ed, w.1, ew⟩,
    S.wrec_sub σ a.2 b.2 eW c.2 eF eH (TmH.convSub ed x.ed d.2) (TmH.convSub ew x.ew w.2)⟩

end

variable (S : TTModel M)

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
  | .empty, _, _, σ, _, _, _, _ =>
    (fun _ => ⟨⟨⟩, TmH.symm (S.emptyU_sub σ)⟩, fun _ => ⟨.inl ⟨⟩, M.tySymm (S.Empty_sub σ)⟩)
  | .abort C t, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rC := RTy.full S σ (reindexK K C σ s ρ ρ' h).1 (reindexK K C σ s ρ ρ' h).2 x.C
      let rt := (reindexK K t σ s ρ ρ' h).1 x.t
      let et := M.tyTrans rt.2.1 (M.tyTrans (tySub x.et σ) (S.Empty_sub σ))
      ⟨⟨rC.1, rt.1, et⟩, abortStep S σ rC.2 (TmH.convSub et x.et rt.2)⟩,
     fun x => x.elim)
  | .unit, _, _, σ, _, _, _, _ =>
    (fun _ => ⟨⟨⟩, TmH.symm (S.unitU_sub σ)⟩, fun _ => ⟨.inl ⟨⟩, M.tySymm (S.Unit_sub σ)⟩)
  | .star, _, _, σ, _, _, _, _ => (fun _ => ⟨⟨⟩, starStep S σ⟩, fun x => x.elim)
  | .bool, _, _, σ, _, _, _, _ =>
    (fun _ => ⟨⟨⟩, TmH.symm (S.boolU_sub σ)⟩, fun _ => ⟨.inl ⟨⟩, M.tySymm (S.Bool_sub σ)⟩)
  | .tt, _, _, σ, _, _, _, _ => (fun _ => ⟨⟨⟩, TmH.symm (S.tt_sub σ)⟩, fun x => x.elim)
  | .ff, _, _, σ, _, _, _, _ => (fun _ => ⟨⟨⟩, TmH.symm (S.ff_sub σ)⟩, fun x => x.elim)
  | .ite C c t e, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let E := M.tySymm (S.Bool_sub σ)
      let h' := K.up h E
      let rC := RTy.full S _ (reindexK K C _ _ _ _ h').1 (reindexK K C _ _ _ _ h').2 x.C
      let rc := (reindexK K c σ s ρ ρ' h).1 x.c
      let rt := (reindexK K t σ s ρ ρ' h).1 x.t
      let re := (reindexK K e σ s ρ ρ' h).1 x.e
      let ec := M.tyTrans rc.2.1 (M.tyTrans (tySub x.ec σ) (S.Bool_sub σ))
      let et := M.tyTrans rt.2.1
        (M.tyTrans (tySub x.et σ) (secStepTy σ E rC.2 (TmH.symm (S.tt_sub σ))))
      let ee := M.tyTrans re.2.1
        (M.tyTrans (tySub x.ee σ) (secStepTy σ E rC.2 (TmH.symm (S.ff_sub σ))))
      ⟨⟨rC.1, rc.1, ec, rt.1, et, re.1, ee⟩,
        iteStep S σ rC.2 (TmH.convSub ec x.ec rc.2) (TmH.convSub et x.et rt.2)
          (TmH.convSub ee x.ee re.2)⟩,
     fun x => x.elim)
  | .id A a b, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rA := (reindexK K A σ s ρ ρ' h).1 x.A
      let eA := M.tyTrans rA.2.1 (M.tyTrans (tySub x.eA σ) (S.U_sub σ))
      let hA := TmH.convSub eA x.eA rA.2
      let E := elSub S σ hA
      let ra := (reindexK K a σ s ρ ρ' h).1 x.a
      let rb := (reindexK K b σ s ρ ρ' h).1 x.b
      let ea := M.tyTrans ra.2.1 (M.tyTrans (tySub x.ea σ) (M.tySymm E))
      let eb := M.tyTrans rb.2.1 (M.tyTrans (tySub x.eb σ) (M.tySymm E))
      ⟨⟨rA.1, eA, ra.1, ea, rb.1, eb⟩,
        idCodeStep S σ hA (TmH.convSub ea x.ea ra.2) (TmH.convSub eb x.eb rb.2)⟩,
     fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.A
      let ra := (reindexK K a σ s ρ ρ' h).1 x.a
      let rb := (reindexK K b σ s ρ ρ' h).1 x.b
      let ea := M.tyTrans ra.2.1 (M.tyTrans (tySub x.ea σ) (M.tySymm rA.2))
      let eb := M.tyTrans rb.2.1 (M.tyTrans (tySub x.eb σ) (M.tySymm rA.2))
      ⟨.inl ⟨rA.1, ra.1, ea, rb.1, eb⟩,
        idTyStep S σ rA.2 (TmH.convSub ea x.ea ra.2) (TmH.convSub eb x.eb rb.2)⟩)
  | .refl A a, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.A
      let ra := (reindexK K a σ s ρ ρ' h).1 x.a
      let ea := M.tyTrans ra.2.1 (M.tyTrans (tySub x.ea σ) (M.tySymm rA.2))
      ⟨⟨rA.1, ra.1, ea⟩, reflStep S σ rA.2 (TmH.convSub ea x.ea ra.2)⟩,
     fun x => x.elim)
  | .sig A B, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let ra := (reindexK K A σ s ρ ρ' h).1 x.a
      let ea := M.tyTrans ra.2.1 (M.tyTrans (tySub x.ea σ) (S.U_sub σ))
      let ha := TmH.convSub ea x.ea ra.2
      let E := elSub S σ ha
      let rb := (reindexK K B _ _ _ _ (K.up h E)).1 x.b
      let eb := M.tyTrans rb.2.1 (M.tyTrans (tySub x.eb _) (S.U_sub _))
      ⟨⟨ra.1, ea, rb.1, eb⟩, sigCodeStep S σ ha E (TmH.convSub eb x.eb rb.2)⟩,
     fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.a
      let h' := K.up h rA.2
      let rB := RTy.full S _ (reindexK K B _ _ _ _ h').1 (reindexK K B _ _ _ _ h').2 x.b
      ⟨.inl ⟨rA.1, rB.1⟩, sigTyStep S σ rA.2 rB.2⟩)
  | .pair A B a b, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.A
      let h' := K.up h rA.2
      let rB := RTy.full S _ (reindexK K B _ _ _ _ h').1 (reindexK K B _ _ _ _ h').2 x.B
      let ra := (reindexK K a σ s ρ ρ' h).1 x.a
      let rb := (reindexK K b σ s ρ ρ' h).1 x.b
      let ea := M.tyTrans ra.2.1 (M.tyTrans (tySub x.ea σ) (M.tySymm rA.2))
      let ha := TmH.convSub ea x.ea ra.2
      let eb := M.tyTrans rb.2.1 (M.tyTrans (tySub x.eb σ) (secStepTy σ rA.2 rB.2 ha))
      ⟨⟨rA.1, rB.1, ra.1, ea, rb.1, eb⟩, pairStep S σ rA.2 rB.2 ha (TmH.convSub eb x.eb rb.2)⟩,
     fun x => x.elim)
  | .fst A B p, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.A
      let h' := K.up h rA.2
      let rB := RTy.full S _ (reindexK K B _ _ _ _ h').1 (reindexK K B _ _ _ _ h').2 x.B
      let rp := (reindexK K p σ s ρ ρ' h).1 x.p
      let ep := M.tyTrans rp.2.1 (M.tyTrans (tySub x.ep σ) (M.tySymm (sigTyStep S σ rA.2 rB.2)))
      ⟨⟨rA.1, rB.1, rp.1, ep⟩, fstStep S σ rA.2 rB.2 (TmH.convSub ep x.ep rp.2)⟩,
     fun x => x.elim)
  | .snd A B p, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.A
      let h' := K.up h rA.2
      let rB := RTy.full S _ (reindexK K B _ _ _ _ h').1 (reindexK K B _ _ _ _ h').2 x.B
      let rp := (reindexK K p σ s ρ ρ' h).1 x.p
      let ep := M.tyTrans rp.2.1 (M.tyTrans (tySub x.ep σ) (M.tySymm (sigTyStep S σ rA.2 rB.2)))
      ⟨⟨rA.1, rB.1, rp.1, ep⟩, sndStep S σ rA.2 rB.2 (TmH.convSub ep x.ep rp.2)⟩,
     fun x => x.elim)
  | .prop, _, _, σ, _, _, _, _ =>
    (fun _ => ⟨⟨⟩, TmH.symm (S.propU_sub σ)⟩, fun _ => ⟨.inl ⟨⟩, M.tySymm (S.PropT_sub σ)⟩)
  | .plift p, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rp := (reindexK K p σ s ρ ρ' h).1 x.p
      let ep := M.tyTrans rp.2.1 (M.tyTrans (tySub x.ep σ) (S.PropT_sub σ))
      ⟨⟨rp.1, ep⟩, pliftStep S σ (TmH.convSub ep x.ep rp.2)⟩,
     fun x => x.elim)
  | .all A P, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.A
      let rP := (reindexK K P _ _ _ _ (K.up h rA.2)).1 x.P
      let eP := M.tyTrans rP.2.1 (M.tyTrans (tySub x.eP _) (S.PropT_sub _))
      ⟨⟨rA.1, rP.1, eP⟩, allStep S σ rA.2 (TmH.convSub eP x.eP rP.2)⟩,
     fun x => x.elim)
  | .allI A P t, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.A
      let h' := K.up h rA.2
      let rP := (reindexK K P _ _ _ _ h').1 x.P
      let rt := (reindexK K t _ _ _ _ h').1 x.t
      let eP := M.tyTrans rP.2.1 (M.tyTrans (tySub x.eP _) (S.PropT_sub _))
      let hP := TmH.convSub eP x.eP rP.2
      let et := M.tyTrans rt.2.1 (M.tyTrans (tySub x.et _) (M.tySymm (elPliftStep S _ hP)))
      ⟨⟨rA.1, rP.1, eP, rt.1, et⟩,
        prfStep S σ (elPliftStep S σ (allStep S σ rA.2 hP)) (M.tyRefl _) _ _⟩,
     fun x => x.elim)
  | .allE A P k a, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.A
      let rP := (reindexK K P _ _ _ _ (K.up h rA.2)).1 x.P
      let rk := (reindexK K k σ s ρ ρ' h).1 x.h
      let ra := (reindexK K a σ s ρ ρ' h).1 x.a
      let eP := M.tyTrans rP.2.1 (M.tyTrans (tySub x.eP _) (S.PropT_sub _))
      let hP := TmH.convSub eP x.eP rP.2
      let ek := M.tyTrans rk.2.1
        (M.tyTrans (tySub x.eh σ) (M.tySymm (elPliftStep S σ (allStep S σ rA.2 hP))))
      let ea := M.tyTrans ra.2.1 (M.tyTrans (tySub x.ea σ) (M.tySymm rA.2))
      ⟨⟨rA.1, rP.1, eP, rk.1, ek, ra.1, ea⟩,
        prfStep S σ (M.tySymm (secStepTy σ rA.2 (elPliftStep S _ hP) (TmH.convSub ea x.ea ra.2)))
          (elPliftSub S _ _) _ _⟩,
     fun x => x.elim)
  | .exf k, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rk := (reindexK K k σ s ρ ρ' h).1 x.h
      let ek := M.tyTrans rk.2.1 (M.tyTrans (tySub x.eh σ) (M.tySymm (elPliftStep S σ (botStep S σ))))
      ⟨⟨rk.1, ek⟩, S.exf_sub σ (TmH.convSub ek x.eh rk.2)⟩,
     fun x => x.elim)
  | .W A B, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let ra := (reindexK K A σ s ρ ρ' h).1 x.a
      let ea := M.tyTrans ra.2.1 (M.tyTrans (tySub x.ea σ) (S.U_sub σ))
      let ha := TmH.convSub ea x.ea ra.2
      let E := elSub S σ ha
      let rb := (reindexK K B _ _ _ _ (K.up h E)).1 x.b
      let eb := M.tyTrans rb.2.1 (M.tyTrans (tySub x.eb _) (S.U_sub _))
      ⟨⟨ra.1, ea, rb.1, eb⟩, wCodeStep S σ ha E (TmH.convSub eb x.eb rb.2)⟩,
     fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.a
      let h' := K.up h rA.2
      let rB := RTy.full S _ (reindexK K B _ _ _ _ h').1 (reindexK K B _ _ _ _ h').2 x.b
      ⟨.inl ⟨rA.1, rB.1⟩, S.W_subE σ rA.2 rB.2⟩)
  | .sup A B a f, _, _, σ, s, ρ, ρ', h =>
    (fun x =>
      let rA := RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2 x.A
      let h' := K.up h rA.2
      let rB := RTy.full S _ (reindexK K B _ _ _ _ h').1 (reindexK K B _ _ _ _ h').2 x.B
      let ra := (reindexK K a σ s ρ ρ' h).1 x.a
      let rf := (reindexK K f σ s ρ ρ' h).1 x.f
      let ea := M.tyTrans ra.2.1 (M.tyTrans (tySub x.ea σ) (M.tySymm rA.2))
      let ha := TmH.convSub ea x.ea ra.2
      let ef := M.tyTrans rf.2.1
        (M.tyTrans (tySub x.ef σ) (M.tySymm (supFunStep S σ rA.2 rB.2 ha)))
      ⟨⟨rA.1, rB.1, ra.1, ea, rf.1, ef⟩, S.sup_subR σ rA.2 rB.2 ha (TmH.convSub ef x.ef rf.2)⟩,
     fun x => x.elim)
  | .wrec A B C d w, _, _, σ, s, ρ, ρ', h =>
    (wrecR S σ (RTy.full S σ (reindexK K A σ s ρ ρ' h).1 (reindexK K A σ s ρ ρ' h).2)
      (fun _ _ e => RTy.full S _ (reindexK K B _ _ _ _ (K.up h e)).1 (reindexK K B _ _ _ _ (K.up h e)).2)
      (fun _ _ _ _ e =>
        RTy.full S _ (reindexK K C _ _ _ _ (K.up h e)).1 (reindexK K C _ _ _ _ (K.up h e)).2)
      (fun _ _ _ _ _ _ eA eF eH => (reindexK K d _ _ _ _ (K.up (K.up (K.up h eA) eF) eH)).1)
      (reindexK K w σ s ρ ρ' h).1,
     fun x => x.elim)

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
