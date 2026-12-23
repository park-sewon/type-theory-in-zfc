import Coherence.Reindex
/-!
# (d) Coherence

Two interpretations of a raw term `t`, one over `X` and `ρ` and one over `Y` and `ρ'`, are equal
along `σ : Y → X` if `σ` respects the variables (`Respects`: `ρ'` is `ρ` reindexed along `σ`).
For `σ = id` any two interpretations of `t` over the same `X` and `ρ` are equal (`cohTm`,
`cohTy`).

The proof is by recursion on `t`. The cases of the formers are the lemmas of reindexing
(`piCodeStep`, `piTyStep`, `lamStep`, `appStep`). A type `Π A B` has two kinds of
interpretations, directly by `Π` and by `El` of the code `π`; they are equal by `El_pi`.
-/

namespace TTinZFC.Coherence

universe u v w u' v' w'

variable {C : ECat.{u, v, w}} {M : ECwF.{u, v, w, u', v', w'} C} (S : TTModel M)

section
variable {X Y : C.Obj}

/-- Any two interpretations in `F` and `G` are equal along `σ`. -/
abbrev CTm (σ : C.Hom Y X) (F : TmFam M X) (G : TmFam M Y) : Type w' :=
  (x : F.Carrier) → (y : G.Carrier) → TmH M (G.tm y) (M.subTm (F.tm x) σ)

/-- Any two interpretations in `F` and `G` are equal along `σ`. -/
abbrev CTy (σ : C.Hom Y X) (F : TyFam M X) (G : TyFam M Y) : Type w' :=
  (x : F.Carrier) → (y : G.Carrier) → M.TyEq (G.ty y) (M.subTy (F.ty x) σ)

/-- All interpretations as types, from the four cases: two by `El` are equal if the codes are. -/
def CTy.full (σ : C.Hom Y X) {F : TmFam M X} {G : TmFam M Y} {D : TyFam M X} {D' : TyFam M Y}
    (c : CTm σ F G) (dd : CTy σ D D') (de : CTy σ D (G.el S)) (ed : CTy σ (F.el S) D') :
    CTy σ (D.sum (F.el S)) (D'.sum (G.el S))
  | .inl x, .inl y => dd x y
  | .inl x, .inr y => de x y
  | .inr x, .inl y => ed x y
  | .inr x, .inr y => elSub S σ (TmH.convSub y.2 x.2 (c x.1 y.1))

/-- `El (π a b) = Π (El a) (El b)`, for a code converted to `U`. -/
def elPi {a : M.Tm Y (S.U Y)} {b : M.Tm (M.ext Y (S.El a)) (S.U _)} (e : M.TyEq (S.U Y) (S.U Y)) :
    M.TyEq (S.El (M.conv e (S.pi a b))) (S.Pi (S.El a) (S.El b)) :=
  M.tyTrans (S.El_congr (TmH.toEq (TmH.conv e _))) (S.El_pi a b)

/-- `El (σ a b) = Σ (El a) (El b)`, for a code converted to `U`. -/
def elSig {a : M.Tm Y (S.U Y)} {b : M.Tm (M.ext Y (S.El a)) (S.U _)} (e : M.TyEq (S.U Y) (S.U Y)) :
    M.TyEq (S.El (M.conv e (S.sig a b))) (S.Sig (S.El a) (S.El b)) :=
  M.tyTrans (elConv S e) (S.El_sig a b)

/-- `El (W a b) = W (El a) (El b)`, for a code converted to `U`. -/
def elW {a : M.Tm Y (S.U Y)} {b : M.Tm (M.ext Y (S.El a)) (S.U _)} (e : M.TyEq (S.U Y) (S.U Y)) :
    M.TyEq (S.El (M.conv e (S.wU a b))) (S.W (S.El a) (S.El b)) :=
  M.tyTrans (elConv S e) (S.El_W a b)

/-- `El (Id a x y) = Id x y`, for a code converted to `U`. -/
def elId {a : M.Tm Y (S.U Y)} {x y : M.Tm Y (S.El a)} (e : M.TyEq (S.U Y) (S.U Y)) :
    M.TyEq (S.El (M.conv e (S.idU a x y))) (S.Id x y) :=
  M.tyTrans (elConv S e) (S.El_id a x y)

/-- A type with a code: `D` directly and `El k`. Its interpretations are equal along `σ` if
`D[σ] = D'`, `k[σ] = k'`, `El k = D` and `El k' = D'`. -/
def cohCode (σ : C.Hom Y X) {D : M.Ty X} {D' : M.Ty Y} {k : M.Tm X (S.U X)} {k' : M.Tm Y (S.U Y)}
    (eD : M.TyEq (M.subTy D σ) D') (ek : TmH M (M.subTm k σ) k') (el : M.TyEq (S.El k) D)
    (el' : M.TyEq (S.El k') D') :
    CTm σ (cstTm (S.U X) k) (cstTm (S.U Y) k') ×
      CTy σ ((cstTy D).sum ((cstTm (S.U X) k).el S)) ((cstTy D').sum ((cstTm (S.U Y) k').el S)) :=
  let c : CTm σ (cstTm (S.U X) k) (cstTm (S.U Y) k') := fun _ _ => TmH.symm ek
  (c, CTy.full S σ c (fun _ _ => M.tySymm eD)
    (fun _ y => M.tyTrans (elConv S y.2) (M.tyTrans el' (M.tySymm eD)))
    (fun x _ => M.tyTrans (M.tySymm eD) (tySub (M.tySymm (M.tyTrans (elConv S x.2) el)) σ)))

end

/-- **Coherence**, by recursion on the raw term. -/
def coh : (t : Raw) → {X Y : C.Obj} → (σ : C.Hom Y X) → (ρ : Env M X) → (ρ' : Env M Y) →
    Respects σ ρ ρ' → CTm σ (ITm S t X ρ) (ITm S t Y ρ') × CTy σ (ITy S t X ρ) (ITy S t Y ρ')
  | .var i, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.var i) X ρ) (ITm S (.var i) Y ρ') := fun x _ => (R.2 i x.down.down).2
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .univ, _, _, σ, _, _, _ =>
    (fun x => x.elim,
      CTy.full S σ (fun x => x.elim) (fun _ _ => M.tySymm (S.U_sub σ)) (fun _ y => y.1.elim)
        (fun x => x.1.elim))
  | .pi A B, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.pi A B) X ρ) (ITm S (.pi A B) Y ρ') := fun x y =>
      let ha := TmH.convSub y.ea x.ea ((coh A σ ρ ρ' R).1 x.a y.a)
      let E := elSub S σ ha
      piCodeStep S σ ha E (TmH.convSub y.eb x.eb ((coh B _ _ _ (R.up E)).1 x.b y.b))
    (c, CTy.full S σ c
      (fun x y =>
        let eA := (coh A σ ρ ρ' R).2 x.a y.a
        piTyStep S σ eA ((coh B _ _ _ (R.up eA)).2 x.b y.b))
      (fun x y =>
        let eA := (coh A σ ρ ρ' R).2 x.a (.inr ⟨y.1.a, y.1.ea⟩)
        M.tyTrans (elPi S y.2)
          (piTyStep S σ eA ((coh B _ _ _ (R.up eA)).2 x.b (.inr ⟨y.1.b, y.1.eb⟩))))
      (fun x y =>
        let eA := (coh A σ ρ ρ' R).2 (.inr ⟨x.1.a, x.1.ea⟩) y.a
        M.tyTrans (piTyStep S σ eA ((coh B _ _ _ (R.up eA)).2 (.inr ⟨x.1.b, x.1.eb⟩) y.b))
          (tySub (M.tySymm (elPi S x.2)) σ)))
  | .lam A B t, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.lam A B t) X ρ) (ITm S (.lam A B t) Y ρ') := fun x y =>
      let eA := (coh A σ ρ ρ' R).2 x.a y.a
      lamStep S σ eA (TmH.convSub y.e x.e ((coh t _ _ _ (R.up eA)).1 x.t y.t))
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .app A B f a, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.app A B f a) X ρ) (ITm S (.app A B f a) Y ρ') := fun x y =>
      let eA := (coh A σ ρ ρ' R).2 x.A y.A
      appStep S σ eA ((coh B _ _ _ (R.up eA)).2 x.B y.B)
        (TmH.convSub y.ef x.ef ((coh f σ ρ ρ' R).1 x.f y.f))
        (TmH.convSub y.ea x.ea ((coh a σ ρ ρ' R).1 x.a y.a))
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .empty, X, Y, σ, _, _, _ =>
    cohCode S σ (S.Empty_sub σ) (S.emptyU_sub σ) (S.El_empty X) (S.El_empty Y)
  | .abort C t, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.abort C t) X ρ) (ITm S (.abort C t) Y ρ') := fun x y =>
      abortStep S σ ((coh C σ ρ ρ' R).2 x.C y.C)
        (TmH.convSub y.et x.et ((coh t σ ρ ρ' R).1 x.t y.t))
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .unit, X, Y, σ, _, _, _ =>
    cohCode S σ (S.Unit_sub σ) (S.unitU_sub σ) (S.El_unit X) (S.El_unit Y)
  | .star, X, Y, σ, ρ, ρ', _ =>
    let c : CTm σ (ITm S .star X ρ) (ITm S .star Y ρ') := fun _ _ => starStep S σ
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .bool, X, Y, σ, _, _, _ =>
    cohCode S σ (S.Bool_sub σ) (S.boolU_sub σ) (S.El_bool X) (S.El_bool Y)
  | .tt, X, Y, σ, ρ, ρ', _ =>
    let c : CTm σ (ITm S .tt X ρ) (ITm S .tt Y ρ') := fun _ _ => TmH.symm (S.tt_sub σ)
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .ff, X, Y, σ, ρ, ρ', _ =>
    let c : CTm σ (ITm S .ff X ρ) (ITm S .ff Y ρ') := fun _ _ => TmH.symm (S.ff_sub σ)
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .ite C c t e, X, Y, σ, ρ, ρ', R =>
    let E := M.tySymm (S.Bool_sub σ)
    let k : CTm σ (ITm S (.ite C c t e) X ρ) (ITm S (.ite C c t e) Y ρ') := fun x y =>
      iteStep S σ ((coh C _ _ _ (R.up E)).2 x.C y.C)
        (TmH.convSub y.ec x.ec ((coh c σ ρ ρ' R).1 x.c y.c))
        (TmH.convSub y.et x.et ((coh t σ ρ ρ' R).1 x.t y.t))
        (TmH.convSub y.ee x.ee ((coh e σ ρ ρ' R).1 x.e y.e))
    (k, CTy.full S σ k (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .id A a b, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.id A a b) X ρ) (ITm S (.id A a b) Y ρ') := fun x y =>
      idCodeStep S σ (TmH.convSub y.eA x.eA ((coh A σ ρ ρ' R).1 x.A y.A))
        (TmH.convSub y.ea x.ea ((coh a σ ρ ρ' R).1 x.a y.a))
        (TmH.convSub y.eb x.eb ((coh b σ ρ ρ' R).1 x.b y.b))
    (c, CTy.full S σ c
      (fun x y =>
        idTyStep S σ ((coh A σ ρ ρ' R).2 x.A y.A)
          (TmH.convSub y.ea x.ea ((coh a σ ρ ρ' R).1 x.a y.a))
          (TmH.convSub y.eb x.eb ((coh b σ ρ ρ' R).1 x.b y.b)))
      (fun x y =>
        M.tyTrans (elId S y.2)
          (idTyStep S σ ((coh A σ ρ ρ' R).2 x.A (.inr ⟨y.1.A, y.1.eA⟩))
            (TmH.convSub y.1.ea x.ea ((coh a σ ρ ρ' R).1 x.a y.1.a))
            (TmH.convSub y.1.eb x.eb ((coh b σ ρ ρ' R).1 x.b y.1.b))))
      (fun x y =>
        M.tyTrans
          (idTyStep S σ ((coh A σ ρ ρ' R).2 (.inr ⟨x.1.A, x.1.eA⟩) y.A)
            (TmH.convSub y.ea x.1.ea ((coh a σ ρ ρ' R).1 x.1.a y.a))
            (TmH.convSub y.eb x.1.eb ((coh b σ ρ ρ' R).1 x.1.b y.b)))
          (tySub (M.tySymm (elId S x.2)) σ)))
  | .refl A a, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.refl A a) X ρ) (ITm S (.refl A a) Y ρ') := fun x y =>
      reflStep S σ ((coh A σ ρ ρ' R).2 x.A y.A) (TmH.convSub y.ea x.ea ((coh a σ ρ ρ' R).1 x.a y.a))
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .sig A B, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.sig A B) X ρ) (ITm S (.sig A B) Y ρ') := fun x y =>
      let ha := TmH.convSub y.ea x.ea ((coh A σ ρ ρ' R).1 x.a y.a)
      let E := elSub S σ ha
      sigCodeStep S σ ha E (TmH.convSub y.eb x.eb ((coh B _ _ _ (R.up E)).1 x.b y.b))
    (c, CTy.full S σ c
      (fun x y =>
        let eA := (coh A σ ρ ρ' R).2 x.a y.a
        sigTyStep S σ eA ((coh B _ _ _ (R.up eA)).2 x.b y.b))
      (fun x y =>
        let eA := (coh A σ ρ ρ' R).2 x.a (.inr ⟨y.1.a, y.1.ea⟩)
        M.tyTrans (elSig S y.2)
          (sigTyStep S σ eA ((coh B _ _ _ (R.up eA)).2 x.b (.inr ⟨y.1.b, y.1.eb⟩))))
      (fun x y =>
        let eA := (coh A σ ρ ρ' R).2 (.inr ⟨x.1.a, x.1.ea⟩) y.a
        M.tyTrans (sigTyStep S σ eA ((coh B _ _ _ (R.up eA)).2 (.inr ⟨x.1.b, x.1.eb⟩) y.b))
          (tySub (M.tySymm (elSig S x.2)) σ)))
  | .pair A B a b, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.pair A B a b) X ρ) (ITm S (.pair A B a b) Y ρ') := fun x y =>
      let eA := (coh A σ ρ ρ' R).2 x.A y.A
      pairStep S σ eA ((coh B _ _ _ (R.up eA)).2 x.B y.B)
        (TmH.convSub y.ea x.ea ((coh a σ ρ ρ' R).1 x.a y.a))
        (TmH.convSub y.eb x.eb ((coh b σ ρ ρ' R).1 x.b y.b))
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .fst A B p, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.fst A B p) X ρ) (ITm S (.fst A B p) Y ρ') := fun x y =>
      let eA := (coh A σ ρ ρ' R).2 x.A y.A
      fstStep S σ eA ((coh B _ _ _ (R.up eA)).2 x.B y.B)
        (TmH.convSub y.ep x.ep ((coh p σ ρ ρ' R).1 x.p y.p))
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .snd A B p, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.snd A B p) X ρ) (ITm S (.snd A B p) Y ρ') := fun x y =>
      let eA := (coh A σ ρ ρ' R).2 x.A y.A
      sndStep S σ eA ((coh B _ _ _ (R.up eA)).2 x.B y.B)
        (TmH.convSub y.ep x.ep ((coh p σ ρ ρ' R).1 x.p y.p))
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .prop, X, Y, σ, _, _, _ =>
    cohCode S σ (S.PropT_sub σ) (S.propU_sub σ) (S.El_prop X) (S.El_prop Y)
  | .plift p, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.plift p) X ρ) (ITm S (.plift p) Y ρ') := fun x y =>
      pliftStep S σ (TmH.convSub y.ep x.ep ((coh p σ ρ ρ' R).1 x.p y.p))
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .all A P, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.all A P) X ρ) (ITm S (.all A P) Y ρ') := fun x y =>
      let eA := (coh A σ ρ ρ' R).2 x.A y.A
      allStep S σ eA (TmH.convSub y.eP x.eP ((coh P _ _ _ (R.up eA)).1 x.P y.P))
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .allI A P t, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.allI A P t) X ρ) (ITm S (.allI A P t) Y ρ') := fun x y =>
      let eA := (coh A σ ρ ρ' R).2 x.A y.A
      let hP := TmH.convSub y.eP x.eP ((coh P _ _ _ (R.up eA)).1 x.P y.P)
      prfStep S σ (elPliftStep S σ (allStep S σ eA hP)) (M.tyRefl _) _ _
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .allE A P k a, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.allE A P k a) X ρ) (ITm S (.allE A P k a) Y ρ') := fun x y =>
      let eA := (coh A σ ρ ρ' R).2 x.A y.A
      let hP := TmH.convSub y.eP x.eP ((coh P _ _ _ (R.up eA)).1 x.P y.P)
      let ha := TmH.convSub y.ea x.ea ((coh a σ ρ ρ' R).1 x.a y.a)
      prfStep S σ (M.tySymm (secStepTy σ eA (elPliftStep S _ hP) ha)) (elPliftSub S _ _) _ _
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .exf k, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.exf k) X ρ) (ITm S (.exf k) Y ρ') := fun x y =>
      S.exf_sub σ (TmH.convSub y.eh x.eh ((coh k σ ρ ρ' R).1 x.h y.h))
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .W A B, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.W A B) X ρ) (ITm S (.W A B) Y ρ') := fun x y =>
      let ha := TmH.convSub y.ea x.ea ((coh A σ ρ ρ' R).1 x.a y.a)
      let E := elSub S σ ha
      wCodeStep S σ ha E (TmH.convSub y.eb x.eb ((coh B _ _ _ (R.up E)).1 x.b y.b))
    (c, CTy.full S σ c
      (fun x y =>
        let eA := (coh A σ ρ ρ' R).2 x.a y.a
        S.W_subE σ eA ((coh B _ _ _ (R.up eA)).2 x.b y.b))
      (fun x y =>
        let eA := (coh A σ ρ ρ' R).2 x.a (.inr ⟨y.1.a, y.1.ea⟩)
        M.tyTrans (elW S y.2)
          (S.W_subE σ eA ((coh B _ _ _ (R.up eA)).2 x.b (.inr ⟨y.1.b, y.1.eb⟩))))
      (fun x y =>
        let eA := (coh A σ ρ ρ' R).2 (.inr ⟨x.1.a, x.1.ea⟩) y.a
        M.tyTrans (S.W_subE σ eA ((coh B _ _ _ (R.up eA)).2 (.inr ⟨x.1.b, x.1.eb⟩) y.b))
          (tySub (M.tySymm (elW S x.2)) σ)))
  | .sup A B a f, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.sup A B a f) X ρ) (ITm S (.sup A B a f) Y ρ') := fun x y =>
      let eA := (coh A σ ρ ρ' R).2 x.A y.A
      S.sup_subR σ eA ((coh B _ _ _ (R.up eA)).2 x.B y.B)
        (TmH.convSub y.ea x.ea ((coh a σ ρ ρ' R).1 x.a y.a))
        (TmH.convSub y.ef x.ef ((coh f σ ρ ρ' R).1 x.f y.f))
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))
  | .wrec A B C d w, X, Y, σ, ρ, ρ', R =>
    let c : CTm σ (ITm S (.wrec A B C d w) X ρ) (ITm S (.wrec A B C d w) Y ρ') := fun x y =>
      let eA := (coh A σ ρ ρ' R).2 x.A y.A
      let R1 := R.up eA
      let eB := (coh B _ _ _ R1).2 x.B y.B
      let eW := S.W_subE σ eA eB
      let eC := (coh C _ _ _ (R.up eW)).2 x.C y.C
      let eF := S.stepF_sub σ eA eB eW
      let eH := S.stepH_sub σ eA eB eW eF _ eC
      S.wrec_sub σ eA eB eW eC eF eH
        (TmH.convSub y.ed x.ed ((coh d _ _ _ ((R1.up eF).up eH)).1 x.d y.d))
        (TmH.convSub y.ew x.ew ((coh w σ ρ ρ' R).1 x.w y.w))
    (c, CTy.full S σ c (fun x => x.elim) (fun x => x.elim) (fun _ y => y.elim))

/-- **(d) Coherence.** -/
def coherence : CoherenceStatement S := fun {_ _} σ {ρ ρ'} R t => coh S t σ ρ ρ' R

/-- Any two interpretations of `t` as a term over the same `X` and `ρ` are equal. -/
def cohTm {X : C.Obj} {ρ : Env M X} (t : Raw) (x y : (ITm S t X ρ).Carrier) :
    TmH M ((ITm S t X ρ).tm y) ((ITm S t X ρ).tm x) :=
  TmH.trans ((coh S t (C.id X) ρ ρ (Respects.id ρ)).1 x y) (TmH.subId _)

/-- Any two interpretations of `t` as a type over the same `X` and `ρ` are equal. -/
def cohTy {X : C.Obj} {ρ : Env M X} (t : Raw) (x y : (ITy S t X ρ).Carrier) :
    M.TyEq ((ITy S t X ρ).ty y) ((ITy S t X ρ).ty x) :=
  M.tyTrans ((coh S t (C.id X) ρ ρ (Respects.id ρ)).2 x y) (M.subTy_id _)

end TTinZFC.Coherence
