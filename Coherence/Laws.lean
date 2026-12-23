import TTinZFC.Struct
/-!
# Laws derived in a category with families

For an arbitrary `M : ECwF C` (`Struct.lean`). Since the equality of types is only an
equivalence, an equality between terms of types that are only equal is stated with `TmH`: there is
an equality of the types along which the terms are equal. `TmH` is an equivalence and does not
depend on the choice of the equality of types (`conv_irr`); reindexing preserves it, by
`conv_sub`.

Morphisms into `X.A` are equal if their components are (`homExt`). The section `⟨id, a⟩` of a
term (`sec`), the lifting `⟨σ ∘ p, q⟩` of a morphism (`lift`, and `liftE` along an equality of
types), and `⟨p, q⟩ : X.A → X.A'` for equal types (`extEq`), with their components and the
equalities between them.
-/

namespace TTinZFC.Coherence

universe u v w u' v' w'

section
variable {C : ECat.{u, v, w}} (M : ECwF.{u, v, w, u', v', w'} C)

/-- Terms of two types are equal if there is an equality of the types along which they are
equal. -/
def TmH {Γ : C.Obj} {A B : M.Ty Γ} (t : M.Tm Γ A) (s : M.Tm Γ B) : Type w' :=
  (e : M.TyEq A B) × M.TmEq (M.conv e t) s

/-- The section `⟨id, a⟩ : Γ → Γ.A` of a term. -/
def sec {Γ : C.Obj} {A : M.Ty Γ} (a : M.Tm Γ A) : C.Hom Γ (M.ext Γ A) :=
  M.pair (C.id Γ) (M.conv (M.tySymm (M.subTy_id A)) a)

/-- The lifting `⟨σ ∘ p, q⟩ : Δ.A[σ] → Γ.A` of `σ : Δ → Γ`. -/
def lift {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty Γ) :
    C.Hom (M.ext Δ (M.subTy A σ)) (M.ext Γ A) :=
  M.pair (C.comp σ (M.p _)) (M.conv (M.tySymm (M.subTy_comp A σ (M.p _))) (M.q _))

/-- The morphism `⟨p, q⟩ : Γ.A → Γ.A'` for equal types `A` and `A'`. -/
def extEq {Γ : C.Obj} {A A' : M.Ty Γ} (e : M.TyEq A A') : C.Hom (M.ext Γ A) (M.ext Γ A') :=
  M.pair (A := A') (M.p A) (M.conv (M.subTy_congr e (C.refl _)) (M.q A))

end

variable {C : ECat.{u, v, w}} {M : ECwF.{u, v, w, u', v', w'} C}

/-! ## Equality of terms of equal types

`TmH M t s`: an equality `e` of the types and `conv e t = s`. It does not
depend on the choice of `e` (`conv_irr`), and it is an equivalence. -/

section
variable {Γ : C.Obj} {A B D : M.Ty Γ}

/-- Conversion does not depend on the equality of types: both are `conv e' (conv e'⁻¹ (conv e t))`. -/
def conv_irr (e e' : M.TyEq A B) (t : M.Tm Γ A) : M.TmEq (M.conv e t) (M.conv e' t) :=
  M.tmTrans
    (M.tmSymm (M.tmTrans (M.conv_trans (M.tySymm e') e' (M.conv e t)) (M.conv_refl _ _)))
    (M.conv_congr e' (M.tmTrans (M.conv_trans e (M.tySymm e') t) (M.conv_refl _ t)))

namespace TmH

def refl (t : M.Tm Γ A) : TmH M t t := ⟨M.tyRefl A, M.conv_refl _ t⟩

def symm {t : M.Tm Γ A} {s : M.Tm Γ B} (h : TmH M t s) : TmH M s t :=
  ⟨M.tySymm h.1, M.tmTrans (M.conv_congr _ (M.tmSymm h.2))
    (M.tmTrans (M.conv_trans h.1 (M.tySymm h.1) t) (M.conv_refl _ t))⟩

def trans {t : M.Tm Γ A} {s : M.Tm Γ B} {r : M.Tm Γ D} (h : TmH M t s) (h' : TmH M s r) :
    TmH M t r :=
  ⟨M.tyTrans h.1 h'.1,
    M.tmTrans (M.tmSymm (M.conv_trans h.1 h'.1 t)) (M.tmTrans (M.conv_congr h'.1 h.2) h'.2)⟩

/-- An equality of terms of the same type. -/
def ofEq {t s : M.Tm Γ A} (h : M.TmEq t s) : TmH M t s := ⟨M.tyRefl A, M.tmTrans (M.conv_refl _ t) h⟩

/-- Back to the same type. -/
def toEq {t s : M.Tm Γ A} (h : TmH M t s) : M.TmEq t s := M.tmTrans (M.tmSymm (M.conv_refl h.1 t)) h.2

/-- Along any equality of the types. -/
def along {t : M.Tm Γ A} {s : M.Tm Γ B} (h : TmH M t s) (e : M.TyEq A B) : M.TmEq (M.conv e t) s :=
  M.tmTrans (conv_irr e h.1 t) h.2

/-- A conversion is equal to the term. -/
def conv (e : M.TyEq A B) (t : M.Tm Γ A) : TmH M (M.conv e t) t := symm ⟨e, M.tmRefl _⟩

def convL {t : M.Tm Γ A} {s : M.Tm Γ D} (e : M.TyEq A B) (h : TmH M t s) : TmH M (M.conv e t) s :=
  trans (conv e t) h

def convR {t : M.Tm Γ D} {s : M.Tm Γ A} (e : M.TyEq A B) (h : TmH M t s) : TmH M t (M.conv e s) :=
  trans h (symm (conv e s))

end TmH
end

/-! The laws of reindexing, as equalities of terms of equal types. -/

namespace TmH
variable {Γ Δ Θ : C.Obj} {A : M.Ty Γ}

def subId (t : M.Tm Γ A) : TmH M (M.subTm t (C.id Γ)) t := ⟨M.subTy_id A, M.subTm_id t⟩

def subComp (t : M.Tm Γ A) (σ : C.Hom Δ Γ) (τ : C.Hom Θ Δ) :
    TmH M (M.subTm t (C.comp σ τ)) (M.subTm (M.subTm t σ) τ) :=
  ⟨M.subTy_comp A σ τ, M.subTm_comp t σ τ⟩

def subHom (t : M.Tm Γ A) {σ σ' : C.Hom Δ Γ} (eσ : C.Eq σ σ') :
    TmH M (M.subTm t σ) (M.subTm t σ') :=
  ⟨M.subTy_congr (M.tyRefl A) eσ, M.subTm_congr (M.tmRefl t) eσ⟩

/-- Reindexing an equality of terms of the same type. -/
def subEq {t s : M.Tm Γ A} (h : M.TmEq t s) (σ : C.Hom Δ Γ) : TmH M (M.subTm t σ) (M.subTm s σ) :=
  ⟨M.subTy_congr (M.tyRefl A) (C.refl σ), M.subTm_congr h (C.refl σ)⟩

def qPair (σ : C.Hom Δ Γ) (a : M.Tm Δ (M.subTy A σ)) : TmH M (M.subTm (M.q A) (M.pair σ a)) a :=
  ⟨_, M.q_pair σ a⟩

end TmH

/-! ## Laws derived from those of the CwF -/

/-- Reindexing preserves the equality of terms of equal types, by `conv_sub`. -/
def TmH.sub {X Y : C.Obj} {A B : M.Ty X} {t : M.Tm X A} {s : M.Tm X B} (h : TmH M t s)
    (σ : C.Hom Y X) : TmH M (M.subTm t σ) (M.subTm s σ) :=
  TmH.trans (TmH.symm (TmH.trans (TmH.ofEq (M.conv_sub h.1 t σ)) (TmH.conv _ _)))
    (TmH.subEq h.2 σ)

/-- Terms in equal pairs are equal. -/
def TmH.ofSigmaEq {X : C.Obj} {x y : (A : M.Ty X) × M.Tm X A} (h : x = y) : TmH M x.2 y.2 :=
  match y, h with | _, rfl => TmH.refl _

/-- Reindexed terms in equal pairs are equal. -/
def TmH.subSigmaEq {X Y : C.Obj} {x y : (A : M.Ty X) × M.Tm X A} (h : x = y) (σ : C.Hom Y X) :
    TmH M (M.subTm x.2 σ) (M.subTm y.2 σ) :=
  match y, h with | _, rfl => TmH.refl _

section
variable {X Y Z W : C.Obj}

/-- Reindexing an equality of types. -/
abbrev tySub {A B : M.Ty X} (e : M.TyEq A B) (σ : C.Hom Y X) :
    M.TyEq (M.subTy A σ) (M.subTy B σ) :=
  M.subTy_congr e (C.refl σ)

/-- Reindexing along equal morphisms. -/
abbrev tyHom (A : M.Ty X) {σ σ' : C.Hom Y X} (e : C.Eq σ σ') :
    M.TyEq (M.subTy A σ) (M.subTy A σ') :=
  M.subTy_congr (M.tyRefl A) e

/-- `f = ⟨p ∘ f, q[f]⟩`. -/
def homEta {A : M.Ty X} (f : C.Hom Y (M.ext X A)) :
    C.Eq f (M.pair (C.comp (M.p A) f)
      (M.conv (M.tySymm (M.subTy_comp A (M.p A) f)) (M.subTm (M.q A) f))) :=
  C.trans (C.symm (C.id_comp f))
    (C.trans (C.comp_congr (C.symm (M.pair_pq A)) (C.refl f)) (M.pair_comp (M.p A) (M.q A) f))

/-- Morphisms into `X.A` are equal if their components are. -/
def homExt {A : M.Ty X} {f g : C.Hom Y (M.ext X A)}
    (hp : C.Eq (C.comp (M.p A) f) (C.comp (M.p A) g))
    (hq : TmH M (M.subTm (M.q A) f) (M.subTm (M.q A) g)) : C.Eq f g :=
  C.trans (homEta f) (C.trans
    (M.pair_congr hp (TmH.toEq (TmH.convL _ (TmH.convL _ (TmH.convR _ hq)))))
    (C.symm (homEta g)))

/-- `p ∘ (f ∘ h) = g ∘ h` from `p ∘ f = g`. -/
def pComp {A : M.Ty X} {f : C.Hom Y (M.ext X A)} {g : C.Hom Y X}
    (hf : C.Eq (C.comp (M.p A) f) g) (h : C.Hom Z Y) :
    C.Eq (C.comp (M.p A) (C.comp f h)) (C.comp g h) :=
  C.trans (C.assoc _ _ _) (C.comp_congr hf (C.refl h))

/-- `q[f ∘ h] = w[h]` from `q[f] = w`. -/
def qComp {A : M.Ty X} {f : C.Hom Y (M.ext X A)} {T : M.Ty Y} {w : M.Tm Y T}
    (hf : TmH M (M.subTm (M.q A) f) w) (h : C.Hom Z Y) :
    TmH M (M.subTm (M.q A) (C.comp f h)) (M.subTm w h) :=
  TmH.trans (TmH.subComp _ _ _) (TmH.sub hf h)

/-- The components of a pair. -/
def pair_p {A : M.Ty X} (σ : C.Hom Y X) (a : M.Tm Y (M.subTy A σ)) :
    C.Eq (C.comp (M.p A) (M.pair σ a)) σ := M.p_pair σ a

/-- The lifting `⟨σ ∘ p, q⟩ : Y.A' → X.A` of `σ`, for `A' = A[σ]`. -/
def liftE (σ : C.Hom Y X) {A : M.Ty X} {A' : M.Ty Y} (E : M.TyEq A' (M.subTy A σ)) :
    C.Hom (M.ext Y A') (M.ext X A) :=
  M.pair (C.comp σ (M.p A'))
    (M.conv (M.tyTrans (M.subTy_congr E (C.refl _)) (M.tySymm (M.subTy_comp A σ (M.p A'))))
      (M.q A'))

def liftE_p (σ : C.Hom Y X) {A : M.Ty X} {A' : M.Ty Y} (E : M.TyEq A' (M.subTy A σ)) :
    C.Eq (C.comp (M.p A) (liftE σ E)) (C.comp σ (M.p A')) := M.p_pair _ _

def liftE_q (σ : C.Hom Y X) {A : M.Ty X} {A' : M.Ty Y} (E : M.TyEq A' (M.subTy A σ)) :
    TmH M (M.subTm (M.q A) (liftE σ E)) (M.q A') :=
  TmH.trans (TmH.qPair _ _) (TmH.conv _ _)

def extEq_p {A A' : M.Ty X} (e : M.TyEq A A') :
    C.Eq (C.comp (M.p A') (extEq M e)) (M.p A) := M.p_pair _ _

def extEq_q {A A' : M.Ty X} (e : M.TyEq A A') :
    TmH M (M.subTm (M.q A') (extEq M e)) (M.q A) :=
  TmH.trans (TmH.qPair _ _) (TmH.conv _ _)

def lift_p (σ : C.Hom Y X) (A : M.Ty X) :
    C.Eq (C.comp (M.p A) (lift M σ A)) (C.comp σ (M.p (M.subTy A σ))) := M.p_pair _ _

def lift_q (σ : C.Hom Y X) (A : M.Ty X) :
    TmH M (M.subTm (M.q A) (lift M σ A)) (M.q (M.subTy A σ)) :=
  TmH.trans (TmH.qPair _ _) (TmH.conv _ _)

def sec_p {A : M.Ty X} (a : M.Tm X A) : C.Eq (C.comp (M.p A) (sec M a)) (C.id X) := M.p_pair _ _

def sec_q {A : M.Ty X} (a : M.Tm X A) : TmH M (M.subTm (M.q A) (sec M a)) a :=
  TmH.trans (TmH.qPair _ _) (TmH.conv _ _)

/-- `liftE σ E = lift σ ∘ extEq E`. -/
def liftE_lift (σ : C.Hom Y X) {A : M.Ty X} {A' : M.Ty Y} (E : M.TyEq A' (M.subTy A σ)) :
    C.Eq (liftE σ E) (C.comp (lift M σ A) (extEq M E)) :=
  homExt
    (C.trans (liftE_p σ E) (C.symm (C.trans (pComp (lift_p σ A) _)
      (C.trans (C.symm (C.assoc _ _ _)) (C.comp_congr (C.refl σ) (extEq_p E))))))
    (TmH.trans (liftE_q σ E) (TmH.symm (TmH.trans (qComp (lift_q σ A) _) (extEq_q E))))

/-- `liftE` respects the equality of morphisms, and does not depend on the equality of types. -/
def liftE_congr {σ σ' : C.Hom Y X} (eσ : C.Eq σ σ') {A : M.Ty X} {A' : M.Ty Y}
    (E : M.TyEq A' (M.subTy A σ)) (E' : M.TyEq A' (M.subTy A σ')) :
    C.Eq (liftE σ E) (liftE σ' E') :=
  homExt (C.trans (liftE_p σ E) (C.trans (C.comp_congr eσ (C.refl _)) (C.symm (liftE_p σ' E'))))
    (TmH.trans (liftE_q σ E) (TmH.symm (liftE_q σ' E')))

/-- `extEq` along `A = A` is the identity. -/
def extEq_id {A : M.Ty X} (e : M.TyEq A A) : C.Eq (extEq M e) (C.id (M.ext X A)) :=
  homExt (C.trans (extEq_p e) (C.symm (C.comp_id _)))
    (TmH.trans (extEq_q e) (TmH.symm (TmH.subId _)))

end

/-! ## Liftings -/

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

end

/-! ## Sections and `extEq` -/

section
variable {X : C.Obj}

/-- Sections of equal terms are equal. -/
def secCongr {A : M.Ty X} {a a' : M.Tm X A} (h : TmH M a a') : C.Eq (sec M a) (sec M a') :=
  homExt (C.trans (sec_p a) (C.symm (sec_p a'))) (TmH.trans (sec_q a) (TmH.trans h (TmH.symm (sec_q a'))))

/-- For `A = A'`, `liftE id E : X.A' → X.A` is inverse to `extEq : X.A → X.A'`. -/
def swapE {A A' : M.Ty X} (eA : M.TyEq A A') : M.TyEq A' (M.subTy A (C.id X)) :=
  M.tyTrans (M.tySymm eA) (M.tySymm (M.subTy_id A))

def swap_extEq {A A' : M.Ty X} (eA : M.TyEq A A') :
    C.Eq (C.comp (liftE (C.id X) (swapE eA)) (extEq M eA)) (C.id (M.ext X A)) :=
  homExt
    (C.trans (pComp (liftE_p (C.id X) (swapE eA)) _)
      (C.trans (C.comp_congr (C.id_comp _) (C.refl _))
        (C.trans (extEq_p eA) (C.symm (C.comp_id _)))))
    (TmH.trans (qComp (liftE_q (C.id X) (swapE eA)) _)
      (TmH.trans (extEq_q eA) (TmH.symm (TmH.subId _))))

/-- A type over `X.A'` equal to `T` along `liftE id` is equal to it along `extEq`. -/
def swapTyEq {A A' : M.Ty X} (eA : M.TyEq A A') {T : M.Ty (M.ext X A)} {T' : M.Ty (M.ext X A')}
    (h : M.TyEq T' (M.subTy T (liftE (C.id X) (swapE eA)))) :
    M.TyEq T (M.subTy T' (extEq M eA)) :=
  M.tyTrans (M.tySymm (M.subTy_id T))
    (M.tyTrans (tyHom T (C.symm (swap_extEq eA))) (M.tyTrans (M.subTy_comp T _ _) (tySub (M.tySymm h) _)))

/-- A term over `X.A'` equal to `u` along `liftE id` is equal to it along `extEq`. -/
def swapTmEq {A A' : M.Ty X} (eA : M.TyEq A A') {T : M.Ty (M.ext X A)} {T' : M.Ty (M.ext X A')}
    {u : M.Tm (M.ext X A) T} {u' : M.Tm (M.ext X A') T'}
    (h : TmH M u' (M.subTm u (liftE (C.id X) (swapE eA)))) :
    TmH M u (M.subTm u' (extEq M eA)) :=
  TmH.trans (TmH.symm (TmH.subId u))
    (TmH.trans (TmH.subHom u (C.symm (swap_extEq eA))) (TmH.trans (TmH.subComp u _ _) (TmH.sub (TmH.symm h) _)))

/-- η: `liftE p E ∘ ⟨id, q⟩ = id` on `X.A`. -/
def etaHom {A : M.Ty X} {A' : M.Ty (M.ext X A)} (E : M.TyEq A' (M.subTy A (M.p A)))
    (ev : M.TyEq (M.subTy A (M.p A)) A') :
    C.Eq (C.comp (liftE (M.p A) E) (sec M (M.conv ev (M.q A)))) (C.id (M.ext X A)) :=
  homExt
    (C.trans (pComp (liftE_p (M.p A) E) _)
      (C.trans (C.symm (C.assoc _ _ _)) (C.comp_congr (C.refl _) (sec_p _))))
    (TmH.trans (qComp (liftE_q (M.p A) E) _)
      (TmH.trans (sec_q _) (TmH.trans (TmH.conv ev _) (TmH.symm (TmH.subId _)))))

end


section
variable {X Y : C.Obj}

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

/-! ## Composites -/

section
variable {X Y Z W : C.Obj}

/-- `T[σ][τ] = T[σ ∘ τ]`. -/
def subSub (T : M.Ty X) (σ : C.Hom Y X) (τ : C.Hom Z Y) :
    M.TyEq (M.subTy (M.subTy T σ) τ) (M.subTy T (C.comp σ τ)) :=
  M.tySymm (M.subTy_comp T σ τ)

/-- `T'[τ] = T[σ ∘ τ]` from `T' = T[σ]`. -/
def subSubR {T : M.Ty X} {T' : M.Ty Y} {σ : C.Hom Y X} (e : M.TyEq T' (M.subTy T σ))
    (τ : C.Hom Z Y) : M.TyEq (M.subTy T' τ) (M.subTy T (C.comp σ τ)) :=
  M.tyTrans (tySub e τ) (subSub T σ τ)

/-- `(h ∘ p) ∘ σ.T = (h ∘ σ) ∘ p`. -/
def compLift (h : C.Hom X Z) (T : M.Ty X) (σ : C.Hom Y X) :
    C.Eq (C.comp (C.comp h (M.p T)) (lift M σ T)) (C.comp (C.comp h σ) (M.p (M.subTy T σ))) :=
  C.trans (C.symm (C.assoc _ _ _)) (C.trans (C.comp_congr (C.refl h) (lift_p σ T)) (C.assoc _ _ _))

/-- `(h ∘ p) ∘ liftE σ E = (h ∘ σ) ∘ p`. -/
def compLiftE (h : C.Hom X Z) {T : M.Ty X} {T' : M.Ty Y} (σ : C.Hom Y X)
    (E : M.TyEq T' (M.subTy T σ)) :
    C.Eq (C.comp (C.comp h (M.p T)) (liftE σ E)) (C.comp (C.comp h σ) (M.p T')) :=
  C.trans (C.symm (C.assoc _ _ _)) (C.trans (C.comp_congr (C.refl h) (liftE_p σ E)) (C.assoc _ _ _))

/-- `(h ∘ p) ∘ ⟨id, a⟩ = h`. -/
def compSec (h : C.Hom X Z) {T : M.Ty X} (a : M.Tm X T) :
    C.Eq (C.comp (C.comp h (M.p T)) (sec M a)) h :=
  C.trans (C.symm (C.assoc _ _ _)) (C.trans (C.comp_congr (C.refl h) (sec_p a)) (C.comp_id h))

/-- `(h ∘ p) ∘ extEq e = h ∘ p`. -/
def compExtEq (h : C.Hom X Z) {T T' : M.Ty X} (e : M.TyEq T T') :
    C.Eq (C.comp (C.comp h (M.p T')) (extEq M e)) (C.comp h (M.p T)) :=
  C.trans (C.symm (C.assoc _ _ _)) (C.comp_congr (C.refl h) (extEq_p e))

/-- `(h ∘ p) ∘ ⟨σ, a⟩ = h ∘ σ`. -/
def compPair (h : C.Hom X Z) {T : M.Ty X} (σ : C.Hom Y X) (a : M.Tm Y (M.subTy T σ)) :
    C.Eq (C.comp (C.comp h (M.p T)) (M.pair σ a)) (C.comp h σ) :=
  C.trans (C.symm (C.assoc _ _ _)) (C.comp_congr (C.refl h) (M.p_pair σ a))

/-- `T[σ] = T[τ]` for equal morphisms, after collapsing `T[σ₁][σ₂]` to `T[σ₁ ∘ σ₂]`. -/
def subSubHom (T : M.Ty X) (σ : C.Hom Y X) (τ : C.Hom Z Y) {ρ : C.Hom Z X}
    (h : C.Eq (C.comp σ τ) ρ) : M.TyEq (M.subTy (M.subTy T σ) τ) (M.subTy T ρ) :=
  M.tyTrans (subSub T σ τ) (tyHom T h)

/-- `T[p][⟨id, a⟩] = T`. -/
def cstSec {X : C.Obj} (T : M.Ty X) {D : M.Ty X} (a : M.Tm X D) :
    M.TyEq (M.subTy (M.subTy T (M.p D)) (sec M a)) T :=
  M.tyTrans (subSubHom T _ _ (sec_p a)) (M.subTy_id T)

/-- `B = B[⟨p, q⟩]` along `A = A`. -/
def extEqRefl {A : M.Ty X} (B : M.Ty (M.ext X A)) (e : M.TyEq A A) :
    M.TyEq B (M.subTy B (extEq M e)) :=
  M.tyTrans (M.tySymm (M.subTy_id B)) (tyHom B (C.symm (extEq_id e)))

/-- `⟨id, a⟩ ∘ σ = σ.A ∘ ⟨id, a'⟩` for `a' = a[σ]`. -/
def secStep (σ : C.Hom Y X) {A : M.Ty X} {A' : M.Ty Y} (E : M.TyEq A' (M.subTy A σ))
    {a : M.Tm X A} {a' : M.Tm Y A'} (ha : TmH M a' (M.subTm a σ)) :
    C.Eq (C.comp (sec M a) σ) (C.comp (liftE σ E) (sec M a')) :=
  homExt
    (C.trans (pComp (sec_p a) σ) (C.trans (C.id_comp σ) (C.symm (C.trans (pComp (liftE_p σ E) _)
      (C.trans (C.symm (C.assoc _ _ _)) (C.trans (C.comp_congr (C.refl σ) (sec_p a')) (C.comp_id σ)))))))
    (TmH.trans (qComp (sec_q a) σ)
      (TmH.symm (TmH.trans (qComp (liftE_q σ E) _) (TmH.trans (sec_q a') ha))))

/-- `T[a][σ] = T'[a']` for `T' = T[σ.A]` and `a' = a[σ]`. -/
def secStepTy (σ : C.Hom Y X) {A : M.Ty X} {A' : M.Ty Y} (E : M.TyEq A' (M.subTy A σ))
    {T : M.Ty (M.ext X A)} {T' : M.Ty (M.ext Y A')} (eT : M.TyEq T' (M.subTy T (liftE σ E)))
    {a : M.Tm X A} {a' : M.Tm Y A'} (ha : TmH M a' (M.subTm a σ)) :
    M.TyEq (M.subTy (M.subTy T (sec M a)) σ) (M.subTy T' (sec M a')) :=
  M.tyTrans (subSubHom T _ σ (secStep σ E ha)) (M.tySymm (M.tyTrans (tySub eT _) (subSub T _ _)))

/-- `σ.A ∘ τ.A' = (σ ∘ τ).A`. -/
def liftE_comp {Z : C.Obj} (σ : C.Hom Y X) (τ : C.Hom Z Y) {A : M.Ty X} {A' : M.Ty Y}
    {A'' : M.Ty Z} (E : M.TyEq A' (M.subTy A σ)) (E' : M.TyEq A'' (M.subTy A' τ))
    (E'' : M.TyEq A'' (M.subTy A (C.comp σ τ))) :
    C.Eq (C.comp (liftE σ E) (liftE τ E')) (liftE (C.comp σ τ) E'') :=
  homExt
    (C.trans (pComp (liftE_p σ E) _) (C.trans (C.symm (C.assoc _ _ _))
      (C.trans (C.comp_congr (C.refl σ) (liftE_p τ E'))
        (C.trans (C.assoc _ _ _) (C.symm (liftE_p _ E''))))))
    (TmH.trans (qComp (liftE_q σ E) _) (TmH.trans (liftE_q τ E') (TmH.symm (liftE_q _ E''))))

/-- `σ.A = liftE σ` along `A[σ] = A[σ]`. -/
def lift_liftE (σ : C.Hom Y X) (A : M.Ty X) : C.Eq (lift M σ A) (liftE σ (M.tyRefl _)) :=
  C.symm (C.trans (liftE_lift σ _) (C.trans (C.comp_congr (C.refl _) (extEq_id _)) (C.comp_id _)))

/-- `liftE id` along `A = A[id]` is the identity. -/
def liftE_idE {A : M.Ty X} (E : M.TyEq A (M.subTy A (C.id X))) : C.Eq (liftE (C.id X) E) (C.id _) :=
  homExt (C.trans (liftE_p _ E) (C.trans (C.id_comp _) (C.symm (C.comp_id _))))
    (TmH.trans (liftE_q _ E) (TmH.symm (TmH.subId _)))

/-- `liftE id E` and `liftE id E'` are inverse, for `A' = A` and `A = A'`. -/
def liftE_id_inv {A A' : M.Ty X} (E : M.TyEq A' (M.subTy A (C.id X)))
    (E' : M.TyEq A (M.subTy A' (C.id X))) :
    C.Eq (C.comp (liftE (C.id X) E) (liftE (C.id X) E')) (C.id (M.ext X A)) :=
  C.trans (liftE_comp _ _ E E' (M.tyTrans E' (subSubR E _)))
    (C.trans (liftE_congr (C.id_comp _) _ (M.tySymm (M.subTy_id A))) (liftE_idE _))

/-- Liftings along a commuting square `ρ ∘ τ = σ ∘ ρ'`: `σ.A ∘ ρ'.A' = ρ.A ∘ τ.A[ρ]`. -/
def liftSquare {X Y Z Z' : C.Obj} {σ : C.Hom Y X} {ρ : C.Hom Z X} {ρ' : C.Hom Z' Y}
    {τ : C.Hom Z' Z} (hsq : C.Eq (C.comp ρ τ) (C.comp σ ρ')) {A : M.Ty X} {A' : M.Ty Y}
    (eA : M.TyEq A' (M.subTy A σ)) (E : M.TyEq (M.subTy A' ρ') (M.subTy (M.subTy A ρ) τ)) :
    C.Eq (C.comp (liftE σ eA) (lift M ρ' A')) (C.comp (lift M ρ A) (liftE τ E)) :=
  homExt
    (C.trans (C.trans (C.assoc _ _ _) (C.comp_congr (liftE_p σ eA) (C.refl _)))
      (C.trans (C.symm (C.assoc _ _ _)) (C.trans (C.comp_congr (C.refl σ) (lift_p ρ' A'))
        (C.trans (C.assoc _ _ _) (C.symm (C.trans (C.trans (C.assoc _ _ _)
          (C.comp_congr (lift_p ρ A) (C.refl _))) (C.trans (compLiftE ρ τ E)
            (C.comp_congr hsq (C.refl _)))))))))
    (TmH.trans (TmH.subComp _ _ _) (TmH.trans (TmH.sub (liftE_q σ eA) _)
      (TmH.trans (lift_q ρ' A') (TmH.symm (TmH.trans (TmH.subComp _ _ _)
        (TmH.trans (TmH.sub (lift_q ρ A) _) (liftE_q τ E)))))))

/-- The type equality of `liftSquare`. -/
def liftSquareTy {X Y Z Z' : C.Obj} {σ : C.Hom Y X} {ρ : C.Hom Z X} {ρ' : C.Hom Z' Y}
    {τ : C.Hom Z' Z} (hsq : C.Eq (C.comp ρ τ) (C.comp σ ρ')) {A : M.Ty X} {A' : M.Ty Y}
    (eA : M.TyEq A' (M.subTy A σ)) : M.TyEq (M.subTy A' ρ') (M.subTy (M.subTy A ρ) τ) :=
  M.tyTrans (subSubR eA ρ') (M.tySymm (subSubHom A ρ τ hsq))

end

end TTinZFC.Coherence
