/-!
# Categories with families, up to an equivalence

The structures here do not mention ZFC.

* An E-category (`ECat`) is a category whose homs carry an equivalence `Eq`. The equivalence is
  data (`Type`-valued), and the laws of a category hold up to it. Composition respects it.
* A category with families over an E-category (`ECwF`) has types `Ty Γ` with an equivalence
  `TyEq`, and terms `Tm Γ A` with an equivalence `TmEq`. There are reindexing of types and terms,
  the conversion of a term along equal types (`conv`), a terminal object, and the extension `Γ.A`
  with `p`, `q` and pairing. The laws hold up to the equivalences, and every operation respects
  them. A law between terms of types that are only equal is stated with `conv`.

`Cat.lean` and `CwF.lean` give an instance (`CwF.setsCat`, `CwF.sets`): objects are the
ZFC-definable sets, and the equivalences are ZFC theorems that two formulas have the same values.
-/

namespace TTinZFC

universe u v w u' v' w'

/-- A category whose homs carry an equivalence `Eq`, with the laws up to `Eq`. -/
structure ECat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  Eq : {X Y : Obj} → Hom X Y → Hom X Y → Type w
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  refl {X Y : Obj} (f : Hom X Y) : Eq f f
  symm {X Y : Obj} {f g : Hom X Y} : Eq f g → Eq g f
  trans {X Y : Obj} {f g h : Hom X Y} : Eq f g → Eq g h → Eq f h
  id_comp {X Y : Obj} (f : Hom X Y) : Eq (comp (id Y) f) f
  comp_id {X Y : Obj} (f : Hom X Y) : Eq (comp f (id X)) f
  assoc {X Y Z W : Obj} (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y) :
    Eq (comp h (comp g f)) (comp (comp h g) f)
  comp_congr {X Y Z : Obj} {g g' : Hom Y Z} {f f' : Hom X Y} :
    Eq g g' → Eq f f' → Eq (comp g f) (comp g' f')

/-- A category with families over the E-category `C`, with the laws up to the equivalences. -/
structure ECwF (C : ECat.{u, v, w}) where
  /-- Types over `Γ`, and their equivalence. -/
  Ty : C.Obj → Type u'
  TyEq {Γ : C.Obj} : Ty Γ → Ty Γ → Type w'
  /-- Terms of `A`, and their equivalence. -/
  Tm : (Γ : C.Obj) → Ty Γ → Type v'
  TmEq {Γ : C.Obj} {A : Ty Γ} : Tm Γ A → Tm Γ A → Type w'
  tyRefl {Γ : C.Obj} (A : Ty Γ) : TyEq A A
  tySymm {Γ : C.Obj} {A B : Ty Γ} : TyEq A B → TyEq B A
  tyTrans {Γ : C.Obj} {A B D : Ty Γ} : TyEq A B → TyEq B D → TyEq A D
  tmRefl {Γ : C.Obj} {A : Ty Γ} (t : Tm Γ A) : TmEq t t
  tmSymm {Γ : C.Obj} {A : Ty Γ} {t s : Tm Γ A} : TmEq t s → TmEq s t
  tmTrans {Γ : C.Obj} {A : Ty Γ} {t s r : Tm Γ A} : TmEq t s → TmEq s r → TmEq t r
  /-- Reindexing `A[σ]` and `t[σ]`. -/
  subTy {Γ Δ : C.Obj} : Ty Γ → C.Hom Δ Γ → Ty Δ
  subTm {Γ Δ : C.Obj} {A : Ty Γ} : Tm Γ A → (σ : C.Hom Δ Γ) → Tm Δ (subTy A σ)
  /-- A term of `A` is a term of an equal type `B`. -/
  conv {Γ : C.Obj} {A B : Ty Γ} : TyEq A B → Tm Γ A → Tm Γ B
  /-- `A[id] = A`, `A[σ ∘ τ] = A[σ][τ]`, and the same for terms. -/
  subTy_id {Γ : C.Obj} (A : Ty Γ) : TyEq (subTy A (C.id Γ)) A
  subTy_comp {Γ Δ Θ : C.Obj} (A : Ty Γ) (σ : C.Hom Δ Γ) (τ : C.Hom Θ Δ) :
    TyEq (subTy A (C.comp σ τ)) (subTy (subTy A σ) τ)
  subTm_id {Γ : C.Obj} {A : Ty Γ} (t : Tm Γ A) : TmEq (conv (subTy_id A) (subTm t (C.id Γ))) t
  subTm_comp {Γ Δ Θ : C.Obj} {A : Ty Γ} (t : Tm Γ A) (σ : C.Hom Δ Γ) (τ : C.Hom Θ Δ) :
    TmEq (conv (subTy_comp A σ τ) (subTm t (C.comp σ τ))) (subTm (subTm t σ) τ)
  /-- Conversion along `A = A` is the identity; conversions compose; conversion respects `TmEq`. -/
  conv_refl {Γ : C.Obj} {A : Ty Γ} (e : TyEq A A) (t : Tm Γ A) : TmEq (conv e t) t
  conv_trans {Γ : C.Obj} {A B D : Ty Γ} (e : TyEq A B) (e' : TyEq B D) (t : Tm Γ A) :
    TmEq (conv e' (conv e t)) (conv (tyTrans e e') t)
  conv_congr {Γ : C.Obj} {A B : Ty Γ} (e : TyEq A B) {t s : Tm Γ A} :
    TmEq t s → TmEq (conv e t) (conv e s)
  /-- Reindexing respects the equivalences. -/
  subTy_congr {Γ Δ : C.Obj} {A A' : Ty Γ} {σ σ' : C.Hom Δ Γ} :
    TyEq A A' → C.Eq σ σ' → TyEq (subTy A σ) (subTy A' σ')
  subTm_congr {Γ Δ : C.Obj} {A : Ty Γ} {t s : Tm Γ A} {σ σ' : C.Hom Δ Γ} (e : TmEq t s)
    (eσ : C.Eq σ σ') : TmEq (conv (subTy_congr (tyRefl A) eσ) (subTm t σ)) (subTm s σ')
  /-- Conversion commutes with reindexing. This does not follow from the other laws: they hold
  in a model in which conversion between types of different flags negates the terms over a set
  with at most one element, and is the identity otherwise. -/
  conv_sub {Γ Δ : C.Obj} {A B : Ty Γ} (e : TyEq A B) (t : Tm Γ A) (σ : C.Hom Δ Γ) :
    TmEq (subTm (conv e t) σ) (conv (subTy_congr e (C.refl σ)) (subTm t σ))
  /-- The empty context: a terminal object. -/
  one : C.Obj
  bang (X : C.Obj) : C.Hom X one
  bang_uniq {X : C.Obj} (f : C.Hom X one) : C.Eq f (bang X)
  /-- The extension `Γ.A`, with `p : Γ.A → Γ`, `q : A[p]` and `⟨σ, a⟩ : Δ → Γ.A`. -/
  ext (Γ : C.Obj) : Ty Γ → C.Obj
  p {Γ : C.Obj} (A : Ty Γ) : C.Hom (ext Γ A) Γ
  q {Γ : C.Obj} (A : Ty Γ) : Tm (ext Γ A) (subTy A (p A))
  pair {Γ Δ : C.Obj} {A : Ty Γ} (σ : C.Hom Δ Γ) : Tm Δ (subTy A σ) → C.Hom Δ (ext Γ A)
  /-- `p ∘ ⟨σ, a⟩ = σ`. -/
  p_pair {Γ Δ : C.Obj} {A : Ty Γ} (σ : C.Hom Δ Γ) (a : Tm Δ (subTy A σ)) :
    C.Eq (C.comp (p A) (pair σ a)) σ
  /-- `q[⟨σ, a⟩] = a`, along `A[p][⟨σ, a⟩] = A[p ∘ ⟨σ, a⟩] = A[σ]`. -/
  q_pair {Γ Δ : C.Obj} {A : Ty Γ} (σ : C.Hom Δ Γ) (a : Tm Δ (subTy A σ)) :
    TmEq (conv (tyTrans (tySymm (subTy_comp A (p A) (pair σ a)))
      (subTy_congr (tyRefl A) (p_pair σ a))) (subTm (q A) (pair σ a))) a
  /-- `⟨p, q⟩ = id`. -/
  pair_pq {Γ : C.Obj} (A : Ty Γ) : C.Eq (pair (p A) (q A)) (C.id (ext Γ A))
  /-- `⟨σ, a⟩ ∘ τ = ⟨σ ∘ τ, a[τ]⟩`. -/
  pair_comp {Γ Δ Θ : C.Obj} {A : Ty Γ} (σ : C.Hom Δ Γ) (a : Tm Δ (subTy A σ))
    (τ : C.Hom Θ Δ) :
    C.Eq (C.comp (pair σ a) τ) (pair (C.comp σ τ) (conv (tySymm (subTy_comp A σ τ)) (subTm a τ)))
  /-- Pairing respects the equivalences. -/
  pair_congr {Γ Δ : C.Obj} {A : Ty Γ} {σ σ' : C.Hom Δ Γ} {a : Tm Δ (subTy A σ)}
    {a' : Tm Δ (subTy A σ')} (eσ : C.Eq σ σ') :
    TmEq (conv (subTy_congr (tyRefl A) eσ) a) a' → C.Eq (pair σ a) (pair σ' a')

end TTinZFC
