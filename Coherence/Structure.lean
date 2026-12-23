import TTinZFC.Struct
/-!
# A universe and Π-types in a category with families

For an `ECwF` (`Struct.lean`), the structure `UPi` of a universe `U` with decoding `El`, of
Π-types with `λ` and application, and of a code `π` for Π in `U`. Every operation takes
well-typed arguments. The laws are β, η, congruence and stability under substitution. Since the
equality of types is only an equivalence, a law between terms of types that are only equal is
stated with the heterogeneous equality `TmH`: there is an equality of the types along which the
terms are equal.
-/

namespace TTinZFC.Coherence

universe u v w u' v' w'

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

/-- A universe `U` with `El`, Π-types, and a code `π` for Π in `U`. -/
structure UPi where
  /-- The universe. -/
  U (Γ : C.Obj) : M.Ty Γ
  /-- `U[σ] = U`. -/
  U_sub {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) : M.TyEq (M.subTy (U Γ) σ) (U Δ)
  /-- The type of the elements of a code. -/
  El {Γ : C.Obj} : M.Tm Γ (U Γ) → M.Ty Γ
  /-- `El` respects equality. -/
  El_congr {Γ : C.Obj} {a b : M.Tm Γ (U Γ)} : M.TmEq a b → M.TyEq (El a) (El b)
  /-- `(El a)[σ] = El (a[σ])`. -/
  El_sub {Γ Δ : C.Obj} (a : M.Tm Γ (U Γ)) (σ : C.Hom Δ Γ) :
    M.TyEq (M.subTy (El a) σ) (El (M.conv (U_sub σ) (M.subTm a σ)))
  /-- `Π A B`, for `B` over `Γ.A`. -/
  Pi {Γ : C.Obj} (A : M.Ty Γ) : M.Ty (M.ext Γ A) → M.Ty Γ
  /-- `Π` respects equality: `A = A'` and `B = B'` over `Γ.A`. -/
  Pi_congr {Γ : C.Obj} {A A' : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {B' : M.Ty (M.ext Γ A')}
    (e : M.TyEq A A') : M.TyEq B (M.subTy B' (extEq M e)) → M.TyEq (Pi A B) (Pi A' B')
  /-- `(Π A B)[σ] = Π A[σ] B[σ.A]`. -/
  Pi_sub {Γ Δ : C.Obj} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) (σ : C.Hom Δ Γ) :
    M.TyEq (M.subTy (Pi A B) σ) (Pi (M.subTy A σ) (M.subTy B (lift M σ A)))
  /-- `λ`. -/
  lam {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} : M.Tm (M.ext Γ A) B → M.Tm Γ (Pi A B)
  /-- Application, `f a : B[a]`. -/
  app {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} :
    M.Tm Γ (Pi A B) → (a : M.Tm Γ A) → M.Tm Γ (M.subTy B (sec M a))
  /-- `λ` respects equality. -/
  lam_congr {Γ : C.Obj} {A A' : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {B' : M.Ty (M.ext Γ A')}
    {t : M.Tm (M.ext Γ A) B} {t' : M.Tm (M.ext Γ A') B'} (e : M.TyEq A A') :
    TmH M t (M.subTm t' (extEq M e)) → TmH M (lam t) (lam t')
  /-- Application respects equality. -/
  app_congr {Γ : C.Obj} {A A' : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {B' : M.Ty (M.ext Γ A')}
    {f : M.Tm Γ (Pi A B)} {f' : M.Tm Γ (Pi A' B')} {a : M.Tm Γ A} {a' : M.Tm Γ A'}
    (e : M.TyEq A A') : M.TyEq B (M.subTy B' (extEq M e)) → TmH M f f' → TmH M a a' →
    TmH M (app f a) (app f' a')
  /-- `(λ t)[σ] = λ (t[σ.A])`. -/
  lam_sub {Γ Δ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (t : M.Tm (M.ext Γ A) B)
    (σ : C.Hom Δ Γ) : TmH M (M.subTm (lam t) σ) (lam (M.subTm t (lift M σ A)))
  /-- `(f a)[σ] = f[σ] a[σ]`. -/
  app_sub {Γ Δ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f : M.Tm Γ (Pi A B))
    (a : M.Tm Γ A) (σ : C.Hom Δ Γ) :
    TmH M (M.subTm (app f a) σ) (app (M.conv (Pi_sub A B σ) (M.subTm f σ)) (M.subTm a σ))
  /-- β: `(λ t) a = t[a]`. -/
  beta {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (t : M.Tm (M.ext Γ A) B) (a : M.Tm Γ A) :
    M.TmEq (app (lam t) a) (M.subTm t (sec M a))
  /-- η: `f = λ t` when `t` is `f[p] q`. -/
  eta {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (f : M.Tm Γ (Pi A B))
    (t : M.Tm (M.ext Γ A) B) :
    TmH M t (app (M.conv (Pi_sub A B (M.p A)) (M.subTm f (M.p A))) (M.q A)) → TmH M (lam t) f
  /-- The code of `Π (El a) (El b)` in `U`. -/
  pi {Γ : C.Obj} (a : M.Tm Γ (U Γ)) : M.Tm (M.ext Γ (El a)) (U _) → M.Tm Γ (U Γ)
  /-- `El (π a b) = Π (El a) (El b)`. -/
  El_pi {Γ : C.Obj} (a : M.Tm Γ (U Γ)) (b : M.Tm (M.ext Γ (El a)) (U _)) :
    M.TyEq (El (pi a b)) (Pi (El a) (El b))
  /-- `π` respects equality. -/
  pi_congr {Γ : C.Obj} {a a' : M.Tm Γ (U Γ)} {b : M.Tm (M.ext Γ (El a)) (U _)}
    {b' : M.Tm (M.ext Γ (El a')) (U _)} (e : M.TmEq a a') :
    TmH M b (M.subTm b' (extEq M (El_congr e))) → M.TmEq (pi a b) (pi a' b')
  /-- `(π a b)[σ] = π a[σ] b[σ.El a]`. -/
  pi_sub {Γ Δ : C.Obj} (a : M.Tm Γ (U Γ)) (b : M.Tm (M.ext Γ (El a)) (U _)) (σ : C.Hom Δ Γ) :
    TmH M (M.subTm (pi a b) σ)
      (pi (M.conv (U_sub σ) (M.subTm a σ))
        (M.conv (U_sub _) (M.subTm b (C.comp (lift M σ (El a)) (extEq M (M.tySymm (El_sub a σ)))))))

end TTinZFC.Coherence
