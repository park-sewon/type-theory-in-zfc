import Coherence.Laws
/-!
# The type formers in a category with families

For an `ECwF` (`Struct.lean`), the structure `Formers` of the type formers of the type theory:
a universe `U` with decoding `El`; `Π`, `0`, `1`, `2`, `Σ`, `Id`, a universe `Prop` of
propositions with `PLift` and `∀`, and `W` with `sup`; and their codes in `U`. `TTModel` adds the
recursion on `W`. Every operation takes well-typed arguments.

The laws are β, η, congruence and stability under substitution, for `Id` reflection and
uniqueness, and for `Prop` proof irrelevance. Since the equality of types is only an equivalence,
a law between terms of types that are only equal is stated with the heterogeneous equality `TmH`.
Congruence for an operation that binds a variable is along `extEq`: `B = B'` over `Γ.A` means
`B = B'[⟨p, q⟩]` for `⟨p, q⟩ : Γ.A → Γ.A'`. Stability under substitution is stated with the
lifting `σ.A = ⟨σ ∘ p, q⟩`. For an operation whose arguments have types that depend on other
arguments (`pair`, `ite`, `sup`, `exf`, the recursion), it is stated for all arguments that are
equal to the reindexed ones, so that no conversion of the arguments has to be written.
-/

namespace TTinZFC.Coherence

universe u v w u' v' w'

variable {C : ECat.{u, v, w}} (M : ECwF.{u, v, w, u', v', w'} C)

/-- The type formers of the type theory, with their codes in `U`. -/
structure Formers where
  -- The universe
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
  -- Π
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
  -- 0
  /-- The empty type. -/
  Empty (Γ : C.Obj) : M.Ty Γ
  /-- `0[σ] = 0`. -/
  Empty_sub {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) : M.TyEq (M.subTy (Empty Γ) σ) (Empty Δ)
  /-- The elimination, into any type. -/
  abort {Γ : C.Obj} (T : M.Ty Γ) : M.Tm Γ (Empty Γ) → M.Tm Γ T
  /-- `abort` respects equality. -/
  abort_congr {Γ : C.Obj} {T T' : M.Ty Γ} {t t' : M.Tm Γ (Empty Γ)} :
    M.TyEq T T' → M.TmEq t t' → TmH M (abort T t) (abort T' t')
  /-- `(abort T t)[σ] = abort T[σ] t[σ]`. -/
  abort_sub {Γ Δ : C.Obj} (T : M.Ty Γ) (t : M.Tm Γ (Empty Γ)) (σ : C.Hom Δ Γ) :
    TmH M (M.subTm (abort T t) σ) (abort (M.subTy T σ) (M.conv (Empty_sub σ) (M.subTm t σ)))
  /-- The code of `0`. -/
  emptyU (Γ : C.Obj) : M.Tm Γ (U Γ)
  El_empty (Γ : C.Obj) : M.TyEq (El (emptyU Γ)) (Empty Γ)
  emptyU_sub {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) : TmH M (M.subTm (emptyU Γ) σ) (emptyU Δ)
  -- 1
  /-- The unit type, with `⋆` and η. -/
  Unit (Γ : C.Obj) : M.Ty Γ
  Unit_sub {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) : M.TyEq (M.subTy (Unit Γ) σ) (Unit Δ)
  star (Γ : C.Obj) : M.Tm Γ (Unit Γ)
  unit_eta {Γ : C.Obj} (t : M.Tm Γ (Unit Γ)) : M.TmEq t (star Γ)
  /-- The code of `1`. -/
  unitU (Γ : C.Obj) : M.Tm Γ (U Γ)
  El_unit (Γ : C.Obj) : M.TyEq (El (unitU Γ)) (Unit Γ)
  unitU_sub {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) : TmH M (M.subTm (unitU Γ) σ) (unitU Δ)
  -- 2
  /-- The booleans, with `tt`, `ff` and `ite`, whose motive `T` is over `Γ.2`. -/
  Bool (Γ : C.Obj) : M.Ty Γ
  Bool_sub {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) : M.TyEq (M.subTy (Bool Γ) σ) (Bool Δ)
  tt (Γ : C.Obj) : M.Tm Γ (Bool Γ)
  ff (Γ : C.Obj) : M.Tm Γ (Bool Γ)
  tt_sub {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) : TmH M (M.subTm (tt Γ) σ) (tt Δ)
  ff_sub {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) : TmH M (M.subTm (ff Γ) σ) (ff Δ)
  ite {Γ : C.Obj} (T : M.Ty (M.ext Γ (Bool Γ))) (c : M.Tm Γ (Bool Γ))
    (t : M.Tm Γ (M.subTy T (sec M (tt Γ)))) (e : M.Tm Γ (M.subTy T (sec M (ff Γ)))) :
    M.Tm Γ (M.subTy T (sec M c))
  /-- `ite` respects equality. -/
  ite_congr {Γ : C.Obj} {T T' : M.Ty (M.ext Γ (Bool Γ))} {c c' : M.Tm Γ (Bool Γ)}
    {t : M.Tm Γ (M.subTy T (sec M (tt Γ)))} {t' : M.Tm Γ (M.subTy T' (sec M (tt Γ)))}
    {e : M.Tm Γ (M.subTy T (sec M (ff Γ)))} {e' : M.Tm Γ (M.subTy T' (sec M (ff Γ)))} :
    M.TyEq T T' → M.TmEq c c' → TmH M t t' → TmH M e e' → TmH M (ite T c t e) (ite T' c' t' e')
  /-- `(ite T c t e)[σ] = ite T[σ.2] c' t' e'` for `c' = c[σ]`, `t' = t[σ]` and `e' = e[σ]`. -/
  ite_sub {Γ Δ : C.Obj} {T : M.Ty (M.ext Γ (Bool Γ))} {c : M.Tm Γ (Bool Γ)}
    {t : M.Tm Γ (M.subTy T (sec M (tt Γ)))} {e : M.Tm Γ (M.subTy T (sec M (ff Γ)))}
    (σ : C.Hom Δ Γ) {c' : M.Tm Δ (Bool Δ)}
    {t' : M.Tm Δ (M.subTy (M.subTy T (liftE σ (M.tySymm (Bool_sub σ)))) (sec M (tt Δ)))}
    {e' : M.Tm Δ (M.subTy (M.subTy T (liftE σ (M.tySymm (Bool_sub σ)))) (sec M (ff Δ)))} :
    TmH M c' (M.subTm c σ) → TmH M t' (M.subTm t σ) → TmH M e' (M.subTm e σ) →
    TmH M (ite (M.subTy T (liftE σ (M.tySymm (Bool_sub σ)))) c' t' e') (M.subTm (ite T c t e) σ)
  /-- β: `ite T tt t e = t` and `ite T ff t e = e`. -/
  ite_tt {Γ : C.Obj} (T : M.Ty (M.ext Γ (Bool Γ))) (t : M.Tm Γ (M.subTy T (sec M (tt Γ))))
    (e : M.Tm Γ (M.subTy T (sec M (ff Γ)))) : M.TmEq (ite T (tt Γ) t e) t
  ite_ff {Γ : C.Obj} (T : M.Ty (M.ext Γ (Bool Γ))) (t : M.Tm Γ (M.subTy T (sec M (tt Γ))))
    (e : M.Tm Γ (M.subTy T (sec M (ff Γ)))) : M.TmEq (ite T (ff Γ) t e) e
  /-- The code of `2`. -/
  boolU (Γ : C.Obj) : M.Tm Γ (U Γ)
  El_bool (Γ : C.Obj) : M.TyEq (El (boolU Γ)) (Bool Γ)
  boolU_sub {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) : TmH M (M.subTm (boolU Γ) σ) (boolU Δ)
  -- Σ
  /-- `Σ A B`, for `B` over `Γ.A`. -/
  Sig {Γ : C.Obj} (A : M.Ty Γ) : M.Ty (M.ext Γ A) → M.Ty Γ
  Sig_congr {Γ : C.Obj} {A A' : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {B' : M.Ty (M.ext Γ A')}
    (e : M.TyEq A A') : M.TyEq B (M.subTy B' (extEq M e)) → M.TyEq (Sig A B) (Sig A' B')
  Sig_sub {Γ Δ : C.Obj} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) (σ : C.Hom Δ Γ) :
    M.TyEq (M.subTy (Sig A B) σ) (Sig (M.subTy A σ) (M.subTy B (lift M σ A)))
  /-- Pairs, `⟨a, b⟩` for `b : B[a]`, and the projections. -/
  pair {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (a : M.Tm Γ A) :
    M.Tm Γ (M.subTy B (sec M a)) → M.Tm Γ (Sig A B)
  fst {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} : M.Tm Γ (Sig A B) → M.Tm Γ A
  snd {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (p : M.Tm Γ (Sig A B)) :
    M.Tm Γ (M.subTy B (sec M (fst p)))
  pair_congr {Γ : C.Obj} {A A' : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {B' : M.Ty (M.ext Γ A')}
    {a : M.Tm Γ A} {a' : M.Tm Γ A'} {b : M.Tm Γ (M.subTy B (sec M a))}
    {b' : M.Tm Γ (M.subTy B' (sec M a'))} (e : M.TyEq A A') :
    M.TyEq B (M.subTy B' (extEq M e)) → TmH M a a' → TmH M b b' → TmH M (pair a b) (pair a' b')
  fst_congr {Γ : C.Obj} {A A' : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {B' : M.Ty (M.ext Γ A')}
    {p : M.Tm Γ (Sig A B)} {p' : M.Tm Γ (Sig A' B')} (e : M.TyEq A A') :
    M.TyEq B (M.subTy B' (extEq M e)) → TmH M p p' → TmH M (fst p) (fst p')
  snd_congr {Γ : C.Obj} {A A' : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {B' : M.Ty (M.ext Γ A')}
    {p : M.Tm Γ (Sig A B)} {p' : M.Tm Γ (Sig A' B')} (e : M.TyEq A A') :
    M.TyEq B (M.subTy B' (extEq M e)) → TmH M p p' → TmH M (snd p) (snd p')
  /-- `⟨a, b⟩[σ] = ⟨a', b'⟩` for `a' = a[σ]` and `b' = b[σ]`. -/
  pair_sub {Γ Δ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {a : M.Tm Γ A}
    {b : M.Tm Γ (M.subTy B (sec M a))} (σ : C.Hom Δ Γ) {a' : M.Tm Δ (M.subTy A σ)}
    {b' : M.Tm Δ (M.subTy (M.subTy B (lift M σ A)) (sec M a'))} :
    TmH M a' (M.subTm a σ) → TmH M b' (M.subTm b σ) → TmH M (pair a' b') (M.subTm (pair a b) σ)
  fst_sub {Γ Δ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (p : M.Tm Γ (Sig A B))
    (σ : C.Hom Δ Γ) : TmH M (M.subTm (fst p) σ) (fst (M.conv (Sig_sub A B σ) (M.subTm p σ)))
  snd_sub {Γ Δ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (p : M.Tm Γ (Sig A B))
    (σ : C.Hom Δ Γ) : TmH M (M.subTm (snd p) σ) (snd (M.conv (Sig_sub A B σ) (M.subTm p σ)))
  /-- β and η. -/
  fstB {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (a : M.Tm Γ A)
    (b : M.Tm Γ (M.subTy B (sec M a))) : M.TmEq (fst (pair a b)) a
  sndB {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (a : M.Tm Γ A)
    (b : M.Tm Γ (M.subTy B (sec M a))) : TmH M (snd (pair a b)) b
  sig_eta {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (p : M.Tm Γ (Sig A B)) :
    M.TmEq (pair (fst p) (snd p)) p
  /-- The code of `Σ (El a) (El b)` in `U`. -/
  sig {Γ : C.Obj} (a : M.Tm Γ (U Γ)) : M.Tm (M.ext Γ (El a)) (U _) → M.Tm Γ (U Γ)
  El_sig {Γ : C.Obj} (a : M.Tm Γ (U Γ)) (b : M.Tm (M.ext Γ (El a)) (U _)) :
    M.TyEq (El (sig a b)) (Sig (El a) (El b))
  sig_congr {Γ : C.Obj} {a a' : M.Tm Γ (U Γ)} {b : M.Tm (M.ext Γ (El a)) (U _)}
    {b' : M.Tm (M.ext Γ (El a')) (U _)} (e : M.TmEq a a') :
    TmH M b (M.subTm b' (extEq M (El_congr e))) → M.TmEq (sig a b) (sig a' b')
  sig_sub {Γ Δ : C.Obj} (a : M.Tm Γ (U Γ)) (b : M.Tm (M.ext Γ (El a)) (U _)) (σ : C.Hom Δ Γ) :
    TmH M (M.subTm (sig a b) σ)
      (sig (M.conv (U_sub σ) (M.subTm a σ))
        (M.conv (U_sub _) (M.subTm b (C.comp (lift M σ (El a)) (extEq M (M.tySymm (El_sub a σ)))))))
  -- Id
  /-- `Id A a b`. -/
  Id {Γ : C.Obj} {A : M.Ty Γ} : M.Tm Γ A → M.Tm Γ A → M.Ty Γ
  Id_congr {Γ : C.Obj} {A A' : M.Ty Γ} {a b : M.Tm Γ A} {a' b' : M.Tm Γ A'} :
    M.TyEq A A' → TmH M a a' → TmH M b b' → M.TyEq (Id a b) (Id a' b')
  Id_sub {Γ Δ : C.Obj} {A : M.Ty Γ} (a b : M.Tm Γ A) (σ : C.Hom Δ Γ) :
    M.TyEq (M.subTy (Id a b) σ) (Id (M.subTm a σ) (M.subTm b σ))
  refl {Γ : C.Obj} {A : M.Ty Γ} (a : M.Tm Γ A) : M.Tm Γ (Id a a)
  /-- Reflection: an element of `Id A a b` gives `a = b`. -/
  reflect {Γ : C.Obj} {A : M.Ty Γ} {a b : M.Tm Γ A} : M.Tm Γ (Id a b) → M.TmEq a b
  /-- Uniqueness: every element of `Id A a b` is `refl`. -/
  uip {Γ : C.Obj} {A : M.Ty Γ} {a b : M.Tm Γ A} (p : M.Tm Γ (Id a b)) : TmH M p (refl a)
  /-- The code of `Id (El a) x y` in `U`. -/
  idU {Γ : C.Obj} (a : M.Tm Γ (U Γ)) : M.Tm Γ (El a) → M.Tm Γ (El a) → M.Tm Γ (U Γ)
  El_id {Γ : C.Obj} (a : M.Tm Γ (U Γ)) (x y : M.Tm Γ (El a)) : M.TyEq (El (idU a x y)) (Id x y)
  idU_congr {Γ : C.Obj} {a a' : M.Tm Γ (U Γ)} {x y : M.Tm Γ (El a)} {x' y' : M.Tm Γ (El a')} :
    M.TmEq a a' → TmH M x x' → TmH M y y' → M.TmEq (idU a x y) (idU a' x' y')
  idU_sub {Γ Δ : C.Obj} (a : M.Tm Γ (U Γ)) (x y : M.Tm Γ (El a)) (σ : C.Hom Δ Γ) :
    TmH M (M.subTm (idU a x y) σ)
      (idU (M.conv (U_sub σ) (M.subTm a σ)) (M.conv (El_sub a σ) (M.subTm x σ))
        (M.conv (El_sub a σ) (M.subTm y σ)))
  -- Prop
  /-- The universe of propositions. -/
  PropT (Γ : C.Obj) : M.Ty Γ
  PropT_sub {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) : M.TyEq (M.subTy (PropT Γ) σ) (PropT Δ)
  /-- The code of `Prop`. -/
  propU (Γ : C.Obj) : M.Tm Γ (U Γ)
  El_prop (Γ : C.Obj) : M.TyEq (El (propU Γ)) (PropT Γ)
  propU_sub {Γ Δ : C.Obj} (σ : C.Hom Δ Γ) : TmH M (M.subTm (propU Γ) σ) (propU Δ)
  /-- The code of the type of the proofs of a proposition. -/
  PLift {Γ : C.Obj} : M.Tm Γ (PropT Γ) → M.Tm Γ (U Γ)
  plift_congr {Γ : C.Obj} {P P' : M.Tm Γ (PropT Γ)} : M.TmEq P P' → M.TmEq (PLift P) (PLift P')
  plift_sub {Γ Δ : C.Obj} (P : M.Tm Γ (PropT Γ)) (σ : C.Hom Δ Γ) :
    TmH M (M.subTm (PLift P) σ) (PLift (M.conv (PropT_sub σ) (M.subTm P σ)))
  /-- `∀ x:A. P`, for `P` over `Γ.A`. -/
  all {Γ : C.Obj} (A : M.Ty Γ) : M.Tm (M.ext Γ A) (PropT _) → M.Tm Γ (PropT Γ)
  all_congr {Γ : C.Obj} {A A' : M.Ty Γ} {P : M.Tm (M.ext Γ A) (PropT _)}
    {P' : M.Tm (M.ext Γ A') (PropT _)} (e : M.TyEq A A') :
    TmH M P (M.subTm P' (extEq M e)) → M.TmEq (all A P) (all A' P')
  all_sub {Γ Δ : C.Obj} (A : M.Ty Γ) (P : M.Tm (M.ext Γ A) (PropT _)) (σ : C.Hom Δ Γ) :
    TmH M (M.subTm (all A P) σ)
      (all (M.subTy A σ) (M.conv (PropT_sub _) (M.subTm P (lift M σ A))))
  /-- Introduction and elimination of `∀`. -/
  allI {Γ : C.Obj} {A : M.Ty Γ} {P : M.Tm (M.ext Γ A) (PropT _)} :
    M.Tm (M.ext Γ A) (El (PLift P)) → M.Tm Γ (El (PLift (all A P)))
  allE {Γ : C.Obj} {A : M.Ty Γ} {P : M.Tm (M.ext Γ A) (PropT _)} :
    M.Tm Γ (El (PLift (all A P))) → (a : M.Tm Γ A) → M.Tm Γ (M.subTy (El (PLift P)) (sec M a))
  /-- Proof irrelevance. -/
  irr {Γ : C.Obj} {P : M.Tm Γ (PropT Γ)} (s t : M.Tm Γ (El (PLift P))) : M.TmEq s t
  /-- A proof of `⊥ = ∀ p : Prop. p` gives an element of `0`. -/
  exf {Γ : C.Obj} :
    M.Tm Γ (El (PLift (all (PropT Γ) (M.conv (PropT_sub (M.p (PropT Γ))) (M.q (PropT Γ)))))) →
    M.Tm Γ (Empty Γ)
  exf_congr {Γ : C.Obj}
    {h h' : M.Tm Γ (El (PLift (all (PropT Γ) (M.conv (PropT_sub (M.p (PropT Γ))) (M.q (PropT Γ))))))} :
    M.TmEq h h' → M.TmEq (exf h) (exf h')
  /-- `(exf h)[σ] = exf h'` for `h' = h[σ]`. -/
  exf_sub {Γ Δ : C.Obj}
    {h : M.Tm Γ (El (PLift (all (PropT Γ) (M.conv (PropT_sub (M.p (PropT Γ))) (M.q (PropT Γ))))))}
    (σ : C.Hom Δ Γ)
    {h' : M.Tm Δ (El (PLift (all (PropT Δ) (M.conv (PropT_sub (M.p (PropT Δ))) (M.q (PropT Δ))))))} :
    TmH M h' (M.subTm h σ) → TmH M (exf h') (M.subTm (exf h) σ)
  -- W
  /-- `W A B`, for `B` over `Γ.A`. -/
  W {Γ : C.Obj} (A : M.Ty Γ) : M.Ty (M.ext Γ A) → M.Ty Γ
  W_congr {Γ : C.Obj} {A A' : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {B' : M.Ty (M.ext Γ A')}
    (e : M.TyEq A A') : M.TyEq B (M.subTy B' (extEq M e)) → M.TyEq (W A B) (W A' B')
  W_sub {Γ Δ : C.Obj} (A : M.Ty Γ) (B : M.Ty (M.ext Γ A)) (σ : C.Hom Δ Γ) :
    M.TyEq (M.subTy (W A B) σ) (W (M.subTy A σ) (M.subTy B (lift M σ A)))
  /-- `sup a f`, for `a : A` and `f : B[a] → W A B`. -/
  sup {Γ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} (a : M.Tm Γ A) :
    M.Tm Γ (Pi (M.subTy B (sec M a)) (M.subTy (W A B) (M.p _))) → M.Tm Γ (W A B)
  sup_congr {Γ : C.Obj} {A A' : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {B' : M.Ty (M.ext Γ A')}
    {a : M.Tm Γ A} {a' : M.Tm Γ A'}
    {f : M.Tm Γ (Pi (M.subTy B (sec M a)) (M.subTy (W A B) (M.p _)))}
    {f' : M.Tm Γ (Pi (M.subTy B' (sec M a')) (M.subTy (W A' B') (M.p _)))} (e : M.TyEq A A') :
    M.TyEq B (M.subTy B' (extEq M e)) → TmH M a a' → TmH M f f' → TmH M (sup a f) (sup a' f')
  /-- `(sup a f)[σ] = sup a' f'` for `a' = a[σ]` and `f' = f[σ]`. -/
  sup_sub {Γ Δ : C.Obj} {A : M.Ty Γ} {B : M.Ty (M.ext Γ A)} {a : M.Tm Γ A}
    {f : M.Tm Γ (Pi (M.subTy B (sec M a)) (M.subTy (W A B) (M.p _)))} (σ : C.Hom Δ Γ)
    {a' : M.Tm Δ (M.subTy A σ)}
    {f' : M.Tm Δ (Pi (M.subTy (M.subTy B (lift M σ A)) (sec M a'))
      (M.subTy (W (M.subTy A σ) (M.subTy B (lift M σ A))) (M.p _)))} :
    TmH M a' (M.subTm a σ) → TmH M f' (M.subTm f σ) → TmH M (sup a' f') (M.subTm (sup a f) σ)
  /-- The code of `W (El a) (El b)` in `U`. -/
  wU {Γ : C.Obj} (a : M.Tm Γ (U Γ)) : M.Tm (M.ext Γ (El a)) (U _) → M.Tm Γ (U Γ)
  El_W {Γ : C.Obj} (a : M.Tm Γ (U Γ)) (b : M.Tm (M.ext Γ (El a)) (U _)) :
    M.TyEq (El (wU a b)) (W (El a) (El b))
  wU_congr {Γ : C.Obj} {a a' : M.Tm Γ (U Γ)} {b : M.Tm (M.ext Γ (El a)) (U _)}
    {b' : M.Tm (M.ext Γ (El a')) (U _)} (e : M.TmEq a a') :
    TmH M b (M.subTm b' (extEq M (El_congr e))) → M.TmEq (wU a b) (wU a' b')
  wU_sub {Γ Δ : C.Obj} (a : M.Tm Γ (U Γ)) (b : M.Tm (M.ext Γ (El a)) (U _)) (σ : C.Hom Δ Γ) :
    TmH M (M.subTm (wU a b) σ)
      (wU (M.conv (U_sub σ) (M.subTm a σ))
        (M.conv (U_sub _) (M.subTm b (C.comp (lift M σ (El a)) (extEq M (M.tySymm (El_sub a σ)))))))

end TTinZFC.Coherence
