import Coherence.Syntax
import Coherence.Structure
/-!
# Interpretation of the annotated syntax in a CwF with a universe and Π

For an arbitrary `M : ECwF C` with `S : UPi M`.

* (a) For a raw term `t`, an object `X` and an environment `ρ` (a type and a value over `X` for
  each variable), `interp S t X ρ` gives the type of interpretations of `t` as a term (a type over
  `X` and a term of it) and the type of interpretations of `t` as a type. Equality of types is
  data and cannot be decided, so an interpretation records the equalities of types that it uses,
  and no function is partial.
* (b) Equality of interpretations: `TmH`, terms of equal types that are equal along an equality
  of the types.
-/

namespace TTinZFC.Coherence

universe u v w u' v' w'

variable {C : ECat.{u, v, w}} {M : ECwF.{u, v, w, u', v', w'} C}

/-! ## (a) Interpretations -/

/-- An environment over `X`: a type and a value over `X` for each variable. -/
abbrev Env (M : ECwF.{u, v, w, u', v', w'} C) (X : C.Obj) : Type (max u' v') :=
  List ((A : M.Ty X) × M.Tm X A)

/-- The environment over `X.A`: the variable `q`, and the old variables reindexed along `p`. -/
def Env.ext {X : C.Obj} (ρ : Env M X) (A : M.Ty X) : Env M (M.ext X A) :=
  ⟨M.subTy A (M.p A), M.q A⟩ :: ρ.map fun x => ⟨M.subTy x.1 (M.p A), M.subTm x.2 (M.p A)⟩

/-- A type of interpretations as terms: each gives a type over `X` and a term of it. -/
structure TmFam (M : ECwF.{u, v, w, u', v', w'} C) (X : C.Obj) where
  Carrier : Type w'
  ty : Carrier → M.Ty X
  tm : (c : Carrier) → M.Tm X (ty c)

/-- A type of interpretations as types: each gives a type over `X`. -/
structure TyFam (M : ECwF.{u, v, w, u', v', w'} C) (X : C.Obj) where
  Carrier : Type w'
  ty : Carrier → M.Ty X

variable (S : UPi M)

/-- The interpretations of a term of `U` as a type, by `El`. -/
def TmFam.el {X : C.Obj} (F : TmFam M X) : TyFam M X where
  Carrier := (c : F.Carrier) × M.TyEq (F.ty c) (S.U X)
  ty c := S.El (M.conv c.2 (F.tm c.1))

/-- Two ways to interpret a type. -/
def TyFam.sum {X : C.Obj} (F G : TyFam M X) : TyFam M X where
  Carrier := F.Carrier ⊕ G.Carrier
  ty := Sum.elim F.ty G.ty

/-- The variable `i`: it must exist, and its type and value are given by `ρ`. -/
def varFam {X : C.Obj} (ρ : Env M X) (i : Nat) : TmFam M X where
  Carrier := ULift (PLift (i < ρ.length))
  ty c := (ρ.get ⟨i, c.down.down⟩).1
  tm c := (ρ.get ⟨i, c.down.down⟩).2

/-- No interpretation. -/
def emptyFam (X : C.Obj) : TmFam M X where
  Carrier := PEmpty
  ty c := c.elim
  tm c := c.elim

/-- An interpretation of the code `π A B : U`: `A` as a term of `U`, and `B` as a term of `U` over
`X.El A`. -/
structure PiCode {X : C.Obj} (FA : TmFam M X)
    (FB : (a : FA.Carrier) → (ea : M.TyEq (FA.ty a) (S.U X)) →
      TmFam M (M.ext X (S.El (M.conv ea (FA.tm a))))) : Type w' where
  a : FA.Carrier
  ea : M.TyEq (FA.ty a) (S.U X)
  b : (FB a ea).Carrier
  eb : M.TyEq ((FB a ea).ty b) (S.U _)

def piCodeFam {X : C.Obj} (FA : TmFam M X)
    (FB : (a : FA.Carrier) → (ea : M.TyEq (FA.ty a) (S.U X)) →
      TmFam M (M.ext X (S.El (M.conv ea (FA.tm a))))) : TmFam M X where
  Carrier := PiCode S FA FB
  ty _ := S.U X
  tm c := S.pi (M.conv c.ea (FA.tm c.a)) (M.conv c.eb ((FB c.a c.ea).tm c.b))

/-- An interpretation of the type `Π A B`: `A` as a type, and `B` as a type over `X.A`. -/
structure PiTy {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a))) :
    Type w' where
  a : FA.Carrier
  b : (FB a).Carrier

def piTyFam {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a))) :
    TyFam M X where
  Carrier := PiTy FA FB
  ty c := S.Pi (FA.ty c.a) ((FB c.a).ty c.b)

/-- An interpretation of `lam A B t`: `A` as a type, `B` as a type over `X.A`, `t` as a term over
`X.A`, and an equality of the type of `t` with `B`. -/
structure LamC {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a)))
    (Ft : (a : FA.Carrier) → TmFam M (M.ext X (FA.ty a))) : Type w' where
  a : FA.Carrier
  b : (FB a).Carrier
  t : (Ft a).Carrier
  e : M.TyEq ((Ft a).ty t) ((FB a).ty b)

def lamFam {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a)))
    (Ft : (a : FA.Carrier) → TmFam M (M.ext X (FA.ty a))) : TmFam M X where
  Carrier := LamC FA FB Ft
  ty c := S.Pi (FA.ty c.a) ((FB c.a).ty c.b)
  tm c := S.lam (M.conv c.e ((Ft c.a).tm c.t))

/-- An interpretation of `app A B f a`: `A`, `B`, `f` and `a`, an equality of the type of `f` with
`Π A B`, and an equality of the type of `a` with `A`. -/
structure AppC {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a)))
    (Ff Fa : TmFam M X) : Type w' where
  A : FA.Carrier
  B : (FB A).Carrier
  f : Ff.Carrier
  a : Fa.Carrier
  ef : M.TyEq (Ff.ty f) (S.Pi (FA.ty A) ((FB A).ty B))
  ea : M.TyEq (Fa.ty a) (FA.ty A)

def appFam {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a)))
    (Ff Fa : TmFam M X) : TmFam M X where
  Carrier := AppC S FA FB Ff Fa
  ty c := M.subTy ((FB c.A).ty c.B) (sec M (M.conv c.ea (Fa.tm c.a)))
  tm c := S.app (M.conv c.ef (Ff.tm c.f)) (M.conv c.ea (Fa.tm c.a))

/-- **The interpretations of a raw term** over `X` and `ρ`: as a term (first component) and as a
type (second component). A term of `U` is a type by `El`; the type `Π A B` has also its direct
interpretation. -/
def interp : Raw → (X : C.Obj) → Env M X → TmFam M X × TyFam M X
  | .var i, _, ρ => (varFam ρ i, (varFam ρ i).el S)
  | .univ, X, _ => (emptyFam X, ⟨PUnit, fun _ => S.U X⟩)
  | .pi A B, X, ρ =>
    let code := piCodeFam S (interp A X ρ).1
      (fun a ea => (interp B _ (ρ.ext (S.El (M.conv ea ((interp A X ρ).1.tm a))))).1)
    (code, (piTyFam S (interp A X ρ).2
      (fun a => (interp B _ (ρ.ext ((interp A X ρ).2.ty a))).2)).sum (code.el S))
  | .lam A B t, X, ρ =>
    let c := lamFam S (interp A X ρ).2
      (fun a => (interp B _ (ρ.ext ((interp A X ρ).2.ty a))).2)
      (fun a => (interp t _ (ρ.ext ((interp A X ρ).2.ty a))).1)
    (c, c.el S)
  | .app A B f a, X, ρ =>
    let c := appFam S (interp A X ρ).2
      (fun xA => (interp B _ (ρ.ext ((interp A X ρ).2.ty xA))).2) (interp f X ρ).1 (interp a X ρ).1
    (c, c.el S)

/-- The interpretations of `t` as a term. -/
abbrev ITm (t : Raw) (X : C.Obj) (ρ : Env M X) : TmFam M X := (interp S t X ρ).1
/-- The interpretations of `t` as a type. -/
abbrev ITy (t : Raw) (X : C.Obj) (ρ : Env M X) : TyFam M X := (interp S t X ρ).2

/-- The interpretations of a context: an object and an environment, built from `1` by extension
with interpretations of the types. -/
def ctxI : List Raw → (T : Type w') × (T → (X : C.Obj) × Env M X)
  | [] => ⟨PUnit, fun _ => ⟨M.one, []⟩⟩
  | A :: Γ =>
    ⟨(c : (ctxI Γ).1) × (ITy S A ((ctxI Γ).2 c).1 ((ctxI Γ).2 c).2).Carrier,
      fun c => ⟨M.ext _ ((ITy S A _ ((ctxI Γ).2 c.1).2).ty c.2), Env.ext ((ctxI Γ).2 c.1).2 _⟩⟩

/-- The interpretations of a judgement over `X` and `ρ`. -/
def JI (X : C.Obj) (ρ : Env M X) : J → Type w'
  | .ty A => (ITy S A X ρ).Carrier
  | .tm t A => (x : (ITm S t X ρ).Carrier) × (y : (ITy S A X ρ).Carrier) ×
      M.TyEq ((ITm S t X ρ).ty x) ((ITy S A X ρ).ty y)
  | .eqty A B => (x : (ITy S A X ρ).Carrier) × (y : (ITy S B X ρ).Carrier) ×
      M.TyEq ((ITy S A X ρ).ty x) ((ITy S B X ρ).ty y)
  | .eqtm t s A => (x : (ITm S t X ρ).Carrier) × (y : (ITm S s X ρ).Carrier) ×
      (z : (ITy S A X ρ).Carrier) × M.TyEq ((ITm S t X ρ).ty x) ((ITy S A X ρ).ty z) ×
      TmH M ((ITm S t X ρ).tm x) ((ITm S s X ρ).tm y)

/-- An interpretation of `λx:Type. x : Type → Type` over `1`: the definitions compute. -/
example : (ITm S (.lam .univ .univ (.var 0)) M.one []).Carrier :=
  ⟨⟨⟩, ⟨⟩, ⟨⟨Nat.zero_lt_succ _⟩⟩, S.U_sub _⟩

/-! ## (b) Equality of terms of equal types

`TmH M t s` (`Structure.lean`): an equality `e` of the types and `conv e t = s`. It does not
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

/-! Equality of two interpretations, of the same or of different raw terms. -/

/-- Two interpretations as terms are equal if their terms are equal along an equality of their
types. -/
abbrev TmFam.Eq {X : C.Obj} (F G : TmFam M X) (x : F.Carrier) (y : G.Carrier) : Type w' :=
  TmH M (F.tm x) (G.tm y)

/-- Two interpretations as types are equal if their types are equal. -/
abbrev TyFam.Eq {X : C.Obj} (F G : TyFam M X) (x : F.Carrier) (y : G.Carrier) : Type w' :=
  M.TyEq (F.ty x) (G.ty y)

end TTinZFC.Coherence
