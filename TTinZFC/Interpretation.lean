import TTinZFC.TypeTheory
import TTinZFC.TTModel
/-!
# Interpretation of the annotated syntax in a CwF with the type formers

For an arbitrary `M : ECwF C` with `S : TTModel M`.

The interpretation of type theory in a category with families follows M. Hofmann, "Syntax and
Semantics of Dependent Types", in A. M. Pitts and P. Dybjer (eds.), *Semantics and Logics of
Computation*, Cambridge University Press, 1997, and T. Streicher, *Semantics of Type Theory:
Correctness, Completeness and Independence Results*, Birkhäuser, 1991. The raw terms are
interpreted by recursion on their structure, without regard to derivability, with the annotations
that the operations of the CwF need. The interpretation of a substitution is reindexing (c), and
two interpretations of the same raw term are equal (d), so that a derivation, by recursion on it,
gives an interpretation of its judgement (e). Instead of a partial function, `interp` gives the type
of all interpretations of a raw term, which may be empty.

* (a) For a raw term `t`, an object `X` and an environment `ρ` (a type and a value over `X` for
  each variable), `interp S t X ρ` gives the type of interpretations of `t` as a term (a type over
  `X` and a term of it) and the type of its direct interpretations as a type. The interpretations
  of `t` as a type (`ITy`) are the direct ones and those by `El` of an interpretation as a term of
  `U`. Equality of types is data and cannot be decided, so an interpretation records the
  equalities of types that it uses, and no function is partial.
* (b) Equality of interpretations: `TmH`, terms of equal types that are equal along an equality
  of the types.
* Laws derived from those of the CwF, used in (c)–(e): reindexing preserves `TmH`, morphisms into
  `X.A` are equal if their components are, and the components of `liftE`, `extEq` and `sec`.
* The statements of (c) reindexing, (d) coherence and (e) soundness, as types. They are proved in
  `Reindexing.lean`, `Coherence.lean` and `Soundness.lean`.
-/

namespace TTinZFC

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

variable (S : TTModel M)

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
  ty c := (ρ[i]'c.down.down).1
  tm c := (ρ[i]'c.down.down).2

/-- No interpretation. -/
def emptyFam (X : C.Obj) : TmFam M X where
  Carrier := PEmpty
  ty c := c.elim
  tm c := c.elim

/-- No direct interpretation as a type. -/
def emptyTy (X : C.Obj) : TyFam M X where
  Carrier := PEmpty
  ty c := c.elim

/-- All interpretations as a type: the direct ones, and `El` of those as a term. -/
abbrev full {X : C.Obj} (I : TmFam M X × TyFam M X) : TyFam M X := I.2.sum (I.1.el S)

/-- An interpretation of a code `π A B`, `σ A B` or `W A B` in `U`: `A` as a term of `U`, and `B` as
a term of `U` over `X.El A`. -/
structure BindCode {X : C.Obj} (FA : TmFam M X)
    (FB : (a : FA.Carrier) → (ea : M.TyEq (FA.ty a) (S.U X)) →
      TmFam M (M.ext X (S.El (M.conv ea (FA.tm a))))) : Type w' where
  a : FA.Carrier
  ea : M.TyEq (FA.ty a) (S.U X)
  b : (FB a ea).Carrier
  eb : M.TyEq ((FB a ea).ty b) (S.U _)

/-- The codes of `U` with a binder, for one of `π`, `σ` and `W`. -/
def bindCodeFam {X : C.Obj}
    (k : (a : M.Tm X (S.U X)) → M.Tm (M.ext X (S.El a)) (S.U _) → M.Tm X (S.U X))
    (FA : TmFam M X)
    (FB : (a : FA.Carrier) → (ea : M.TyEq (FA.ty a) (S.U X)) →
      TmFam M (M.ext X (S.El (M.conv ea (FA.tm a))))) : TmFam M X where
  Carrier := BindCode S FA FB
  ty _ := S.U X
  tm c := k (M.conv c.ea (FA.tm c.a)) (M.conv c.eb ((FB c.a c.ea).tm c.b))

/-- An interpretation of a type `Π A B`, `Σ A B` or `W A B`: `A` as a type, and `B` as a type over
`X.A`. -/
structure BindTy {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a))) :
    Type w' where
  a : FA.Carrier
  b : (FB a).Carrier

/-- The types with a binder, for one of `Π`, `Σ` and `W`. -/
def bindTyFam {X : C.Obj} (K : (A : M.Ty X) → M.Ty (M.ext X A) → M.Ty X) (FA : TyFam M X)
    (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a))) : TyFam M X where
  Carrier := BindTy FA FB
  ty c := K (FA.ty c.a) ((FB c.a).ty c.b)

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

/-- One interpretation as a term: `t : A`. -/
def cstTm {X : C.Obj} (A : M.Ty X) (t : M.Tm X A) : TmFam M X where
  Carrier := PUnit
  ty _ := A
  tm _ := t

/-- One interpretation as a type. -/
def cstTy {X : C.Obj} (A : M.Ty X) : TyFam M X where
  Carrier := PUnit
  ty _ := A

/-- An interpretation of `abort C t`: `C` as a type, and `t` with an equality of its type with
`0`. -/
structure AbortC {X : C.Obj} (FC : TyFam M X) (Ft : TmFam M X) : Type w' where
  C : FC.Carrier
  t : Ft.Carrier
  et : M.TyEq (Ft.ty t) (S.Empty X)

def abortFam {X : C.Obj} (FC : TyFam M X) (Ft : TmFam M X) : TmFam M X where
  Carrier := AbortC S FC Ft
  ty c := FC.ty c.C
  tm c := S.abort (FC.ty c.C) (M.conv c.et (Ft.tm c.t))

/-- An interpretation of `ite C c t e`: `C` as a type over `X.2`, and `c`, `t` and `e` with
equalities of their types with `2`, `C[tt]` and `C[ff]`. -/
structure IteC {X : C.Obj} (FC : TyFam M (M.ext X (S.Bool X))) (Fc Ft Fe : TmFam M X) :
    Type w' where
  C : FC.Carrier
  c : Fc.Carrier
  ec : M.TyEq (Fc.ty c) (S.Bool X)
  t : Ft.Carrier
  et : M.TyEq (Ft.ty t) (M.subTy (FC.ty C) (sec M (S.tt X)))
  e : Fe.Carrier
  ee : M.TyEq (Fe.ty e) (M.subTy (FC.ty C) (sec M (S.ff X)))

def iteFam {X : C.Obj} (FC : TyFam M (M.ext X (S.Bool X))) (Fc Ft Fe : TmFam M X) : TmFam M X where
  Carrier := IteC S FC Fc Ft Fe
  ty c := M.subTy (FC.ty c.C) (sec M (M.conv c.ec (Fc.tm c.c)))
  tm c := S.ite (FC.ty c.C) (M.conv c.ec (Fc.tm c.c)) (M.conv c.et (Ft.tm c.t)) (M.conv c.ee (Fe.tm c.e))

/-- An interpretation of the code `Id A a b : U`: `A` as a term of `U`, and `a` and `b` with
equalities of their types with `El A`. -/
structure IdCode {X : C.Obj} (FA Fa Fb : TmFam M X) : Type w' where
  A : FA.Carrier
  eA : M.TyEq (FA.ty A) (S.U X)
  a : Fa.Carrier
  ea : M.TyEq (Fa.ty a) (S.El (M.conv eA (FA.tm A)))
  b : Fb.Carrier
  eb : M.TyEq (Fb.ty b) (S.El (M.conv eA (FA.tm A)))

def idCodeFam {X : C.Obj} (FA Fa Fb : TmFam M X) : TmFam M X where
  Carrier := IdCode S FA Fa Fb
  ty _ := S.U X
  tm c := S.idU (M.conv c.eA (FA.tm c.A)) (M.conv c.ea (Fa.tm c.a)) (M.conv c.eb (Fb.tm c.b))

/-- An interpretation of the type `Id A a b`: `A` as a type, and `a` and `b` with equalities of
their types with `A`. -/
structure IdTy {X : C.Obj} (FA : TyFam M X) (Fa Fb : TmFam M X) : Type w' where
  A : FA.Carrier
  a : Fa.Carrier
  ea : M.TyEq (Fa.ty a) (FA.ty A)
  b : Fb.Carrier
  eb : M.TyEq (Fb.ty b) (FA.ty A)

def idTyFam {X : C.Obj} (FA : TyFam M X) (Fa Fb : TmFam M X) : TyFam M X where
  Carrier := IdTy FA Fa Fb
  ty c := S.Id (M.conv c.ea (Fa.tm c.a)) (M.conv c.eb (Fb.tm c.b))

/-- An interpretation of `refl A a`: `A` as a type, and `a` with an equality of its type with
`A`. -/
structure ReflC {X : C.Obj} (FA : TyFam M X) (Fa : TmFam M X) : Type w' where
  A : FA.Carrier
  a : Fa.Carrier
  ea : M.TyEq (Fa.ty a) (FA.ty A)

def reflFam {X : C.Obj} (FA : TyFam M X) (Fa : TmFam M X) : TmFam M X where
  Carrier := ReflC FA Fa
  ty c := S.Id (M.conv c.ea (Fa.tm c.a)) (M.conv c.ea (Fa.tm c.a))
  tm c := S.refl (M.conv c.ea (Fa.tm c.a))

/-- An interpretation of `pair A B a b`: `A` as a type, `B` as a type over `X.A`, and `a` and `b`
with equalities of their types with `A` and `B[a]`. -/
structure PairC {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a)))
    (Fa Fb : TmFam M X) : Type w' where
  A : FA.Carrier
  B : (FB A).Carrier
  a : Fa.Carrier
  ea : M.TyEq (Fa.ty a) (FA.ty A)
  b : Fb.Carrier
  eb : M.TyEq (Fb.ty b) (M.subTy ((FB A).ty B) (sec M (M.conv ea (Fa.tm a))))

def pairFam {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a)))
    (Fa Fb : TmFam M X) : TmFam M X where
  Carrier := PairC FA FB Fa Fb
  ty c := S.Sig (FA.ty c.A) ((FB c.A).ty c.B)
  tm c := S.pair (M.conv c.ea (Fa.tm c.a)) (M.conv c.eb (Fb.tm c.b))

/-- An interpretation of `fst A B p` or `snd A B p`: `A` as a type, `B` as a type over `X.A`, and
`p` with an equality of its type with `Σ A B`. -/
structure ProjC {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a)))
    (Fp : TmFam M X) : Type w' where
  A : FA.Carrier
  B : (FB A).Carrier
  p : Fp.Carrier
  ep : M.TyEq (Fp.ty p) (S.Sig (FA.ty A) ((FB A).ty B))

def fstFam {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a)))
    (Fp : TmFam M X) : TmFam M X where
  Carrier := ProjC S FA FB Fp
  ty c := FA.ty c.A
  tm c := S.fst (M.conv c.ep (Fp.tm c.p))

def sndFam {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a)))
    (Fp : TmFam M X) : TmFam M X where
  Carrier := ProjC S FA FB Fp
  ty c := M.subTy ((FB c.A).ty c.B) (sec M (S.fst (M.conv c.ep (Fp.tm c.p))))
  tm c := S.snd (M.conv c.ep (Fp.tm c.p))

/-- `⊥ = ∀ p : Prop. p`. -/
abbrev botP {X : C.Obj} : M.Tm X (S.PropT X) :=
  S.all (S.PropT X) (M.conv (S.PropT_sub (M.p (S.PropT X))) (M.q (S.PropT X)))

/-- An interpretation of the code `plift p`: `p` with an equality of its type with `Prop`. -/
structure PliftC {X : C.Obj} (Fp : TmFam M X) : Type w' where
  p : Fp.Carrier
  ep : M.TyEq (Fp.ty p) (S.PropT X)

def pliftFam {X : C.Obj} (Fp : TmFam M X) : TmFam M X where
  Carrier := PliftC S Fp
  ty _ := S.U X
  tm c := S.PLift (M.conv c.ep (Fp.tm c.p))

/-- An interpretation of `all A P`: `A` as a type, and `P` over `X.A` with an equality of its
type with `Prop`. -/
structure AllC {X : C.Obj} (FA : TyFam M X) (FP : (a : FA.Carrier) → TmFam M (M.ext X (FA.ty a))) :
    Type w' where
  A : FA.Carrier
  P : (FP A).Carrier
  eP : M.TyEq ((FP A).ty P) (S.PropT _)

def allFam {X : C.Obj} (FA : TyFam M X) (FP : (a : FA.Carrier) → TmFam M (M.ext X (FA.ty a))) :
    TmFam M X where
  Carrier := AllC S FA FP
  ty _ := S.PropT X
  tm c := S.all (FA.ty c.A) (M.conv c.eP ((FP c.A).tm c.P))

/-- An interpretation of `allI A P t`: `A`, `P` as for `all A P`, and `t` over `X.A` with an
equality of its type with `El (PLift P)`. -/
structure AllIC {X : C.Obj} (FA : TyFam M X) (FP Ft : (a : FA.Carrier) → TmFam M (M.ext X (FA.ty a))) :
    Type w' where
  A : FA.Carrier
  P : (FP A).Carrier
  eP : M.TyEq ((FP A).ty P) (S.PropT _)
  t : (Ft A).Carrier
  et : M.TyEq ((Ft A).ty t) (S.El (S.PLift (M.conv eP ((FP A).tm P))))

def allIFam {X : C.Obj} (FA : TyFam M X) (FP Ft : (a : FA.Carrier) → TmFam M (M.ext X (FA.ty a))) :
    TmFam M X where
  Carrier := AllIC S FA FP Ft
  ty c := S.El (S.PLift (S.all (FA.ty c.A) (M.conv c.eP ((FP c.A).tm c.P))))
  tm c := S.allI (M.conv c.et ((Ft c.A).tm c.t))

/-- An interpretation of `allE A P h a`: `A`, `P` as for `all A P`, `h` with an equality of its
type with `El (PLift (all A P))`, and `a` with an equality of its type with `A`. -/
structure AllEC {X : C.Obj} (FA : TyFam M X) (FP : (a : FA.Carrier) → TmFam M (M.ext X (FA.ty a)))
    (Fh Fa : TmFam M X) : Type w' where
  A : FA.Carrier
  P : (FP A).Carrier
  eP : M.TyEq ((FP A).ty P) (S.PropT _)
  h : Fh.Carrier
  eh : M.TyEq (Fh.ty h) (S.El (S.PLift (S.all (FA.ty A) (M.conv eP ((FP A).tm P)))))
  a : Fa.Carrier
  ea : M.TyEq (Fa.ty a) (FA.ty A)

def allEFam {X : C.Obj} (FA : TyFam M X) (FP : (a : FA.Carrier) → TmFam M (M.ext X (FA.ty a)))
    (Fh Fa : TmFam M X) : TmFam M X where
  Carrier := AllEC S FA FP Fh Fa
  ty c := M.subTy (S.El (S.PLift (M.conv c.eP ((FP c.A).tm c.P)))) (sec M (M.conv c.ea (Fa.tm c.a)))
  tm c := S.allE (M.conv c.eh (Fh.tm c.h)) (M.conv c.ea (Fa.tm c.a))

/-- An interpretation of `exf h`: `h` with an equality of its type with `El (PLift ⊥)`. -/
structure ExfC {X : C.Obj} (Fh : TmFam M X) : Type w' where
  h : Fh.Carrier
  eh : M.TyEq (Fh.ty h) (S.El (S.PLift (botP S)))

def exfFam {X : C.Obj} (Fh : TmFam M X) : TmFam M X where
  Carrier := ExfC S Fh
  ty _ := S.Empty X
  tm c := S.exf (M.conv c.eh (Fh.tm c.h))

/-- An interpretation of `sup A B a f`: `A` as a type, `B` as a type over `X.A`, and `a` and `f`
with equalities of their types with `A` and `B[a] → W A B`. -/
structure SupC {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a)))
    (Fa Ff : TmFam M X) : Type w' where
  A : FA.Carrier
  B : (FB A).Carrier
  a : Fa.Carrier
  ea : M.TyEq (Fa.ty a) (FA.ty A)
  f : Ff.Carrier
  ef : M.TyEq (Ff.ty f) (S.Pi (M.subTy ((FB A).ty B) (sec M (M.conv ea (Fa.tm a))))
    (M.subTy (S.W (FA.ty A) ((FB A).ty B)) (M.p _)))

def supFam {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a)))
    (Fa Ff : TmFam M X) : TmFam M X where
  Carrier := SupC S FA FB Fa Ff
  ty c := S.W (FA.ty c.A) ((FB c.A).ty c.B)
  tm c := S.sup (M.conv c.ea (Fa.tm c.a)) (M.conv c.ef (Ff.tm c.f))

/-- The environment of the step of the recursion on `W`: `ρ` extended by `x : A`, `f : B → W A B`
and `h : Π b : B. T(f b)`. -/
abbrev stepEnv {X : C.Obj} (ρ : Env M X) (A : M.Ty X) (B : M.Ty (M.ext X A))
    (T : M.Ty (M.ext X (S.W A B))) : Env M (S.stepObj A B T) :=
  ((ρ.ext A).ext (S.stepF A B)).ext (S.stepH A B T)

/-- An interpretation of `wrec A B C d w`: `A` as a type, `B` as a type over `X.A`, `C` as a type
over `X.W A B`, the step `d` over the context of the step with an equality of its type with
`C[sup x f]`, and `w` with an equality of its type with `W A B`. -/
structure WrecC {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a)))
    (FC : (a : FA.Carrier) → (b : (FB a).Carrier) →
      TyFam M (M.ext X (S.W (FA.ty a) ((FB a).ty b))))
    (Fd : (a : FA.Carrier) → (b : (FB a).Carrier) → (c : (FC a b).Carrier) →
      TmFam M (S.stepObj (FA.ty a) ((FB a).ty b) ((FC a b).ty c)))
    (Fw : TmFam M X) : Type w' where
  A : FA.Carrier
  B : (FB A).Carrier
  C : (FC A B).Carrier
  d : (Fd A B C).Carrier
  ed : M.TyEq ((Fd A B C).ty d) (M.subTy ((FC A B).ty C) (S.supH (FA.ty A) ((FB A).ty B) ((FC A B).ty C)))
  w : Fw.Carrier
  ew : M.TyEq (Fw.ty w) (S.W (FA.ty A) ((FB A).ty B))

def wrecFam {X : C.Obj} (FA : TyFam M X) (FB : (a : FA.Carrier) → TyFam M (M.ext X (FA.ty a)))
    (FC : (a : FA.Carrier) → (b : (FB a).Carrier) →
      TyFam M (M.ext X (S.W (FA.ty a) ((FB a).ty b))))
    (Fd : (a : FA.Carrier) → (b : (FB a).Carrier) → (c : (FC a b).Carrier) →
      TmFam M (S.stepObj (FA.ty a) ((FB a).ty b) ((FC a b).ty c)))
    (Fw : TmFam M X) : TmFam M X where
  Carrier := WrecC S FA FB FC Fd Fw
  ty c := M.subTy ((FC c.A c.B).ty c.C) (sec M (M.conv c.ew (Fw.tm c.w)))
  tm c := S.wrec ((FC c.A c.B).ty c.C) (M.conv c.ed ((Fd c.A c.B c.C).tm c.d)) (M.conv c.ew (Fw.tm c.w))

/-- **The interpretations of a raw term** over `X` and `ρ`: as a term (first component), and its
direct interpretations as a type (second component). Only `Type`, `0`, `1`, `2`, `Prop`, `Π A B`,
`Σ A B`, `Id A a b` and `W A B` have direct ones. -/
def interp : Raw → (X : C.Obj) → Env M X → TmFam M X × TyFam M X
  | .var i, X, ρ => (varFam ρ i, emptyTy X)
  | .univ, X, _ => (emptyFam X, ⟨PUnit, fun _ => S.U X⟩)
  | .pi A B, X, ρ =>
    (bindCodeFam S S.pi (interp A X ρ).1
      (fun a ea => (interp B _ (ρ.ext (S.El (M.conv ea ((interp A X ρ).1.tm a))))).1),
     bindTyFam S.Pi (full S (interp A X ρ))
      (fun a => full S (interp B _ (ρ.ext ((full S (interp A X ρ)).ty a)))))
  | .lam A B t, X, ρ =>
    (lamFam S (full S (interp A X ρ))
      (fun a => full S (interp B _ (ρ.ext ((full S (interp A X ρ)).ty a))))
      (fun a => (interp t _ (ρ.ext ((full S (interp A X ρ)).ty a))).1), emptyTy X)
  | .app A B f a, X, ρ =>
    (appFam S (full S (interp A X ρ))
      (fun xA => full S (interp B _ (ρ.ext ((full S (interp A X ρ)).ty xA))))
      (interp f X ρ).1 (interp a X ρ).1, emptyTy X)
  | .empty, X, _ => (cstTm (S.U X) (S.emptyU X), cstTy (S.Empty X))
  | .abort C t, X, ρ => (abortFam S (full S (interp C X ρ)) (interp t X ρ).1, emptyTy X)
  | .unit, X, _ => (cstTm (S.U X) (S.unitU X), cstTy (S.Unit X))
  | .star, X, _ => (cstTm (S.Unit X) (S.star X), emptyTy X)
  | .bool, X, _ => (cstTm (S.U X) (S.boolU X), cstTy (S.Bool X))
  | .tt, X, _ => (cstTm (S.Bool X) (S.tt X), emptyTy X)
  | .ff, X, _ => (cstTm (S.Bool X) (S.ff X), emptyTy X)
  | .ite C c t e, X, ρ =>
    (iteFam S (full S (interp C _ (ρ.ext (S.Bool X)))) (interp c X ρ).1 (interp t X ρ).1
      (interp e X ρ).1, emptyTy X)
  | .id A a b, X, ρ =>
    (idCodeFam S (interp A X ρ).1 (interp a X ρ).1 (interp b X ρ).1,
     idTyFam S (full S (interp A X ρ)) (interp a X ρ).1 (interp b X ρ).1)
  | .refl A a, X, ρ => (reflFam S (full S (interp A X ρ)) (interp a X ρ).1, emptyTy X)
  | .sig A B, X, ρ =>
    (bindCodeFam S S.sig (interp A X ρ).1
      (fun a ea => (interp B _ (ρ.ext (S.El (M.conv ea ((interp A X ρ).1.tm a))))).1),
     bindTyFam S.Sig (full S (interp A X ρ))
      (fun a => full S (interp B _ (ρ.ext ((full S (interp A X ρ)).ty a)))))
  | .pair A B a b, X, ρ =>
    (pairFam S (full S (interp A X ρ))
      (fun xA => full S (interp B _ (ρ.ext ((full S (interp A X ρ)).ty xA))))
      (interp a X ρ).1 (interp b X ρ).1, emptyTy X)
  | .fst A B p, X, ρ =>
    (fstFam S (full S (interp A X ρ))
      (fun xA => full S (interp B _ (ρ.ext ((full S (interp A X ρ)).ty xA)))) (interp p X ρ).1,
     emptyTy X)
  | .snd A B p, X, ρ =>
    (sndFam S (full S (interp A X ρ))
      (fun xA => full S (interp B _ (ρ.ext ((full S (interp A X ρ)).ty xA)))) (interp p X ρ).1,
     emptyTy X)
  | .prop, X, _ => (cstTm (S.U X) (S.propU X), cstTy (S.PropT X))
  | .plift p, X, ρ => (pliftFam S (interp p X ρ).1, emptyTy X)
  | .all A P, X, ρ =>
    (allFam S (full S (interp A X ρ)) (fun xA => (interp P _ (ρ.ext ((full S (interp A X ρ)).ty xA))).1),
     emptyTy X)
  | .allI A P t, X, ρ =>
    (allIFam S (full S (interp A X ρ)) (fun xA => (interp P _ (ρ.ext ((full S (interp A X ρ)).ty xA))).1)
      (fun xA => (interp t _ (ρ.ext ((full S (interp A X ρ)).ty xA))).1), emptyTy X)
  | .allE A P h a, X, ρ =>
    (allEFam S (full S (interp A X ρ)) (fun xA => (interp P _ (ρ.ext ((full S (interp A X ρ)).ty xA))).1)
      (interp h X ρ).1 (interp a X ρ).1, emptyTy X)
  | .exf h, X, ρ => (exfFam S (interp h X ρ).1, emptyTy X)
  | .W A B, X, ρ =>
    (bindCodeFam S S.wU (interp A X ρ).1
      (fun a ea => (interp B _ (ρ.ext (S.El (M.conv ea ((interp A X ρ).1.tm a))))).1),
     bindTyFam S.W (full S (interp A X ρ))
      (fun a => full S (interp B _ (ρ.ext ((full S (interp A X ρ)).ty a)))))
  | .sup A B a f, X, ρ =>
    (supFam S (full S (interp A X ρ))
      (fun xA => full S (interp B _ (ρ.ext ((full S (interp A X ρ)).ty xA))))
      (interp a X ρ).1 (interp f X ρ).1, emptyTy X)
  | .wrec A B C d w, X, ρ =>
    (wrecFam S (full S (interp A X ρ))
      (fun xA => full S (interp B _ (ρ.ext ((full S (interp A X ρ)).ty xA))))
      (fun xA xB => full S (interp C _ (ρ.ext (S.W ((full S (interp A X ρ)).ty xA)
        ((full S (interp B _ (ρ.ext ((full S (interp A X ρ)).ty xA)))).ty xB)))))
      (fun xA xB xC => (interp d _ (stepEnv S ρ _ _
        ((full S (interp C _ (ρ.ext (S.W ((full S (interp A X ρ)).ty xA)
          ((full S (interp B _ (ρ.ext ((full S (interp A X ρ)).ty xA)))).ty xB))))).ty xC))).1)
      (interp w X ρ).1, emptyTy X)

/-- The interpretations of `t` as a term. -/
abbrev ITm (t : Raw) (X : C.Obj) (ρ : Env M X) : TmFam M X := (interp S t X ρ).1
/-- The interpretations of `t` as a type: direct, or by `El`. -/
abbrev ITy (t : Raw) (X : C.Obj) (ρ : Env M X) : TyFam M X := full S (interp S t X ρ)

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
  ⟨.inl ⟨⟩, .inl ⟨⟩, ⟨⟨Nat.zero_lt_succ _⟩⟩, S.U_sub _⟩

/-! Equality of two interpretations, of the same or of different raw terms. -/

/-- Two interpretations as terms are equal if their terms are equal along an equality of their
types. -/
abbrev TmFam.Eq {X : C.Obj} (F G : TmFam M X) (x : F.Carrier) (y : G.Carrier) : Type w' :=
  TmH M (F.tm x) (G.tm y)

/-- Two interpretations as types are equal if their types are equal. -/
abbrev TyFam.Eq {X : C.Obj} (F G : TyFam M X) (x : F.Carrier) (y : G.Carrier) : Type w' :=
  M.TyEq (F.ty x) (G.ty y)

section
variable {X Y : C.Obj}

/-- `El a = (El b)[σ]` from `a = b[σ]`. -/
def elSub (S : TTModel M) {a : M.Tm Y (S.U Y)} {b : M.Tm X (S.U X)} (σ : C.Hom Y X)
    (h : TmH M a (M.subTm b σ)) : M.TyEq (S.El a) (M.subTy (S.El b) σ) :=
  M.tyTrans (S.El_congr (TmH.toEq (TmH.convR (S.U_sub σ) h))) (M.tySymm (S.El_sub b σ))

/-- `El` of a converted code. -/
def elConv (S : TTModel M) {a : M.Tm X (S.U X)} (e : M.TyEq (S.U X) (S.U X)) :
    M.TyEq (S.El (M.conv e a)) (S.El a) :=
  S.El_congr (TmH.toEq (TmH.conv e a))

end

/-! ## Morphisms that interpret renamings and substitutions -/

theorem Env.length_ext {X : C.Obj} (ρ : Env M X) (A : M.Ty X) :
    (ρ.ext A).length = ρ.length + 1 := by
  simp [Env.ext]

theorem Env.get_ext_succ {X : C.Obj} (ρ : Env M X) (A : M.Ty X) (i : Nat) (h : i < ρ.length) :
    (ρ.ext A)[i + 1]'(by simp [Env.length_ext, h]) =
      ⟨M.subTy (ρ[i]'h).1 (M.p A), M.subTm (ρ[i]'h).2 (M.p A)⟩ := by
  simp [Env.ext]

/-- `σ : Y → X` interprets the renaming `r` from `ρ` to `ρ'`: the variable `r i` of `ρ'` is
`ρ[i][σ]`. -/
def Renames {X Y : C.Obj} (σ : C.Hom Y X) (r : Nat → Nat) (ρ : Env M X) (ρ' : Env M Y) :
    Type w' :=
  (i : Nat) → (h : i < ρ.length) → (h' : PLift (r i < ρ'.length)) ×
    TmH M (ρ'[r i]'h'.down).2 (M.subTm (ρ[i]'h).2 σ)

/-- Weakening `p : X.A → X` interprets `succ`. -/
def Renames.wk {X : C.Obj} (ρ : Env M X) (A : M.Ty X) : Renames (M.p A) Nat.succ ρ (ρ.ext A) :=
  fun i h => ⟨⟨by simp [Env.length_ext, h]⟩, TmH.ofSigmaEq (Env.get_ext_succ ρ A i h)⟩

/-- Under a binder: the lifting of `σ` interprets `upR r`. -/
def Renames.up {X Y : C.Obj} {σ : C.Hom Y X} {r : Nat → Nat} {ρ : Env M X} {ρ' : Env M Y}
    (R : Renames σ r ρ ρ') {A : M.Ty X} {A' : M.Ty Y} (E : M.TyEq A' (M.subTy A σ)) :
    Renames (liftE σ E) (Raw.upR r) (ρ.ext A) (ρ'.ext A') := fun
  | 0, _ => ⟨⟨by simp [Raw.upR, Env.length_ext]⟩, TmH.symm (liftE_q σ E)⟩
  | i + 1, h =>
    have hi : i < ρ.length := by simpa [Env.length_ext] using h
    have hr := (R i hi).1.down
    ⟨⟨by simp [Raw.upR, Env.length_ext, hr]⟩,
      TmH.trans (TmH.ofSigmaEq (Env.get_ext_succ ρ' A' (r i) hr))
        (TmH.trans (TmH.sub (R i hi).2 (M.p A'))
          (TmH.trans (TmH.symm (TmH.subComp _ σ (M.p A')))
            (TmH.trans (TmH.subHom _ (C.symm (liftE_p σ E)))
              (TmH.trans (TmH.subComp _ (M.p A) (liftE σ E))
                (TmH.symm (TmH.subSigmaEq (Env.get_ext_succ ρ A i hi) (liftE σ E)))))))⟩

/-- `σ : Y → X` interprets the substitution `s` from `ρ` to `ρ'`: the variable `i` of `ρ` is sent
to an interpretation of `s i` over `ρ'` whose term is `ρ[i][σ]`. -/
def Interprets {X Y : C.Obj} (σ : C.Hom Y X) (s : Nat → Raw) (ρ : Env M X) (ρ' : Env M Y) :
    Type w' :=
  (i : Nat) → (h : i < ρ.length) → (y : (ITm S (s i) Y ρ').Carrier) ×
    TmH M ((ITm S (s i) Y ρ').tm y) (M.subTm (ρ[i]'h).2 σ)

/-- A morphism that interprets a renaming interprets the substitution by variables. -/
def Interprets.ofRenames {X Y : C.Obj} {σ : C.Hom Y X} {r : Nat → Nat} {ρ : Env M X}
    {ρ' : Env M Y} (R : Renames σ r ρ ρ') : Interprets S σ (fun i => .var (r i)) ρ ρ' :=
  fun i h => ⟨⟨(R i h).1⟩, (R i h).2⟩

/-- `σ : Y → X` respects the variables: `ρ'` is `ρ` reindexed along `σ`. -/
def Respects {X Y : C.Obj} (σ : C.Hom Y X) (ρ : Env M X) (ρ' : Env M Y) : Type w' :=
  PLift (ρ'.length = ρ.length) × Renames σ id ρ ρ'

/-- The identity respects the variables. -/
def Respects.id {X : C.Obj} (ρ : Env M X) : Respects (C.id X) ρ ρ :=
  ⟨⟨rfl⟩, fun _ h => ⟨⟨h⟩, TmH.symm (TmH.subId _)⟩⟩

/-- Under a binder. -/
def Respects.up {X Y : C.Obj} {σ : C.Hom Y X} {ρ : Env M X} {ρ' : Env M Y} (R : Respects σ ρ ρ')
    {A : M.Ty X} {A' : M.Ty Y} (E : M.TyEq A' (M.subTy A σ)) :
    Respects (liftE σ E) (ρ.ext A) (ρ'.ext A') :=
  ⟨⟨by simp [Env.length_ext, R.1.down]⟩, fun
    | 0, h => Renames.up R.2 E 0 h
    | i + 1, h => Renames.up R.2 E (i + 1) h⟩

/-! ## The statements of (c), (d) and (e) -/

/-- (c) Reindexing: an interpretation of `t` over `X` gives one of `t[s]` over `Y`, equal to the
reindexed one. -/
def ReindexingStatement : Type (max u v u' v' w') :=
  ∀ {X Y : C.Obj} (σ : C.Hom Y X) (s : Nat → Raw) {ρ : Env M X} {ρ' : Env M Y},
    Interprets S σ s ρ ρ' → (t : Raw) →
    ((x : (ITm S t X ρ).Carrier) → (y : (ITm S (t.sub s) Y ρ').Carrier) ×
      TmH M ((ITm S (t.sub s) Y ρ').tm y) (M.subTm ((ITm S t X ρ).tm x) σ)) ×
    ((x : (ITy S t X ρ).Carrier) → (y : (ITy S (t.sub s) Y ρ').Carrier) ×
      M.TyEq ((ITy S (t.sub s) Y ρ').ty y) (M.subTy ((ITy S t X ρ).ty x) σ))

/-- (d) Coherence: two interpretations of `t`, over `X` and over `Y` with `σ : Y → X` respecting
the variables, are equal along `σ`. For `σ = id` they are equal. -/
def CoherenceStatement : Type (max u v u' v' w') :=
  ∀ {X Y : C.Obj} (σ : C.Hom Y X) {ρ : Env M X} {ρ' : Env M Y}, Respects σ ρ ρ' → (t : Raw) →
    ((x : (ITm S t X ρ).Carrier) → (y : (ITm S t Y ρ').Carrier) →
      TmH M ((ITm S t Y ρ').tm y) (M.subTm ((ITm S t X ρ).tm x) σ)) ×
    ((x : (ITy S t X ρ).Carrier) → (y : (ITy S t Y ρ').Carrier) →
      M.TyEq ((ITy S t Y ρ').ty y) (M.subTy ((ITy S t X ρ).ty x) σ))

/-- (e) Soundness: a derivation of `Γ ⊢ j` gives an interpretation of `Γ` and of `j`. -/
def SoundnessStatement : Type w' :=
  ∀ {Γ : List Raw} {j : J}, Der Γ j → (c : (ctxI S Γ).1) × JI S ((ctxI S Γ).2 c).1 ((ctxI S Γ).2 c).2 j

end TTinZFC
