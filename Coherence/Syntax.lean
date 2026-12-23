/-!
# Annotated syntax: the universe and Π

Raw terms carry the annotations that their interpretation needs: `lam A B t` and `app A B f a`
record the domain `A` and the codomain `B` of the function. Variables are de Bruijn indices; in
`pi A B`, `lam A B t` and `app A B f a`, the terms `B` and `t` bind one variable.

Derivations are a `Type`-valued family, with the four judgements of `TT.lean`, the structural
and equality rules, the universe, and Π with β, η and congruence.
-/

namespace TTinZFC.Coherence

/-- Annotated raw terms. -/
inductive Raw where
  | var (i : Nat)
  | univ
  /-- `Π x:A. B` -/
  | pi (A B : Raw)
  /-- `λ x:A. t`, with `t : B` -/
  | lam (A B t : Raw)
  /-- `f a`, with `f : Π x:A. B` -/
  | app (A B f a : Raw)
  deriving DecidableEq, Repr

namespace Raw

/-- A renaming under one binder. -/
def upR (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => r n + 1

def ren : (Nat → Nat) → Raw → Raw
  | r, var i => var (r i)
  | _, univ => univ
  | r, pi A B => pi (ren r A) (ren (upR r) B)
  | r, lam A B t => lam (ren r A) (ren (upR r) B) (ren (upR r) t)
  | r, app A B f a => app (ren r A) (ren (upR r) B) (ren r f) (ren r a)

/-- Weakening. -/
abbrev wk (t : Raw) : Raw := t.ren Nat.succ

/-- A substitution under one binder. -/
def ups (s : Nat → Raw) : Nat → Raw
  | 0 => var 0
  | n + 1 => (s n).wk

def sub : (Nat → Raw) → Raw → Raw
  | s, var i => s i
  | _, univ => univ
  | s, pi A B => pi (sub s A) (sub (ups s) B)
  | s, lam A B t => lam (sub s A) (sub (ups s) B) (sub (ups s) t)
  | s, app A B f a => app (sub s A) (sub (ups s) B) (sub s f) (sub s a)

/-- The substitution `a, 0, 1, …`. -/
def single (a : Raw) : Nat → Raw
  | 0 => a
  | n + 1 => var n

/-- `B[a]`. -/
abbrev inst (B a : Raw) : Raw := B.sub (single a)

end Raw

open Raw

/-- Judgements. -/
inductive J where
  /-- `A type` -/
  | ty (A : Raw)
  /-- `t : A` -/
  | tm (t A : Raw)
  /-- `A ≡ B` -/
  | eqty (A B : Raw)
  /-- `t ≡ s : A` -/
  | eqtm (t s A : Raw)

def J.map (f : Raw → Raw) : J → J
  | ty A => ty (f A) | tm t A => tm (f t) (f A)
  | eqty A B => eqty (f A) (f B) | eqtm t s A => eqtm (f t) (f s) (f A)

/-- `Der Γ j`: the derivations of `Γ ⊢ j`. The head of `Γ` is variable `0`. As in `TT.lean`, the
rule without premises is stated in the empty context and weakened. A rule has as premises what
its interpretation needs, when it is a presupposition of the rule. -/
inductive Der : List Raw → J → Type where
  -- structure
  | var {Γ A} : Der Γ (.ty A) → Der (A :: Γ) (.tm (var 0) A.wk)
  | wk {Γ A j} : Der Γ (.ty A) → Der Γ j → Der (A :: Γ) (j.map wk)
  | sub {Γ A a j} : Der (A :: Γ) j → Der Γ (.tm a A) → Der Γ (j.map (inst · a))
  -- equality
  | rflTy {Γ A} : Der Γ (.ty A) → Der Γ (.eqty A A)
  | symTy {Γ A B} : Der Γ (.eqty A B) → Der Γ (.eqty B A)
  | trTy {Γ A B C} : Der Γ (.eqty A B) → Der Γ (.eqty B C) → Der Γ (.eqty A C)
  | rfl {Γ t A} : Der Γ (.tm t A) → Der Γ (.eqtm t t A)
  | sym {Γ t s A} : Der Γ (.eqtm t s A) → Der Γ (.eqtm s t A)
  | tr {Γ t s r A} : Der Γ (.eqtm t s A) → Der Γ (.eqtm s r A) → Der Γ (.eqtm t r A)
  | conv {Γ t A B} : Der Γ (.tm t A) → Der Γ (.eqty A B) → Der Γ (.tm t B)
  | convEq {Γ t s A B} : Der Γ (.eqtm t s A) → Der Γ (.eqty A B) → Der Γ (.eqtm t s B)
  | congTy {Γ A B a a'} : Der (A :: Γ) (.ty B) → Der Γ (.tm a A) → Der Γ (.tm a' A) →
      Der Γ (.eqtm a a' A) → Der Γ (.eqty (B.inst a) (B.inst a'))
  | cong {Γ A B t a a'} : Der (A :: Γ) (.tm t B) → Der Γ (.tm a A) → Der Γ (.tm a' A) →
      Der Γ (.eqtm a a' A) → Der Γ (.eqtm (t.inst a) (t.inst a') (B.inst a))
  -- Type
  | univ : Der [] (.ty univ)
  | el {Γ A} : Der Γ (.tm A univ) → Der Γ (.ty A)
  | elEq {Γ A B} : Der Γ (.eqtm A B univ) → Der Γ (.eqty A B)
  -- Π
  | pi {Γ A B} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.ty (pi A B))
  | piU {Γ A B} : Der Γ (.tm A univ) → Der (A :: Γ) (.tm B univ) → Der Γ (.tm (pi A B) univ)
  | piEq {Γ A A' B B'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqty B B') →
      Der Γ (.eqty (pi A B) (pi A' B'))
  | lam {Γ A B t} : Der Γ (.ty A) → Der (A :: Γ) (.tm t B) → Der Γ (.tm (lam A B t) (pi A B))
  | lamEq {Γ A A' B B' t t'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqty B B') →
      Der (A :: Γ) (.eqtm t t' B) → Der Γ (.eqtm (lam A B t) (lam A' B' t') (pi A B))
  | app {Γ A B f a} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.tm f (pi A B)) →
      Der Γ (.tm a A) → Der Γ (.tm (app A B f a) (B.inst a))
  | appEq {Γ A A' B B' f f' a a'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqty B B') →
      Der Γ (.eqtm f f' (pi A B)) → Der Γ (.eqtm a a' A) →
      Der Γ (.eqtm (app A B f a) (app A' B' f' a') (B.inst a))
  | beta {Γ A B t a} : Der (A :: Γ) (.tm t B) → Der Γ (.tm a A) →
      Der Γ (.eqtm (app A B (lam A B t) a) (t.inst a) (B.inst a))
  | eta {Γ A B f} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.tm f (pi A B)) →
      Der Γ (.eqtm (lam A B (app A.wk (B.ren (upR .succ)) f.wk (var 0))) f (pi A B))

/-! A derivation of `⊢ λA:Type. λx:A. x : Π A:Type. Π x:A. A`, with annotations. -/

/-- `Type ⊢ A type`, for the variable `A : Type`. -/
def dVarTy : Der [univ] (.ty (var 0)) := .el (.var .univ)

/-- `⊢ λA:Type. λx:A. x : Π A:Type. Π x:A. A`. -/
def dPolyId : Der [] (.tm (lam univ (pi (var 0) (var 1)) (lam (var 0) (var 1) (var 0)))
    (pi univ (pi (var 0) (var 1)))) :=
  .lam .univ (.lam dVarTy (.var dVarTy))

end TTinZFC.Coherence
