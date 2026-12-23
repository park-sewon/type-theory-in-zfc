import TTinZFC.FOL
/-!
# The type theory

Raw terms, and one inductive family of derivations. Types are Russell style: `A : Type` is a type.
Types: one universe `Type`, which contains `0` and `1`, and dependent products `Π` with β and η.
-/

namespace TTinZFC

inductive Tm where
  | var (i : Nat)
  | univ | empty | unit
  | pi (A B : Tm) | lam (A t : Tm) | app (f a : Tm)
  | star | abort (t : Tm)
  deriving DecidableEq, Repr

namespace Tm

def ren : (Nat → Nat) → Tm → Tm
  | r, var i => var (r i)
  | _, univ => univ | _, empty => empty | _, unit => unit
  | r, pi A B => pi (ren r A) (ren (Fml.up r) B)
  | r, lam A t => lam (ren r A) (ren (Fml.up r) t)
  | r, app f a => app (ren r f) (ren r a)
  | _, star => star | r, abort t => abort (ren r t)

/-- Weakening. -/
abbrev wk (t : Tm) : Tm := t.ren Nat.succ

def ups (s : Nat → Tm) : Nat → Tm := cons (var 0) fun n => (s n).wk

def sub : (Nat → Tm) → Tm → Tm
  | s, var i => s i
  | _, univ => univ | _, empty => empty | _, unit => unit
  | s, pi A B => pi (sub s A) (sub (ups s) B)
  | s, lam A t => lam (sub s A) (sub (ups s) t)
  | s, app f a => app (sub s f) (sub s a)
  | _, star => star | s, abort t => abort (sub s t)

/-- `B[a]`. -/
abbrev inst (B a : Tm) : Tm := B.sub (cons a var)

end Tm
open Tm

/-- Judgements. -/
inductive J where
  | ty (A : Tm) | tm (t A : Tm) | eqty (A B : Tm) | eqtm (t s A : Tm)

def J.map (f : Tm → Tm) : J → J
  | ty A => ty (f A) | tm t A => tm (f t) (f A)
  | eqty A B => eqty (f A) (f B) | eqtm t s A => eqtm (f t) (f s) (f A)

/-- `Der Γ j`: the derivations of the judgement `Γ ⊢ j`. It is a type, not a proposition, so that
derivations can be translated into ZFC proofs by recursion. The head of `Γ` is variable `0`.
Rules without premises are stated in the empty context and weakened, so that contexts are
well formed. -/
inductive Der : List Tm → J → Type where
  -- structure
  | var {Γ A} : Der Γ (.ty A) → Der (A :: Γ) (.tm (var 0) A.wk)
  | wk {Γ A j} : Der Γ (.ty A) → Der Γ j → Der (A :: Γ) (j.map .wk)
  | sub {Γ A a j} : Der (A :: Γ) j → Der Γ (.tm a A) → Der Γ (j.map (.inst · a))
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
  -- 0
  | empty : Der [] (.tm empty univ)
  | abort {Γ C t} : Der Γ (.ty C) → Der Γ (.tm t empty) → Der Γ (.tm (abort t) C)
  -- 1
  | unit : Der [] (.tm unit univ)
  | star : Der [] (.tm star unit)
  | unitEta {Γ t} : Der Γ (.tm t unit) → Der Γ (.eqtm t star unit)
  -- Π
  | pi {Γ A B} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.ty (pi A B))
  | piEq {Γ A A' B B'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqty B B') →
      Der Γ (.eqty (pi A B) (pi A' B'))
  | lam {Γ A B t} : Der Γ (.ty A) → Der (A :: Γ) (.tm t B) → Der Γ (.tm (lam A t) (pi A B))
  | lamEq {Γ A A' B t t'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqtm t t' B) →
      Der Γ (.eqtm (lam A t) (lam A' t') (pi A B))
  | app {Γ A B f a} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.tm f (pi A B)) →
      Der Γ (.tm a A) → Der Γ (.tm (app f a) (B.inst a))
  | beta {Γ A B t a} : Der (A :: Γ) (.tm t B) → Der Γ (.tm a A) →
      Der Γ (.eqtm (app (lam A t) a) (t.inst a) (B.inst a))
  | eta {Γ A B f} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.tm f (pi A B)) →
      Der Γ (.eqtm (lam A (app f.wk (var 0))) f (pi A B))

end TTinZFC
