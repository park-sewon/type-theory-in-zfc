/-!
# The type theory, with annotated terms

Raw terms, and one inductive family of derivations. Types are Russell style: `A : Type` is a type.
Types: `0`, `1`, the booleans `2` with `ite`, dependent products `Π` and sums `Σ` with β and η,
W-types with `sup` and recursion `wrec`, identity types `Id` with equality reflection, an
impredicative universe `Prop` of proof-irrelevant propositions with `PLift : Prop → Type`, and one
universe `Type`, which contains `0`, `1`, `2` and `Prop` and is closed under `Π`, `Σ`, `W` and
`Id`.

A term carries the annotations that its interpretation in a category with families needs: the
types of its arguments that the term does not determine. For example `app A B f a` records the
domain `A` and the codomain `B` of `f`, and `ite C c t e` the motive `C`. Variables are de Bruijn
indices. A variable is bound in `B` in `pi A B`, `sig A B`, `W A B`, `lam A B t`, `app A B f a`,
`pair A B a b`, `fst A B p`, `snd A B p` and `sup A B a f`; in `t` in `lam A B t`; in `C` in
`ite C c t e`; in `P` in `all A P`, `allI A P t` and `allE A P h a`; in `t` in `allI A P t`; in `B`
and `C` in `wrec A B C d w`; and three variables are bound in `d` in `wrec A B C d w`.

The rules are those of a dependent type theory with these types. Each annotated term has a
congruence rule, in which its annotations may be replaced by equal ones.
-/

namespace TTinZFC.Coherence

/-- Annotated raw terms. -/
inductive Raw where
  | var (i : Nat)
  | univ | prop | empty | unit | bool
  /-- `Π x:A. B`, `Σ x:A. B`, `Id A a b` -/
  | pi (A B : Raw) | sig (A B : Raw) | id (A a b : Raw)
  /-- `λ x:A. t` with `t : B`; `f a` with `f : Π x:A. B` -/
  | lam (A B t : Raw) | app (A B f a : Raw)
  /-- `⟨a, b⟩`, `fst p` and `snd p`, in `Σ x:A. B` -/
  | pair (A B a b : Raw) | fst (A B p : Raw) | snd (A B p : Raw)
  /-- `⋆ : 1`, `refl : Id A a a`, `abort t : C` for `t : 0` -/
  | star | refl (A a : Raw) | abort (C t : Raw)
  /-- `tt`, `ff`, and `ite c t e : C[c]`, with the motive `C` over `2` -/
  | tt | ff | ite (C c t e : Raw)
  /-- `PLift p : Type` for `p : Prop`, and `∀ x:A. P : Prop` -/
  | plift (p : Raw) | all (A P : Raw)
  /-- proofs: `allI t : PLift (∀x:A.P)`, `allE h a : PLift P[a]`, `exf h : 0` for `h : PLift ⊥` -/
  | allI (A P t : Raw) | allE (A P h a : Raw) | exf (h : Raw)
  /-- `W x:A. B`; `sup a f`; `wrec A B C d w : C[w]`, where the step `d` binds `x`, `f`, and the
  induction hypothesis `h`, which is variable `0` -/
  | W (A B : Raw) | sup (A B a f : Raw) | wrec (A B C d w : Raw)
  deriving DecidableEq, Repr

namespace Raw

/-- A renaming under one binder. -/
def upR (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => r n + 1

def ren : (Nat → Nat) → Raw → Raw
  | r, var i => var (r i)
  | _, univ => univ | _, prop => prop | _, empty => empty | _, unit => unit | _, bool => bool
  | r, pi A B => pi (ren r A) (ren (upR r) B)
  | r, sig A B => sig (ren r A) (ren (upR r) B)
  | r, id A a b => id (ren r A) (ren r a) (ren r b)
  | r, lam A B t => lam (ren r A) (ren (upR r) B) (ren (upR r) t)
  | r, app A B f a => app (ren r A) (ren (upR r) B) (ren r f) (ren r a)
  | r, pair A B a b => pair (ren r A) (ren (upR r) B) (ren r a) (ren r b)
  | r, fst A B p => fst (ren r A) (ren (upR r) B) (ren r p)
  | r, snd A B p => snd (ren r A) (ren (upR r) B) (ren r p)
  | _, star => star
  | r, refl A a => refl (ren r A) (ren r a)
  | r, abort C t => abort (ren r C) (ren r t)
  | _, tt => tt | _, ff => ff
  | r, ite C c t e => ite (ren (upR r) C) (ren r c) (ren r t) (ren r e)
  | r, plift p => plift (ren r p)
  | r, all A P => all (ren r A) (ren (upR r) P)
  | r, allI A P t => allI (ren r A) (ren (upR r) P) (ren (upR r) t)
  | r, allE A P h a => allE (ren r A) (ren (upR r) P) (ren r h) (ren r a)
  | r, exf h => exf (ren r h)
  | r, W A B => W (ren r A) (ren (upR r) B)
  | r, sup A B a f => sup (ren r A) (ren (upR r) B) (ren r a) (ren r f)
  | r, wrec A B C d w =>
    wrec (ren r A) (ren (upR r) B) (ren (upR r) C) (ren (upR (upR (upR r))) d) (ren r w)

/-- Weakening. -/
abbrev wk (t : Raw) : Raw := t.ren Nat.succ

/-- A substitution under one binder. -/
def ups (s : Nat → Raw) : Nat → Raw
  | 0 => var 0
  | n + 1 => (s n).wk

def sub : (Nat → Raw) → Raw → Raw
  | s, var i => s i
  | _, univ => univ | _, prop => prop | _, empty => empty | _, unit => unit | _, bool => bool
  | s, pi A B => pi (sub s A) (sub (ups s) B)
  | s, sig A B => sig (sub s A) (sub (ups s) B)
  | s, id A a b => id (sub s A) (sub s a) (sub s b)
  | s, lam A B t => lam (sub s A) (sub (ups s) B) (sub (ups s) t)
  | s, app A B f a => app (sub s A) (sub (ups s) B) (sub s f) (sub s a)
  | s, pair A B a b => pair (sub s A) (sub (ups s) B) (sub s a) (sub s b)
  | s, fst A B p => fst (sub s A) (sub (ups s) B) (sub s p)
  | s, snd A B p => snd (sub s A) (sub (ups s) B) (sub s p)
  | _, star => star
  | s, refl A a => refl (sub s A) (sub s a)
  | s, abort C t => abort (sub s C) (sub s t)
  | _, tt => tt | _, ff => ff
  | s, ite C c t e => ite (sub (ups s) C) (sub s c) (sub s t) (sub s e)
  | s, plift p => plift (sub s p)
  | s, all A P => all (sub s A) (sub (ups s) P)
  | s, allI A P t => allI (sub s A) (sub (ups s) P) (sub (ups s) t)
  | s, allE A P h a => allE (sub s A) (sub (ups s) P) (sub s h) (sub s a)
  | s, exf h => exf (sub s h)
  | s, W A B => W (sub s A) (sub (ups s) B)
  | s, sup A B a f => sup (sub s A) (sub (ups s) B) (sub s a) (sub s f)
  | s, wrec A B C d w =>
    wrec (sub s A) (sub (ups s) B) (sub (ups s) C) (sub (ups (ups (ups s))) d) (sub s w)

/-- The substitution `a, 0, 1, …`. -/
def single (a : Raw) : Nat → Raw
  | 0 => a
  | n + 1 => var n

/-- `B[a]`. -/
abbrev inst (B a : Raw) : Raw := B.sub (single a)

/-- `⊥ := ∀ p : Prop. p`. -/
abbrev bot : Raw := all prop (var 0)

/-- The substitution `t, 3, 4, …`: over `Γ, x, y, z`, the variable `0` of `Γ, w` is `t`. -/
def at3 (t : Raw) : Nat → Raw
  | 0 => t
  | n + 1 => var (n + 3)

/-- `C`, over `Γ, w : W A B`, at `f b` in the context `Γ, x, f, b`. -/
abbrev atSub (A B C : Raw) : Raw :=
  C.sub (at3 (app B.wk.wk (W A B).wk.wk.wk.wk (var 1) (var 0)))
/-- `C` at `sup x f` in the context `Γ, x, f, h`. -/
abbrev atSup (A B C : Raw) : Raw :=
  C.sub (at3 (sup A.wk.wk.wk (B.ren (upR (· + 3))) (var 2) (var 1)))
/-- The context `Γ, x : A, f : B(x) → W A B, h : Π b : B(x). C(f b)` of the step. -/
abbrev stepCtx (A B C : Raw) (Γ : List Raw) : List Raw :=
  pi B.wk (atSub A B C) :: pi B (W A B).wk.wk :: A :: Γ
/-- `f b` over `Γ, b : B(a)`, for `f : B(a) → W A B`. -/
abbrev recArg (A B a f : Raw) : Raw := app (B.inst a).wk ((W A B).wk.ren (upR .succ)) f.wk (var 0)
/-- `λ b : B(a). wrec A B C d (f b)`. -/
abbrev recs (A B C d a f : Raw) : Raw :=
  lam (B.inst a) ((C.ren (upR .succ)).inst (recArg A B a f))
    (wrec A.wk (B.ren (upR .succ)) (C.ren (upR .succ)) (d.ren (upR (upR (upR .succ))))
      (recArg A B a f))
/-- The substitution `r, f, a, 0, 1, …`. -/
def sub3 (a f r : Raw) : Nat → Raw
  | 0 => r
  | 1 => f
  | 2 => a
  | n + 3 => var n

end Raw

open Raw

/-! The binding of the annotated terms, in renaming and substitution: the variable `1`, bound
outside, is renamed (weakened) and substituted, and the variable `0`, bound by the term, is not. -/

example : (lam (var 1) (var 1) (var 0)).wk = lam (var 2) (var 2) (var 0) := rfl
example : (lam (var 1) (var 1) (var 0)).inst star = lam (var 0) star (var 0) := rfl
example : (app (var 0) (var 1) (var 0) (var 0)).inst star = app star star star star := rfl
example : (pi (var 0) (var 1)).inst unit = pi unit unit := rfl
example : (sig (var 0) (var 0)).inst unit = sig unit (var 0) := rfl
example : (pair (var 0) (var 1) (var 0) (var 0)).inst star = pair star star star star := rfl
example : (fst (var 0) (var 1) (var 0)).wk = fst (var 1) (var 2) (var 1) := rfl
example : (snd (var 0) (var 0) (var 0)).inst star = snd star (var 0) star := rfl
example : (ite (var 1) (var 0) (var 0) (var 0)).inst star = ite star star star star := rfl
example : (ite (var 0) (var 1) (var 1) (var 1)).wk = ite (var 0) (var 2) (var 2) (var 2) := rfl
example : (all (var 0) (var 1)).inst prop = all prop prop := rfl
example : (allI (var 0) (var 1) (var 0)).inst prop = allI prop prop (var 0) := rfl
example : (allE (var 0) (var 1) (var 0) (var 0)).inst star = allE star star star star := rfl
example : (W (var 0) (var 0)).inst unit = W unit (var 0) := rfl
example : (sup (var 0) (var 1) (var 0) (var 0)).inst star = sup star star star star := rfl
example : (wrec (var 0) (var 1) (var 1) (var 3) (var 0)).inst star =
    wrec star star star star star := rfl
example : (wrec (var 0) (var 0) (var 0) (var 2) (var 0)).wk =
    wrec (var 1) (var 0) (var 0) (var 2) (var 1) := rfl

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

/-- `Der Γ j`: the derivations of the judgement `Γ ⊢ j`. It is a type, not a proposition, so that
derivations can be interpreted by recursion. The head of `Γ` is variable `0`. Rules without
premises are stated in the empty context and weakened, so that contexts are well formed
(`Der.ctx`). A rule has as premises what its interpretation needs, when it is a presupposition of
the rule. -/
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
  -- 0
  | empty : Der [] (.tm empty univ)
  | abort {Γ C t} : Der Γ (.ty C) → Der Γ (.tm t empty) → Der Γ (.tm (abort C t) C)
  | abortEq {Γ C C' t t'} : Der Γ (.eqty C C') → Der Γ (.eqtm t t' empty) →
      Der Γ (.eqtm (abort C t) (abort C' t') C)
  -- 1
  | unit : Der [] (.tm unit univ)
  | star : Der [] (.tm star unit)
  | unitEta {Γ t} : Der Γ (.tm t unit) → Der Γ (.eqtm t star unit)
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
  -- Σ
  | sig {Γ A B} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.ty (sig A B))
  | sigU {Γ A B} : Der Γ (.tm A univ) → Der (A :: Γ) (.tm B univ) → Der Γ (.tm (sig A B) univ)
  | sigEq {Γ A A' B B'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqty B B') →
      Der Γ (.eqty (sig A B) (sig A' B'))
  | pair {Γ A B a b} : Der (A :: Γ) (.ty B) → Der Γ (.tm a A) → Der Γ (.tm b (B.inst a)) →
      Der Γ (.tm (pair A B a b) (sig A B))
  | pairEq {Γ A A' B B' a a' b b'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqty B B') →
      Der Γ (.eqtm a a' A) → Der Γ (.eqtm b b' (B.inst a)) →
      Der Γ (.eqtm (pair A B a b) (pair A' B' a' b') (sig A B))
  | fst {Γ A B p} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.tm p (sig A B)) →
      Der Γ (.tm (fst A B p) A)
  | fstEq {Γ A A' B B' p p'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqty B B') →
      Der Γ (.eqtm p p' (sig A B)) → Der Γ (.eqtm (fst A B p) (fst A' B' p') A)
  | snd {Γ A B p} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.tm p (sig A B)) →
      Der Γ (.tm (snd A B p) (B.inst (fst A B p)))
  | sndEq {Γ A A' B B' p p'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqty B B') →
      Der Γ (.eqtm p p' (sig A B)) →
      Der Γ (.eqtm (snd A B p) (snd A' B' p') (B.inst (fst A B p)))
  | fstB {Γ A B a b} : Der (A :: Γ) (.ty B) → Der Γ (.tm a A) → Der Γ (.tm b (B.inst a)) →
      Der Γ (.eqtm (fst A B (pair A B a b)) a A)
  | sndB {Γ A B a b} : Der (A :: Γ) (.ty B) → Der Γ (.tm a A) → Der Γ (.tm b (B.inst a)) →
      Der Γ (.eqtm (snd A B (pair A B a b)) b (B.inst a))
  | sigEta {Γ A B p} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.tm p (sig A B)) →
      Der Γ (.eqtm (pair A B (fst A B p) (snd A B p)) p (sig A B))
  -- Id
  | id {Γ A a b} : Der Γ (.ty A) → Der Γ (.tm a A) → Der Γ (.tm b A) → Der Γ (.ty (id A a b))
  | idU {Γ A a b} : Der Γ (.tm A univ) → Der Γ (.tm a A) → Der Γ (.tm b A) →
      Der Γ (.tm (id A a b) univ)
  | idEq {Γ A A' a a' b b'} : Der Γ (.eqty A A') → Der Γ (.eqtm a a' A) → Der Γ (.eqtm b b' A) →
      Der Γ (.eqty (id A a b) (id A' a' b'))
  | refl {Γ A a} : Der Γ (.tm a A) → Der Γ (.tm (refl A a) (id A a a))
  | reflEq {Γ A A' a a'} : Der Γ (.eqty A A') → Der Γ (.eqtm a a' A) →
      Der Γ (.eqtm (refl A a) (refl A' a') (id A a a))
  | reflect {Γ A a b p} : Der Γ (.tm p (id A a b)) → Der Γ (.tm a A) → Der Γ (.tm b A) →
      Der Γ (.eqtm a b A)
  | uip {Γ A a b p} : Der Γ (.tm p (id A a b)) → Der Γ (.eqtm p (refl A a) (id A a b))
  -- 2
  | bool : Der [] (.tm bool univ)
  | tt : Der [] (.tm tt bool)
  | ff : Der [] (.tm ff bool)
  | ite {Γ C c t e} : Der (bool :: Γ) (.ty C) → Der Γ (.tm c bool) →
      Der Γ (.tm t (C.inst tt)) → Der Γ (.tm e (C.inst ff)) →
      Der Γ (.tm (ite C c t e) (C.inst c))
  | iteEq {Γ C C' c c' t t' e e'} : Der (bool :: Γ) (.eqty C C') → Der Γ (.eqtm c c' bool) →
      Der Γ (.eqtm t t' (C.inst tt)) → Der Γ (.eqtm e e' (C.inst ff)) →
      Der Γ (.eqtm (ite C c t e) (ite C' c' t' e') (C.inst c))
  | iteT {Γ C t e} : Der (bool :: Γ) (.ty C) →
      Der Γ (.tm t (C.inst tt)) → Der Γ (.tm e (C.inst ff)) →
      Der Γ (.eqtm (ite C tt t e) t (C.inst tt))
  | iteF {Γ C t e} : Der (bool :: Γ) (.ty C) →
      Der Γ (.tm t (C.inst tt)) → Der Γ (.tm e (C.inst ff)) →
      Der Γ (.eqtm (ite C ff t e) e (C.inst ff))
  -- Prop
  | prop : Der [] (.tm prop univ)
  | plift {Γ p} : Der Γ (.tm p prop) → Der Γ (.tm (plift p) univ)
  | all {Γ A P} : Der Γ (.ty A) → Der (A :: Γ) (.tm P prop) → Der Γ (.tm (all A P) prop)
  | allEq {Γ A A' P P'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqtm P P' prop) →
      Der Γ (.eqtm (all A P) (all A' P') prop)
  | allI {Γ A P t} : Der Γ (.ty A) → Der (A :: Γ) (.tm P prop) → Der (A :: Γ) (.tm t (plift P)) →
      Der Γ (.tm (allI A P t) (plift (all A P)))
  | allIEq {Γ A A' P P' t t'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqtm P P' prop) →
      Der (A :: Γ) (.eqtm t t' (plift P)) →
      Der Γ (.eqtm (allI A P t) (allI A' P' t') (plift (all A P)))
  | allE {Γ A P h a} : Der (A :: Γ) (.tm P prop) → Der Γ (.tm h (plift (all A P))) →
      Der Γ (.tm a A) → Der Γ (.tm (allE A P h a) (plift (P.inst a)))
  | allEEq {Γ A A' P P' h h' a a'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqtm P P' prop) →
      Der Γ (.eqtm h h' (plift (all A P))) → Der Γ (.eqtm a a' A) →
      Der Γ (.eqtm (allE A P h a) (allE A' P' h' a') (plift (P.inst a)))
  | irr {Γ p s t} : Der Γ (.tm p prop) → Der Γ (.tm s (plift p)) → Der Γ (.tm t (plift p)) →
      Der Γ (.eqtm s t (plift p))
  | exf {Γ h} : Der Γ (.tm h (plift bot)) → Der Γ (.tm (exf h) empty)
  -- W
  | W {Γ A B} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.ty (W A B))
  | WU {Γ A B} : Der Γ (.tm A univ) → Der (A :: Γ) (.tm B univ) → Der Γ (.tm (W A B) univ)
  | WEq {Γ A A' B B'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqty B B') →
      Der Γ (.eqty (W A B) (W A' B'))
  | sup {Γ A B a f} : Der (A :: Γ) (.ty B) → Der Γ (.tm a A) →
      Der Γ (.tm f (pi (B.inst a) (W A B).wk)) → Der Γ (.tm (sup A B a f) (W A B))
  | supEq {Γ A A' B B' a a' f f'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqty B B') →
      Der Γ (.eqtm a a' A) → Der Γ (.eqtm f f' (pi (B.inst a) (W A B).wk)) →
      Der Γ (.eqtm (sup A B a f) (sup A' B' a' f') (W A B))
  | wrec {Γ A B C d w} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der (W A B :: Γ) (.ty C) →
      Der (stepCtx A B C Γ) (.tm d (atSup A B C)) → Der Γ (.tm w (W A B)) →
      Der Γ (.tm (wrec A B C d w) (C.inst w))
  | wrecEq {Γ A A' B B' C C' d d' w} : Der (W A B :: Γ) (.ty C) → Der Γ (.eqty A A') →
      Der (A :: Γ) (.eqty B B') → Der (W A B :: Γ) (.eqty C C') →
      Der (stepCtx A B C Γ) (.tm d (atSup A B C)) →
      Der (stepCtx A B C Γ) (.eqtm d d' (atSup A B C)) → Der Γ (.tm w (W A B)) →
      Der Γ (.eqtm (wrec A B C d w) (wrec A' B' C' d' w) (C.inst w))
  | wrecB {Γ A B C d a f} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der (W A B :: Γ) (.ty C) →
      Der (stepCtx A B C Γ) (.tm d (atSup A B C)) → Der Γ (.tm a A) →
      Der Γ (.tm f (pi (B.inst a) (W A B).wk)) →
      Der Γ (.eqtm (wrec A B C d (sup A B a f)) (d.sub (sub3 a f (recs A B C d a f)))
        (C.inst (sup A B a f)))

/-- Well-formed contexts. -/
inductive Ctx : List Raw → Type where
  | nil : Ctx []
  | cons {Γ A} : Ctx Γ → Der Γ (.ty A) → Ctx (A :: Γ)

def Ctx.tail {A Γ} : Ctx (A :: Γ) → Ctx Γ | .cons c _ => c

/-- The context of a derivable judgement is well formed. -/
theorem Der.ctx {Γ j} (d : Der Γ j) : Nonempty (Ctx Γ) := by
  induction d
  case var d ih => exact ih.elim fun c => ⟨.cons c d⟩
  case wk d _ ih _ => exact ih.elim fun c => ⟨.cons c d⟩
  all_goals first
    | exact ⟨.nil⟩
    | assumption
    | (rename_i ih; exact ih.elim fun c => ⟨c.tail⟩)

/-! A derivation of `⊢ λA:Type. λx:A. x : Π A:Type. Π x:A. A`, with annotations. -/

/-- `Type ⊢ A type`, for the variable `A : Type`. -/
def dVarTy : Der [univ] (.ty (var 0)) := .el (.var .univ)

/-- `⊢ λA:Type. λx:A. x : Π A:Type. Π x:A. A`. -/
def dPolyId : Der [] (.tm (lam univ (pi (var 0) (var 1)) (lam (var 0) (var 1) (var 0)))
    (pi univ (pi (var 0) (var 1)))) :=
  .lam .univ (.lam dVarTy (.var dVarTy))

end TTinZFC.Coherence
