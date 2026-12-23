import TTinZFC.FOL
/-!
# The type theory

Raw terms, and one inductive family of derivations. Types are Russell style: `A : Type` is a type.
Types: `0`, `1`, the booleans `2` with `ite`, dependent products `Π` and sums `Σ` with β and η,
W-types with `sup` and recursion `wrec`, identity types `Id` with equality reflection, an
impredicative universe `Prop` of proof-irrelevant propositions with `PLift : Prop → Type`, and one
universe `Type`, which contains `0`, `1`, `2` and `Prop` and is closed under `Π`, `Σ`, `W` and
`Id`.
-/

namespace TTinZFC

inductive Tm where
  | var (i : Nat)
  | univ | prop | empty | unit | bool
  | pi (A B : Tm) | sig (A B : Tm) | id (A a b : Tm)
  | lam (A t : Tm) | app (f a : Tm)
  | pair (a b : Tm) | fst (p : Tm) | snd (p : Tm)
  | star | refl | abort (t : Tm)
  | tt | ff | ite (c t e : Tm)
  | plift (p : Tm) | all (A P : Tm)
  /-- proofs: `allI t : PLift (∀x:A.P)`, `allE h a : PLift P[a]`, `exf h : 0` for `h : PLift ⊥` -/
  | allI (t : Tm) | allE (h a : Tm) | exf (h : Tm)
  /-- `W x:A. B`; `sup a f`; `wrec A B d w`, where the step `d` binds `x`, `f`, and the induction
  hypothesis `h`, which is variable `0` -/
  | W (A B : Tm) | sup (a f : Tm) | wrec (A B d w : Tm)
  deriving DecidableEq, Repr

namespace Tm

def ren : (Nat → Nat) → Tm → Tm
  | r, var i => var (r i)
  | _, univ => univ | _, prop => prop | _, empty => empty | _, unit => unit | _, bool => bool
  | r, pi A B => pi (ren r A) (ren (Fml.up r) B)
  | r, sig A B => sig (ren r A) (ren (Fml.up r) B)
  | r, id A a b => id (ren r A) (ren r a) (ren r b)
  | r, lam A t => lam (ren r A) (ren (Fml.up r) t)
  | r, app f a => app (ren r f) (ren r a)
  | r, pair a b => pair (ren r a) (ren r b) | r, fst p => fst (ren r p) | r, snd p => snd (ren r p)
  | _, star => star | _, refl => refl | r, abort t => abort (ren r t)
  | _, tt => tt | _, ff => ff | r, ite c t e => ite (ren r c) (ren r t) (ren r e)
  | r, plift p => plift (ren r p) | r, all A P => all (ren r A) (ren (Fml.up r) P)
  | r, allI t => allI (ren (Fml.up r) t)
  | r, allE h a => allE (ren r h) (ren r a) | r, exf h => exf (ren r h)
  | r, W A B => W (ren r A) (ren (Fml.up r) B) | r, sup a f => sup (ren r a) (ren r f)
  | r, wrec A B d w =>
    wrec (ren r A) (ren (Fml.up r) B) (ren (Fml.up (Fml.up (Fml.up r))) d) (ren r w)

/-- Weakening. -/
abbrev wk (t : Tm) : Tm := t.ren Nat.succ

def ups (s : Nat → Tm) : Nat → Tm := cons (var 0) fun n => (s n).wk

def sub : (Nat → Tm) → Tm → Tm
  | s, var i => s i
  | _, univ => univ | _, prop => prop | _, empty => empty | _, unit => unit | _, bool => bool
  | s, pi A B => pi (sub s A) (sub (ups s) B)
  | s, sig A B => sig (sub s A) (sub (ups s) B)
  | s, id A a b => id (sub s A) (sub s a) (sub s b)
  | s, lam A t => lam (sub s A) (sub (ups s) t)
  | s, app f a => app (sub s f) (sub s a)
  | s, pair a b => pair (sub s a) (sub s b) | s, fst p => fst (sub s p) | s, snd p => snd (sub s p)
  | _, star => star | _, refl => refl | s, abort t => abort (sub s t)
  | _, tt => tt | _, ff => ff | s, ite c t e => ite (sub s c) (sub s t) (sub s e)
  | s, plift p => plift (sub s p) | s, all A P => all (sub s A) (sub (ups s) P)
  | s, allI t => allI (sub (ups s) t)
  | s, allE h a => allE (sub s h) (sub s a) | s, exf h => exf (sub s h)
  | s, W A B => W (sub s A) (sub (ups s) B) | s, sup a f => sup (sub s a) (sub s f)
  | s, wrec A B d w => wrec (sub s A) (sub (ups s) B) (sub (ups (ups (ups s))) d) (sub s w)

/-- `B[a]`. -/
abbrev inst (B a : Tm) : Tm := B.sub (cons a var)

/-- `⊥ := ∀ p : Prop. p`. -/
abbrev bot : Tm := all prop (var 0)

/-- `C`, over `Γ, w : W A B`, at `f b` in the context `Γ, x, f, b`. -/
abbrev atSub (C : Tm) : Tm := C.sub (cons (app (var 1) (var 0)) fun n => var (n + 3))
/-- `C` at `sup x f` in the context `Γ, x, f, h`. -/
abbrev atSup (C : Tm) : Tm := C.sub (cons (sup (var 2) (var 1)) fun n => var (n + 3))
/-- The context `Γ, x : A, f : B(x) → W A B, h : Π b : B(x). C(f b)` of the step. -/
abbrev stepCtx (A B C : Tm) (Γ : List Tm) : List Tm :=
  pi B.wk (atSub C) :: pi B (W A B).wk.wk :: A :: Γ
/-- `λ b : B(a). wrec A B d (f b)`. -/
abbrev recs (A B d a f : Tm) : Tm :=
  lam (B.inst a) (wrec A.wk (B.ren (Fml.up .succ)) (d.ren (Fml.up (Fml.up (Fml.up .succ))))
    (app f.wk (var 0)))

end Tm
open Tm

/-- Judgements. -/
inductive J where
  /-- `A type` -/
  | ty (A : Tm)
  /-- `t : A` -/
  | tm (t A : Tm)
  /-- `A ≡ B` -/
  | eqty (A B : Tm)
  /-- `t ≡ s : A` -/
  | eqtm (t s A : Tm)

def J.map (f : Tm → Tm) : J → J
  | ty A => ty (f A) | tm t A => tm (f t) (f A)
  | eqty A B => eqty (f A) (f B) | eqtm t s A => eqtm (f t) (f s) (f A)

/-- `Der Γ j`: the derivations of the judgement `Γ ⊢ j`. It is a type, not a proposition, so that
derivations can be translated into ZFC proofs by recursion. The head of `Γ` is variable `0`.
Rules without premises are stated in the empty context and weakened, so that contexts are
well formed (`Der.ctx`). -/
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
  | piU {Γ A B} : Der Γ (.tm A univ) → Der (A :: Γ) (.tm B univ) → Der Γ (.tm (pi A B) univ)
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
  -- Σ
  | sig {Γ A B} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.ty (sig A B))
  | sigU {Γ A B} : Der Γ (.tm A univ) → Der (A :: Γ) (.tm B univ) → Der Γ (.tm (sig A B) univ)
  | sigEq {Γ A A' B B'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqty B B') →
      Der Γ (.eqty (sig A B) (sig A' B'))
  | pair {Γ A B a b} : Der (A :: Γ) (.ty B) → Der Γ (.tm a A) → Der Γ (.tm b (B.inst a)) →
      Der Γ (.tm (pair a b) (sig A B))
  | fst {Γ A B p} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.tm p (sig A B)) →
      Der Γ (.tm (fst p) A)
  | snd {Γ A B p} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.tm p (sig A B)) →
      Der Γ (.tm (snd p) (B.inst (fst p)))
  | fstB {Γ A B a b} : Der (A :: Γ) (.ty B) → Der Γ (.tm a A) → Der Γ (.tm b (B.inst a)) →
      Der Γ (.eqtm (fst (pair a b)) a A)
  | sndB {Γ A B a b} : Der (A :: Γ) (.ty B) → Der Γ (.tm a A) → Der Γ (.tm b (B.inst a)) →
      Der Γ (.eqtm (snd (pair a b)) b (B.inst a))
  | sigEta {Γ A B p} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.tm p (sig A B)) →
      Der Γ (.eqtm (pair (fst p) (snd p)) p (sig A B))
  -- Id
  | id {Γ A a b} : Der Γ (.ty A) → Der Γ (.tm a A) → Der Γ (.tm b A) → Der Γ (.ty (id A a b))
  | idU {Γ A a b} : Der Γ (.tm A univ) → Der Γ (.tm a A) → Der Γ (.tm b A) →
      Der Γ (.tm (id A a b) univ)
  | idEq {Γ A A' a a' b b'} : Der Γ (.eqty A A') → Der Γ (.eqtm a a' A) → Der Γ (.eqtm b b' A) →
      Der Γ (.eqty (id A a b) (id A' a' b'))
  | refl {Γ A a} : Der Γ (.tm a A) → Der Γ (.tm refl (id A a a))
  | reflect {Γ A a b p} : Der Γ (.tm p (id A a b)) → Der Γ (.tm a A) → Der Γ (.tm b A) →
      Der Γ (.eqtm a b A)
  | uip {Γ A a b p} : Der Γ (.tm p (id A a b)) → Der Γ (.eqtm p refl (id A a b))
  -- 2
  | bool : Der [] (.tm bool univ)
  | tt : Der [] (.tm tt bool)
  | ff : Der [] (.tm ff bool)
  | ite {Γ C c t e} : Der (bool :: Γ) (.ty C) → Der Γ (.tm c bool) →
      Der Γ (.tm t (C.inst tt)) → Der Γ (.tm e (C.inst ff)) → Der Γ (.tm (ite c t e) (C.inst c))
  | iteT {Γ C t e} : Der (bool :: Γ) (.ty C) →
      Der Γ (.tm t (C.inst tt)) → Der Γ (.tm e (C.inst ff)) →
      Der Γ (.eqtm (ite tt t e) t (C.inst tt))
  | iteF {Γ C t e} : Der (bool :: Γ) (.ty C) →
      Der Γ (.tm t (C.inst tt)) → Der Γ (.tm e (C.inst ff)) →
      Der Γ (.eqtm (ite ff t e) e (C.inst ff))
  -- Prop
  | prop : Der [] (.tm prop univ)
  | plift {Γ p} : Der Γ (.tm p prop) → Der Γ (.tm (plift p) univ)
  | all {Γ A P} : Der Γ (.ty A) → Der (A :: Γ) (.tm P prop) → Der Γ (.tm (all A P) prop)
  | allEq {Γ A A' P P'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqtm P P' prop) →
      Der Γ (.eqtm (all A P) (all A' P') prop)
  | allI {Γ A P t} : Der Γ (.ty A) → Der (A :: Γ) (.tm P prop) → Der (A :: Γ) (.tm t (plift P)) →
      Der Γ (.tm (allI t) (plift (all A P)))
  | allE {Γ A P h a} : Der (A :: Γ) (.tm P prop) → Der Γ (.tm h (plift (all A P))) →
      Der Γ (.tm a A) → Der Γ (.tm (allE h a) (plift (P.inst a)))
  | irr {Γ p s t} : Der Γ (.tm p prop) → Der Γ (.tm s (plift p)) → Der Γ (.tm t (plift p)) →
      Der Γ (.eqtm s t (plift p))
  | exf {Γ h} : Der Γ (.tm h (plift bot)) → Der Γ (.tm (exf h) empty)
  -- W
  | W {Γ A B} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der Γ (.ty (W A B))
  | WU {Γ A B} : Der Γ (.tm A univ) → Der (A :: Γ) (.tm B univ) → Der Γ (.tm (W A B) univ)
  | WEq {Γ A A' B B'} : Der Γ (.eqty A A') → Der (A :: Γ) (.eqty B B') →
      Der Γ (.eqty (W A B) (W A' B'))
  | sup {Γ A B a f} : Der (A :: Γ) (.ty B) → Der Γ (.tm a A) →
      Der Γ (.tm f (pi (B.inst a) (W A B).wk)) → Der Γ (.tm (sup a f) (W A B))
  | wrec {Γ A B C d w} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der (W A B :: Γ) (.ty C) →
      Der (stepCtx A B C Γ) (.tm d (atSup C)) → Der Γ (.tm w (W A B)) →
      Der Γ (.tm (wrec A B d w) (C.inst w))
  | wrecEq {Γ A A' B B' C d d' w} : Der (W A B :: Γ) (.ty C) → Der Γ (.eqty A A') →
      Der (A :: Γ) (.eqty B B') → Der (stepCtx A B C Γ) (.tm d (atSup C)) →
      Der (stepCtx A B C Γ) (.eqtm d d' (atSup C)) → Der Γ (.tm w (W A B)) →
      Der Γ (.eqtm (wrec A B d w) (wrec A' B' d' w) (C.inst w))
  | wrecB {Γ A B C d a f} : Der Γ (.ty A) → Der (A :: Γ) (.ty B) → Der (W A B :: Γ) (.ty C) →
      Der (stepCtx A B C Γ) (.tm d (atSup C)) → Der Γ (.tm a A) →
      Der Γ (.tm f (pi (B.inst a) (W A B).wk)) →
      Der Γ (.eqtm (wrec A B d (sup a f))
        (d.sub (cons (recs A B d a f) (cons f (cons a var)))) (C.inst (sup a f)))

/-- Well-formed contexts. -/
inductive Ctx : List Tm → Type where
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

end TTinZFC
