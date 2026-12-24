import TTinZFC.Admissible
import TTinZFC.ModelExamples
/-! # Arithmetic in the type theory

The language of arithmetic, and its reading in the type theory.

* `ATm n` and `AFml n`: the terms and formulas with at most `n` free variables, as de Bruijn
  indices (`var 0` is the innermost bound variable).
* `ℕ = W b:2. ite b 1 0`, `zero` and `succ` are `N`, `zero` and `succ` of `ModelExamples.lean`.
  Addition and multiplication are closed functions `addR, mulR : ℕ → ℕ → ℕ`, defined by recursion
  on the second argument: `t + s = addR s t` (`plus`) and `t × s = mulR s t` (`times`).
* `t.tm : Raw` and `φ.ty : Raw`: a term is read as a term of `ℕ`, and a formula as a type. `=` is
  `Id ℕ`, `⊥` is `0`, `∧` is a non-dependent `Σ`, `∨` is `Σ b:2. ite b A B`, `→` is a non-dependent
  `Π`, `∀` is `Π` over `ℕ` and `∃` is `Σ` over `ℕ`.
* `t.der` and `φ.tyU`: the derivations that `t : ℕ` and `φ.ty : Type` in the context `ℕ, …, ℕ`
  of the variables (`ctxN n`).
* The computation rules of `+` and `×` (`plus_zero`, `plus_succ`, `times_zero`, `times_succ`).

The tools and the induction on `ℕ` (`natInd`, `natRec_zero`, `natRec_succ`) are those of the branch
`even-odd`. -/

namespace TTinZFC.Arithmetic
open Raw ModelExamples

/-! ## Tools -/

/-- A raw term without free variables: substitution and renaming leave it unchanged. -/
abbrev Closed (t : Raw) : Prop := (∀ s, t.sub s = t) ∧ ∀ r, t.ren r = t

theorem Closed.of_sub {t : Raw} (h : ∀ s, t.sub s = t) : Closed t :=
  ⟨h, fun r => by rw [Raw.ren_eq_sub]; exact h _⟩

theorem sub_var (t : Raw) : t.sub Raw.var = t := by
  have := Raw.ren_eq_sub t _root_.id; rw [Raw.ren_id] at this; exact this.symm

/-- A renaming followed by a substitution that only renames. -/
theorem sub_ren_var {t : Raw} {r r' : Nat → Nat} {s : Nat → Raw} (h : ∀ i, s (r i) = .var (r' i)) :
    (t.ren r).sub s = t.ren r' := by
  rw [sub_ren, Raw.ren_eq_sub]; congr 1; funext i; exact h i

theorem inst_wk (t a : Raw) : (t.ren Nat.succ).sub (single a) = t := by
  have : (t.ren Nat.succ).sub (single a) = t.ren _root_.id := sub_ren_var (fun _ => rfl)
  rw [Raw.ren_id] at this; exact this

theorem wk_wk_sub_ups (t a : Raw) :
    ((t.ren Nat.succ).ren Nat.succ).sub (ups (single a)) = t.ren Nat.succ := by
  rw [sub_ren]; exact sub_ren_var (fun _ => rfl)

/-- A derivation of `j` is a derivation of an equal judgement. -/
def castD {Γ : List Raw} {j j' : J} (h : j = j') (d : Der Γ j) : Der Γ j' := h ▸ d
/-- A derivation in `Γ` is a derivation in an equal context. -/
def castC {Γ Γ' : List Raw} {j : J} (h : Γ = Γ') (d : Der Γ j) : Der Γ' j := h ▸ d

/-- A judgement in the empty context that weakening leaves unchanged holds in every well-formed
context. -/
def lift {j : J} (h : j.map wk = j) (d : Der [] j) : {Γ : List Raw} → Ctx Γ → Der Γ j
  | _, .nil => d
  | _, .cons c dA => castD h (.wk dA (lift h d c))

/-- Rewrites substitutions in closed raw terms. -/
macro "closed" : tactic => `(tactic| first
  | (simp only [J.map, Raw.inst, Raw.wk, Raw.sub, Raw.ren, Raw.ups, Raw.single, Raw.upR,
      Raw.sub3, Raw.at3, Raw.recs, Raw.recArg, List.cons.injEq, and_true, inst_wk, wk_wk_sub_ups, *]
      <;> rfl)
  | rfl)

/-! ## The natural numbers

`ℕ = W b:2. ite b 1 0`, with `zero = sup ff zeroF` and `succ n = sup tt (λ_. n)`, are `N`, `zero`
and `succ` of `ModelExamples.lean`. -/

/-- The type `ite b 1 0` of the arguments of `sup b`, at `tt`, at `ff` and at the variable `k`. -/
abbrev Brt : Raw := ite univ tt unit empty
abbrev Brf : Raw := ite univ ff unit empty
abbrev Bx (k : Nat) : Raw := ite univ (var k) unit empty

/-- `P t : Type`, for a family `P : ℕ → Type`. -/
abbrev fam (P t : Raw) : Raw := app N univ P t
/-- `Π b:B. P (f b)`: the induction hypotheses for `sup x f`, where `B = ite x 1 0`. -/
abbrev hTy (P B f : Raw) : Raw := pi B (fam P (app B.wk N f.wk (var 0)))
/-- `Π n:ℕ. P n → P (succ n)`: the type of the case `succ`. -/
abbrev sucTy (P : Raw) : Raw := pi N (pi (fam P (var 0)) (fam P (succ (var 1))))
/-- `S n ih : P (succ n)`, for `S : Π n:ℕ. P n → P (succ n)`. -/
abbrev appS (P S n ih : Raw) : Raw :=
  app (fam P n) (fam P (succ n.wk)) (app N (pi (fam P (var 0)) (fam P (succ (var 1)))) S n) ih

/-! ### Closed derivations -/

def brT : Der [] (.ty Brt) := .el (.sub br .tt)
def brT_eq : Der [] (.eqty Brt unit) := .elEq (.iteT (C := univ) (.wk bool_ty .univ) .unit .empty)
def starT : Der [] (.tm star Brt) := .conv .star (.symTy brT_eq)

/-! ### Derivations in any context -/

section
variable {Γ : List Raw} (c : Ctx Γ)

def boolG : Der Γ (.ty bool) := lift rfl bool_ty c
def natG : Der Γ (.ty N) := lift rfl N_ty c
def univG : Der Γ (.ty univ) := lift rfl .univ c
def ttG : Der Γ (.tm tt bool) := lift rfl .tt c
def ffG : Der Γ (.tm ff bool) := lift rfl .ff c

/-- `ite x 1 0 : Type`. -/
def brG {x : Raw} (dx : Der Γ (.tm x bool)) : Der Γ (.tm (ite univ x unit empty) univ) :=
  .ite (C := univ) (univG (c.cons (boolG c))) dx (lift rfl .unit c) (lift rfl .empty c)
/-- `ite x 1 0`, over `x : 2`. -/
def brTy : Der (bool :: Γ) (.ty Br) := .el (brG (c.cons (boolG c)) (.var (boolG c)))

/-- `sup x f : ℕ`. -/
def supG {x f : Raw} (dx : Der Γ (.tm x bool))
    (df : Der Γ (.tm f (pi (ite univ x unit empty) N))) : Der Γ (.tm (sup bool Br x f) N) :=
  .sup (brTy c) dx df

/-- `succ n : ℕ`. -/
def succG {n : Raw} (dn : Der Γ (.tm n N)) : Der Γ (.tm (succ n) N) :=
  have dB : Der Γ (.ty Brt) := lift rfl brT c
  supG c (ttG c) (.lam dB (.wk dB dn))

/-- `f a : ℕ`, for `f : B → ℕ`. -/
def appN {B f a : Raw} (dB : Der Γ (.ty B)) (df : Der Γ (.tm f (pi B N))) (da : Der Γ (.tm a B)) :
    Der Γ (.tm (app B N f a) N) :=
  .app dB (natG (c.cons dB)) df da

section
variable {P : Raw} (hP : Closed P) (dP : Der [] (.tm P (pi N univ)))

/-- `P t : Type`. -/
def famU {t : Raw} (dt : Der Γ (.tm t N)) : Der Γ (.tm (fam P t) univ) :=
  .app (natG c) (univG (c.cons (natG c))) (lift (by closed) dP c) dt
def famTy {t : Raw} (dt : Der Γ (.tm t N)) : Der Γ (.ty (fam P t)) := .el (famU c hP dP dt)

/-- `Π b:B. P (f b)` is a type. -/
def hTyG {B f : Raw} (dB : Der Γ (.ty B)) (df : Der Γ (.tm f (pi B N))) : Der Γ (.ty (hTy P B f)) :=
  .pi dB (famTy (c.cons dB) hP dP (appN (c.cons dB) (.wk dB dB) (.wk dB df) (.var dB)))

end
end

/-! ## Induction on ℕ -/

/-- The data of an induction on `ℕ`: a closed family `P : ℕ → Type`, the case
`z : P zero` and the case `S : Π n:ℕ. P n → P (succ n)`. -/
structure Ind where
  P : Raw
  z : Raw
  S : Raw
  hP : Closed P
  hz : Closed z
  hS : Closed S
  dP : Der [] (.tm P (pi N univ))
  dz : Der [] (.tm z (fam P zero))
  dS : Der [] (.tm S (sucTy P))

/-- `S (f ⋆) (h ⋆) : P (succ (f ⋆))`, the step at `sup tt f`. -/
abbrev caseT (P S f h : Raw) : Raw :=
  appS P S (app Brt N f star) (app Brt (fam P (app Brt N f.wk (var 0))) h star)
/-- The motive of the case distinction in the step, over `x : 2`:
`Π f : (ite x 1 0 → ℕ). (Π b. P (f b)) → P (sup x f)`. -/
abbrev D0 (P : Raw) : Raw :=
  pi (pi Br N) (pi (hTy P Br.wk (var 0)) (fam P (sup bool Br (var 2) (var 1))))
/-- The case `tt` of the step: `λf. λh. S (f ⋆) (h ⋆)`. -/
abbrev T0 (P S : Raw) : Raw :=
  lam (pi Brt N) (pi (hTy P Brt (var 0)) (fam P (sup bool Br tt (var 1))))
    (lam (hTy P Brt (var 0)) (fam P (sup bool Br tt (var 1))) (caseT P S (var 1) (var 0)))
/-- The case `ff` of the step: `λf. λh. z`. -/
abbrev F0 (P z : Raw) : Raw :=
  lam (pi Brf N) (pi (hTy P Brf (var 0)) (fam P (sup bool Br ff (var 1))))
    (lam (hTy P Brf (var 0)) (fam P (sup bool Br ff (var 1))) z)
/-- The step of the recursion, over `x : 2, f : ite x 1 0 → ℕ, h : Π b. P (f b)`:
`(ite x T0 F0) f h`. -/
abbrev step (P z S : Raw) : Raw :=
  app (hTy P (Bx 2) (var 1)) (fam P (sup bool Br (var 3) (var 2)))
    (app (pi (Bx 2) N) (pi (hTy P (Bx 3) (var 0)) (fam P (sup bool Br (var 4) (var 1))))
      (ite (D0 P) (var 2) (T0 P S) (F0 P z)) (var 1)) (var 0)
/-- `natRec P z S n : P n`, the recursion on `n` by `wrec`. -/
abbrev natRec (P z S n : Raw) : Raw := wrec bool Br (fam P (var 0)) (step P z S) n

section
variable {Γ : List Raw} (c : Ctx Γ) (m : Ind)

/-- The case `sup tt f`: `S (f ⋆) (h ⋆) : P (sup tt f)`, since `f ≡ λ_. f ⋆` by η and `b ≡ ⋆`. -/
def caseTG {f h : Raw} (df : Der Γ (.tm f (pi Brt N))) (dh : Der Γ (.tm h (hTy m.P Brt f))) :
    Der Γ (.tm (caseT m.P m.S f h) (fam m.P (sup bool Br tt f))) :=
  have hP := m.hP
  have hS := m.hS
  have tyT : Der Γ (.ty Brt) := lift rfl brT c
  have cT := c.cons tyT
  have cN := c.cons (natG c)
  have da : Der Γ (.tm (app Brt N f star) N) := appN c tyT df (lift rfl starT c)
  have dfw : Der (Brt :: Γ) (.tm f.wk (pi Brt N)) := .wk tyT df
  have dih : Der Γ (.tm (app Brt (fam m.P (app Brt N f.wk (var 0))) h star)
      (fam m.P (app Brt N f star))) :=
    castD (by closed) (.app tyT (famTy cT hP m.dP (appN cT (.wk tyT tyT) dfw (.var tyT))) dh
      (lift rfl starT c))
  have tyP0 := famTy cN hP m.dP (.var (natG c))
  have dSty : Der (N :: Γ) (.ty (pi (fam m.P (var 0)) (fam m.P (succ (var 1))))) :=
    .pi tyP0 (famTy (cN.cons tyP0) hP m.dP (succG (cN.cons tyP0) (.wk tyP0 (.var (natG c)))))
  have dSa : Der Γ
      (.tm (app N (pi (fam m.P (var 0)) (fam m.P (succ (var 1)))) m.S (app Brt N f star))
      (pi (fam m.P (app Brt N f star)) (fam m.P (succ (app Brt N f star).wk)))) :=
    castD (by closed) (.app (natG c) dSty (lift (by closed) m.dS c) da)
  have tyPa := famTy c hP m.dP da
  have res : Der Γ (.tm (caseT m.P m.S f h) (fam m.P (succ (app Brt N f star)))) :=
    castD (by closed)
      (.app tyPa (famTy (c.cons tyPa) hP m.dP (succG (c.cons tyPa) (.wk tyPa da))) dSa dih)
  have eq1 : Der (Brt :: Γ) (.eqty Brt unit) := lift rfl brT_eq cT
  have eStar : Der (Brt :: Γ) (.eqtm star (var 0) Brt) :=
    .sym (.convEq (.unitEta (.conv (.var tyT) eq1)) (.symTy eq1))
  have eBody : Der (Brt :: Γ) (.eqtm (app Brt N f.wk star) (app Brt N f.wk (var 0)) N) :=
    .appEq (.rflTy (.wk tyT tyT)) (.rflTy (natG (cT.cons (.wk tyT tyT)))) (.rfl dfw) eStar
  have eLam : Der Γ (.eqtm (lam Brt N (app Brt N f.wk star)) f (pi Brt N)) :=
    .tr (.lamEq (.rflTy tyT) (.rflTy (natG cT)) eBody) (.eta tyT (natG cT) df)
  have eSup : Der Γ (.eqtm (succ (app Brt N f star)) (sup bool Br tt f) N) :=
    .supEq (.rflTy (boolG c)) (.rflTy (brTy c)) (.rfl (ttG c)) eLam
  .conv res (castD (by closed) (.congTy tyP0 (succG c da) (supG c (ttG c) df) eSup))

/-- The case `sup ff f`: `z : P (sup ff f)`, since `f ≡ zeroF` on the empty type. -/
def caseFG {f : Raw} (df : Der Γ (.tm f (pi Brf N))) :
    Der Γ (.tm m.z (fam m.P (sup bool Br ff f))) :=
  have hP := m.hP
  have hz := m.hz
  have tyF : Der Γ (.ty Brf) := lift rfl brF c
  have cF := c.cons tyF
  have v0 : Der (Brf :: Γ) (.tm (var 0) empty) := .conv (.var tyF) (lift rfl brF_eq cF)
  have dt1 : Der (Brf :: Γ) (.tm (abort N (var 0)) N) := .abort (natG cF) v0
  have dt2 : Der (Brf :: Γ) (.tm (app Brf N f.wk (var 0)) N) :=
    appN cF (.wk tyF tyF) (.wk tyF df) (.var tyF)
  have e0 : Der (Brf :: Γ) (.eqtm (abort N (var 0)) (app Brf N f.wk (var 0)) N) :=
    .reflect (.abort (.id (natG cF) dt1 dt2) v0) dt1 dt2
  have eLam : Der Γ (.eqtm zeroF f (pi Brf N)) :=
    .tr (.lamEq (.rflTy tyF) (.rflTy (natG cF)) e0) (.eta tyF (natG cF) df)
  have eSup : Der Γ (.eqtm zero (sup bool Br ff f) N) :=
    .supEq (.rflTy (boolG c)) (.rflTy (brTy c)) (.rfl (ffG c)) eLam
  have cN := c.cons (natG c)
  .conv (lift (by closed) m.dz c) (castD (by closed)
    (.congTy (famTy cN hP m.dP (.var (natG c))) (lift rfl dZero c) (supG c (ffG c) df) eSup))

/-- The motive `D0` of the case distinction is a type over `x : 2`. -/
def D0G : Der (bool :: Γ) (.ty (D0 m.P)) :=
  have c1 := c.cons (boolG c)
  have tyB := brTy c
  have tyF : Der (bool :: Γ) (.ty (pi Br N)) := .pi tyB (natG (c1.cons tyB))
  have c2 := c1.cons tyF
  have tyH := hTyG c2 m.hP m.dP (.wk tyF tyB) (.var tyF)
  have c3 := c2.cons tyH
  .pi tyF (.pi tyH (famTy c3 m.hP m.dP
    (supG c3 (.wk tyH (.wk tyF (.var (boolG c)))) (.wk tyH (.var tyF)))))

/-- The case `tt` of the step. -/
def T0G : Der Γ (.tm (T0 m.P m.S) ((D0 m.P).inst tt)) :=
  have hP := m.hP
  have hS := m.hS
  have tyB : Der Γ (.ty Brt) := lift rfl brT c
  have tyF : Der Γ (.ty (pi Brt N)) := .pi tyB (natG (c.cons tyB))
  have cF := c.cons tyF
  have tyH := hTyG cF hP m.dP (.wk tyF tyB) (.var tyF)
  castD (by closed) (.lam tyF (.lam tyH
    (caseTG (cF.cons tyH) m (.wk tyH (.var tyF)) (castD (by closed) (.var tyH)))))

/-- The case `ff` of the step. -/
def F0G : Der Γ (.tm (F0 m.P m.z) ((D0 m.P).inst ff)) :=
  have hP := m.hP
  have hz := m.hz
  have tyB : Der Γ (.ty Brf) := lift rfl brF c
  have tyF : Der Γ (.ty (pi Brf N)) := .pi tyB (natG (c.cons tyB))
  have cF := c.cons tyF
  have tyH := hTyG cF hP m.dP (.wk tyF tyB) (.var tyF)
  castD (by closed) (.lam tyF (.lam tyH (caseFG (cF.cons tyH) m (.wk tyH (.var tyF)))))

/-- The step `(ite x T0 F0) f h : P (sup x f)`, in the context of `wrec`. -/
def stepG : Der (stepCtx bool Br (fam m.P (var 0)) Γ)
    (.tm (step m.P m.z m.S) (atSup bool Br (fam m.P (var 0)))) :=
  have hP := m.hP
  have hz := m.hz
  have hS := m.hS
  have c1 := c.cons (boolG c)
  have tyB := brTy c
  have tyF : Der (bool :: Γ) (.ty (pi Br N)) := .pi tyB (natG (c1.cons tyB))
  have c2 := c1.cons tyF
  have tyH := hTyG c2 hP m.dP (.wk tyF tyB) (.var tyF)
  have c3 := c2.cons tyH
  have x3 : Der _ (.tm (var 2) bool) := .wk tyH (.wk tyF (.var (boolG c)))
  have f3 : Der _ (.tm (var 1) (pi (Bx 2) N)) := .wk tyH (.var tyF)
  have h3 : Der _ (.tm (var 0) (hTy m.P (Bx 2) (var 1))) := castD (by closed) (.var tyH)
  have E : Der _ (.tm (ite (D0 m.P) (var 2) (T0 m.P m.S) (F0 m.P m.z))
      (pi (pi (Bx 2) N) (pi (hTy m.P (Bx 3) (var 0)) (fam m.P (sup bool Br (var 4) (var 1)))))) :=
    castD (by closed) (.ite (D0G c3 m) x3 (T0G c3 m) (F0G c3 m))
  have tyB2 : Der _ (.ty (Bx 2)) := .el (brG c3 x3)
  have tyF3 : Der _ (.ty (pi (Bx 2) N)) := .pi tyB2 (natG (c3.cons tyB2))
  have c4 := c3.cons tyF3
  have x4 : Der _ (.tm (var 3) bool) := .wk tyF3 x3
  have tyH4 := hTyG c4 hP m.dP (.el (brG c4 x4)) (.var tyF3)
  have c5 := c4.cons tyH4
  have tyR4 : Der _ (.ty (pi (hTy m.P (Bx 3) (var 0)) (fam m.P (sup bool Br (var 4) (var 1))))) :=
    .pi tyH4 (famTy c5 hP m.dP (supG c5 (.wk tyH4 x4) (.wk tyH4 (.var tyF3))))
  have a1 : Der _ (.tm (app (pi (Bx 2) N)
      (pi (hTy m.P (Bx 3) (var 0)) (fam m.P (sup bool Br (var 4) (var 1)))) _ (var 1))
      (pi (hTy m.P (Bx 2) (var 1)) (fam m.P (sup bool Br (var 3) (var 2))))) :=
    castD (by closed) (.app tyF3 tyR4 E f3)
  have tyH3 := hTyG c3 hP m.dP tyB2 f3
  have c6 := c3.cons tyH3
  have tyR3 := famTy c6 hP m.dP (supG c6 (.wk tyH3 x3) (.wk tyH3 f3))
  castC (by closed) (castD (by closed) (.app tyH3 tyR3 a1 h3))

/-- **Induction on ℕ.** `natRec P z S n : P n`. -/
def natInd {n : Raw} (dn : Der Γ (.tm n N)) : Der Γ (.tm (natRec m.P m.z m.S n) (fam m.P n)) :=
  have hP := m.hP
  castD (by closed)
    (.wrec (boolG c) (brTy c) (famTy (c.cons (natG c)) hP m.dP (.var (natG c))) (stepG c m) dn)

/-- `λb:B. natRec (f b) : Π b:B. P (f b)`, the induction hypotheses for `sup x f`. -/
abbrev recsN (P z S B f : Raw) : Raw :=
  lam B (fam P (app B.wk N f.wk (var 0))) (natRec P z S (app B.wk N f.wk (var 0)))

def recsG {B f : Raw} (dB : Der Γ (.ty B)) (df : Der Γ (.tm f (pi B N))) :
    Der Γ (.tm (recsN m.P m.z m.S B f) (hTy m.P B f)) :=
  .lam dB (natInd (c.cons dB) m (appN (c.cons dB) (.wk dB dB) (.wk dB df) (.var dB)))

/-- **Computation at `zero`.** `natRec P z S zero ≡ z`. -/
def natRec_zero : Der Γ (.eqtm (natRec m.P m.z m.S zero) m.z (fam m.P zero)) :=
  have hP := m.hP
  have hz := m.hz
  have hS := m.hS
  have tyB : Der Γ (.ty Brf) := lift rfl brF c
  have dzf : Der Γ (.tm zeroF (pi Brf N)) := lift rfl zero_f c
  have dR := recsG c m tyB dzf
  have tyA : Der Γ (.ty (pi Brf N)) := .pi tyB (natG (c.cons tyB))
  have cA := c.cons tyA
  have tyH := hTyG cA hP m.dP (.wk tyA tyB) (.var tyA)
  have cH := cA.cons tyH
  have tyBB : Der (pi Brf N :: Γ)
      (.ty (pi (hTy m.P Brf (var 0)) (fam m.P (sup bool Br ff (var 1))))) :=
    .pi tyH (famTy cH hP m.dP (supG cH (ffG cH) (.wk tyH (.var tyA))))
  have tyX : Der Γ (.ty (hTy m.P Brf zeroF)) := hTyG c hP m.dP tyB dzf
  have tyY : Der (hTy m.P Brf zeroF :: Γ) (.ty (fam m.P zero)) :=
    famTy (c.cons tyX) hP m.dP (lift rfl dZero (c.cons tyX))
  -- `wrec` at `sup ff zeroF` is the step at `ff`
  have e1 : Der Γ (.eqtm (natRec m.P m.z m.S zero)
      (app (hTy m.P Brf zeroF) (fam m.P zero)
        (app (pi Brf N) (pi (hTy m.P Brf (var 0)) (fam m.P (sup bool Br ff (var 1))))
          (ite (D0 m.P) ff (T0 m.P m.S) (F0 m.P m.z)) zeroF) (recsN m.P m.z m.S Brf zeroF))
      (fam m.P zero)) :=
    castD (by closed) (.wrecB (boolG c) (brTy c) (famTy (c.cons (natG c)) hP m.dP (.var (natG c)))
      (stepG c m) (ffG c) dzf)
  -- `ite ff T0 F0 ≡ F0`
  have e2 : Der Γ (.eqtm
      (app (hTy m.P Brf zeroF) (fam m.P zero)
        (app (pi Brf N) (pi (hTy m.P Brf (var 0)) (fam m.P (sup bool Br ff (var 1))))
          (ite (D0 m.P) ff (T0 m.P m.S) (F0 m.P m.z)) zeroF) (recsN m.P m.z m.S Brf zeroF))
      (app (hTy m.P Brf zeroF) (fam m.P zero)
        (app (pi Brf N) (pi (hTy m.P Brf (var 0)) (fam m.P (sup bool Br ff (var 1))))
          (F0 m.P m.z) zeroF) (recsN m.P m.z m.S Brf zeroF))
      (fam m.P zero)) :=
    castD (by closed) (.appEq (.rflTy tyX) (.rflTy tyY)
      (castD (by closed) (.appEq (.rflTy tyA) (.rflTy tyBB)
        (castD (by closed) (.iteF (D0G c m) (T0G c m) (F0G c m))) (.rfl dzf))) (.rfl dR))
  -- β twice
  have bodyF : Der (pi Brf N :: Γ)
      (.tm (lam (hTy m.P Brf (var 0)) (fam m.P (sup bool Br ff (var 1))) m.z)
      (pi (hTy m.P Brf (var 0)) (fam m.P (sup bool Br ff (var 1))))) :=
    .lam tyH (caseFG cH m (.wk tyH (.var tyA)))
  have e3 : Der Γ (.eqtm
      (app (pi Brf N) (pi (hTy m.P Brf (var 0)) (fam m.P (sup bool Br ff (var 1))))
        (F0 m.P m.z) zeroF)
      (lam (hTy m.P Brf zeroF) (fam m.P zero) m.z)
      (pi (hTy m.P Brf zeroF) (fam m.P zero))) :=
    castD (by closed) (.beta bodyF dzf)
  have e4 : Der Γ (.eqtm
      (app (hTy m.P Brf zeroF) (fam m.P zero)
        (app (pi Brf N) (pi (hTy m.P Brf (var 0)) (fam m.P (sup bool Br ff (var 1))))
          (F0 m.P m.z) zeroF) (recsN m.P m.z m.S Brf zeroF))
      (app (hTy m.P Brf zeroF) (fam m.P zero) (lam (hTy m.P Brf zeroF) (fam m.P zero) m.z)
        (recsN m.P m.z m.S Brf zeroF))
      (fam m.P zero)) :=
    castD (by closed) (.appEq (.rflTy tyX) (.rflTy tyY) e3 (.rfl dR))
  have e5 : Der Γ (.eqtm
      (app (hTy m.P Brf zeroF) (fam m.P zero) (lam (hTy m.P Brf zeroF) (fam m.P zero) m.z)
        (recsN m.P m.z m.S Brf zeroF)) m.z (fam m.P zero)) :=
    castD (by closed) (.beta (lift (by closed) m.dz (c.cons tyX)) dR)
  .tr e1 (.tr e2 (.tr e4 e5))

/-- `λ_:1. n`, the function of `succ n = sup tt (λ_. n)`, at the variable `n`. -/
abbrev fn1 : Raw := lam Brt N (var 1)

/-- **Computation at `succ`**, at a variable: `n : ℕ ⊢ natRec (succ n) ≡ S n (natRec n)`. -/
def natRec_succ0 : Der (N :: Γ) (.eqtm (natRec m.P m.z m.S (succ (var 0)))
    (appS m.P m.S (var 0) (natRec m.P m.z m.S (var 0))) (fam m.P (succ (var 0)))) :=
  have hP := m.hP
  have hz := m.hz
  have hS := m.hS
  have c' := c.cons (natG c)
  have tyB : Der (N :: Γ) (.ty Brt) := lift rfl brT c'
  have dfn : Der (N :: Γ) (.tm fn1 (pi Brt N)) := .lam tyB (.wk tyB (.var (natG c)))
  have dR := recsG c' m tyB dfn
  have tyA : Der (N :: Γ) (.ty (pi Brt N)) := .pi tyB (natG (c'.cons tyB))
  have cA := c'.cons tyA
  have tyH := hTyG cA hP m.dP (.wk tyA tyB) (.var tyA)
  have cH := cA.cons tyH
  have tyBB : Der (pi Brt N :: N :: Γ)
      (.ty (pi (hTy m.P Brt (var 0)) (fam m.P (sup bool Br tt (var 1))))) :=
    .pi tyH (famTy cH hP m.dP (supG cH (ttG cH) (.wk tyH (.var tyA))))
  have tyX : Der (N :: Γ) (.ty (hTy m.P Brt fn1)) := hTyG c' hP m.dP tyB dfn
  have cX := c'.cons tyX
  have tyY : Der (hTy m.P Brt fn1 :: N :: Γ) (.ty (fam m.P (sup bool Br tt fn1.wk))) :=
    famTy cX hP m.dP (supG cX (ttG cX) (.wk tyX dfn))
  -- `wrec` at `sup tt fn1` is the step at `tt`
  have e1 : Der (N :: Γ) (.eqtm (natRec m.P m.z m.S (succ (var 0)))
      (app (hTy m.P Brt fn1) (fam m.P (sup bool Br tt fn1.wk))
        (app (pi Brt N) (pi (hTy m.P Brt (var 0)) (fam m.P (sup bool Br tt (var 1))))
          (ite (D0 m.P) tt (T0 m.P m.S) (F0 m.P m.z)) fn1) (recsN m.P m.z m.S Brt fn1))
      (fam m.P (succ (var 0)))) :=
    castD (by closed) (.wrecB (boolG c') (brTy c') (famTy (c'.cons (natG c')) hP m.dP
      (.var (natG c'))) (stepG c' m) (ttG c') dfn)
  -- `ite tt T0 F0 ≡ T0`
  have e2 : Der (N :: Γ) (.eqtm
      (app (hTy m.P Brt fn1) (fam m.P (sup bool Br tt fn1.wk))
        (app (pi Brt N) (pi (hTy m.P Brt (var 0)) (fam m.P (sup bool Br tt (var 1))))
          (ite (D0 m.P) tt (T0 m.P m.S) (F0 m.P m.z)) fn1) (recsN m.P m.z m.S Brt fn1))
      (app (hTy m.P Brt fn1) (fam m.P (sup bool Br tt fn1.wk))
        (app (pi Brt N) (pi (hTy m.P Brt (var 0)) (fam m.P (sup bool Br tt (var 1))))
          (T0 m.P m.S) fn1) (recsN m.P m.z m.S Brt fn1))
      (fam m.P (succ (var 0)))) :=
    castD (by closed) (.appEq (.rflTy tyX) (.rflTy tyY)
      (castD (by closed) (.appEq (.rflTy tyA) (.rflTy tyBB)
        (castD (by closed) (.iteT (D0G c' m) (T0G c' m) (F0G c' m))) (.rfl dfn))) (.rfl dR))
  -- β twice
  have bodyT : Der (pi Brt N :: N :: Γ) (.tm
      (lam (hTy m.P Brt (var 0)) (fam m.P (sup bool Br tt (var 1))) (caseT m.P m.S (var 1) (var 0)))
      (pi (hTy m.P Brt (var 0)) (fam m.P (sup bool Br tt (var 1))))) :=
    .lam tyH (caseTG cH m (.wk tyH (.var tyA)) (castD (by closed) (.var tyH)))
  have e3 : Der (N :: Γ) (.eqtm
      (app (pi Brt N) (pi (hTy m.P Brt (var 0)) (fam m.P (sup bool Br tt (var 1))))
        (T0 m.P m.S) fn1)
      (lam (hTy m.P Brt fn1) (fam m.P (sup bool Br tt fn1.wk)) (caseT m.P m.S fn1.wk (var 0)))
      (pi (hTy m.P Brt fn1) (fam m.P (sup bool Br tt fn1.wk)))) :=
    castD (by closed) (.beta bodyT dfn)
  have e4 : Der (N :: Γ) (.eqtm
      (app (hTy m.P Brt fn1) (fam m.P (sup bool Br tt fn1.wk))
        (app (pi Brt N) (pi (hTy m.P Brt (var 0)) (fam m.P (sup bool Br tt (var 1))))
          (T0 m.P m.S) fn1) (recsN m.P m.z m.S Brt fn1))
      (app (hTy m.P Brt fn1) (fam m.P (sup bool Br tt fn1.wk))
        (lam (hTy m.P Brt fn1) (fam m.P (sup bool Br tt fn1.wk)) (caseT m.P m.S fn1.wk (var 0)))
        (recsN m.P m.z m.S Brt fn1))
      (fam m.P (succ (var 0)))) :=
    castD (by closed) (.appEq (.rflTy tyX) (.rflTy tyY) e3 (.rfl dR))
  have e5 : Der (N :: Γ) (.eqtm
      (app (hTy m.P Brt fn1) (fam m.P (sup bool Br tt fn1.wk))
        (lam (hTy m.P Brt fn1) (fam m.P (sup bool Br tt fn1.wk)) (caseT m.P m.S fn1.wk (var 0)))
        (recsN m.P m.z m.S Brt fn1))
      (caseT m.P m.S fn1 (recsN m.P m.z m.S Brt fn1)) (fam m.P (succ (var 0)))) :=
    castD (by closed) (.beta (caseTG cX m (.wk tyX dfn) (castD (by closed) (.var tyX))) dR)
  -- `fn1 ⋆ ≡ n` and `recs ⋆ ≡ natRec n`
  have st : Der (N :: Γ) (.tm star Brt) := lift rfl starT c'
  have da : Der (N :: Γ) (.tm (app Brt N fn1 star) N) := appN c' tyB dfn st
  have v0 : Der (N :: Γ) (.tm (var 0) N) := .var (natG c)
  have ea : Der (N :: Γ) (.eqtm (app Brt N fn1 star) (var 0) N) :=
    .beta (.wk tyB (.var (natG c))) st
  have cN := c'.cons (natG c')
  have dRec0 : Der (N :: N :: Γ) (.tm (natRec m.P m.z m.S (var 0)) (fam m.P (var 0))) :=
    natInd cN m (.var (natG c'))
  have eih : Der (N :: Γ) (.eqtm
      (app Brt (fam m.P (app Brt N fn1.wk (var 0))) (recsN m.P m.z m.S Brt fn1) star)
      (natRec m.P m.z m.S (var 0)) (fam m.P (app Brt N fn1 star))) :=
    .tr (castD (by closed) (.beta (natInd (c'.cons tyB) m
        (appN (c'.cons tyB) (.wk tyB tyB) (.wk tyB dfn) (.var tyB))) st))
      (castD (by closed) (.cong dRec0 da v0 ea))
  -- `S (fn1 ⋆) (recs ⋆) ≡ S n (natRec n)`
  have tyP0 := famTy cN hP m.dP (.var (natG c'))
  have eA : Der (N :: Γ) (.eqty (fam m.P (app Brt N fn1 star)) (fam m.P (var 0))) :=
    castD (by closed) (.congTy tyP0 da v0 ea)
  have tyPa := famTy c' hP m.dP da
  have cPa := c'.cons tyPa
  have cPaN := cPa.cons (natG cPa)
  have tyPs : Der (N :: fam m.P (app Brt N fn1 star) :: N :: Γ) (.ty (fam m.P (succ (var 0)))) :=
    famTy cPaN hP m.dP (succG cPaN (.var (natG cPa)))
  have eB : Der (fam m.P (app Brt N fn1 star) :: N :: Γ)
      (.eqty (fam m.P (succ (app Brt N fn1 star).wk)) (fam m.P (succ (var 1)))) :=
    castD (by closed) (.congTy tyPs (.wk tyPa da) (.wk tyPa v0) (.wk tyPa ea))
  have tyP0' := famTy (c'.cons (natG c')) hP m.dP (.var (natG c'))
  have dSty : Der (N :: N :: Γ) (.ty (pi (fam m.P (var 0)) (fam m.P (succ (var 1))))) :=
    .pi tyP0' (famTy (cN.cons tyP0') hP m.dP (succG (cN.cons tyP0') (.wk tyP0' (.var (natG c')))))
  have eF : Der (N :: Γ) (.eqtm
      (app N (pi (fam m.P (var 0)) (fam m.P (succ (var 1)))) m.S (app Brt N fn1 star))
      (app N (pi (fam m.P (var 0)) (fam m.P (succ (var 1)))) m.S (var 0))
      (pi (fam m.P (app Brt N fn1 star)) (fam m.P (succ (app Brt N fn1 star).wk)))) :=
    castD (by closed) (.appEq (.rflTy (natG c')) (.rflTy dSty) (.rfl (lift (by closed) m.dS c')) ea)
  have eSucc : Der (N :: Γ)
      (.eqty (fam m.P (succ (app Brt N fn1 star))) (fam m.P (succ (var 0)))) :=
    castD (by closed) (.congTy (famTy cN hP m.dP (succG cN (.var (natG c')))) da v0 ea)
  have e6 : Der (N :: Γ) (.eqtm (caseT m.P m.S fn1 (recsN m.P m.z m.S Brt fn1))
      (appS m.P m.S (var 0) (natRec m.P m.z m.S (var 0))) (fam m.P (succ (var 0)))) :=
    .convEq (castD (by closed) (.appEq eA eB eF eih)) eSucc
  .tr e1 (.tr e2 (.tr e4 (.tr e5 e6)))

/-- **Computation at `succ`.** `natRec (succ n) ≡ S n (natRec n)`. -/
def natRec_succ {n : Raw} (dn : Der Γ (.tm n N)) : Der Γ (.eqtm (natRec m.P m.z m.S (succ n))
    (appS m.P m.S n (natRec m.P m.z m.S n)) (fam m.P (succ n))) :=
  have hP := m.hP
  have hz := m.hz
  have hS := m.hS
  castD (by closed) (.sub (natRec_succ0 c m) dn)

end

/-! ## Functions `ℕ → ℕ → ℕ` by recursion

`R = λn. natRec Pf z S n`, with values in `ℕ → ℕ`: `R zero = z` and `R (succ n) = λm. g (R n) m`.
The body `g r m` is a Lean function of the raw terms `r` and `m` that commutes with substitution
(`hg`) and has a derivation in every context (`dg`). -/

/-- The family `λ_:ℕ. ℕ → ℕ`. -/
abbrev Pf : Raw := lam N univ (pi N N)
/-- `Π r : Pf n. Pf (succ n)`, over `n : ℕ`. -/
abbrev T1 : Raw := pi (fam Pf (var 0)) (fam Pf (succ (var 1)))

section
variable {Γ : List Raw} (c : Ctx Γ)

/-- `ℕ → ℕ : Type`. -/
def piNU : Der Γ (.tm (pi N N) univ) := .piU (lift rfl dN c) (lift rfl dN (c.cons (natG c)))
def piNTy : Der Γ (.ty (pi N N)) := .el (piNU c)

/-- `Pf t ≡ ℕ → ℕ`. -/
def famPf {t : Raw} (dt : Der Γ (.tm t N)) : Der Γ (.eqty (fam Pf t) (pi N N)) :=
  .elEq (castD (by closed) (.beta (piNU (c.cons (natG c))) dt))

end

/-- The context `n : ℕ`. -/
def c1 : Ctx [N] := .cons .nil N_ty

def dPf : Der [] (.tm Pf (pi N univ)) := .lam N_ty (piNU c1)

theorem Pf_closed : Closed Pf := .of_sub fun _ => rfl

/-- `Pf t : Type`. -/
def tyPf {Γ : List Raw} (c : Ctx Γ) {t : Raw} (dt : Der Γ (.tm t N)) : Der Γ (.ty (fam Pf t)) :=
  famTy c Pf_closed dPf dt

/-- Weakening commutes with substitution under a binder. -/
theorem wk_sub_ups (t : Raw) (s : Nat → Raw) : t.wk.sub (ups s) = (t.sub s).wk := by
  simp only [Raw.wk, sub_ren, ren_sub]; rfl

theorem succ_sub (t : Raw) (s : Nat → Raw) : (succ t).sub s = succ (t.sub s) := by
  simp only [succ, Raw.sub, wk_sub_ups]; rfl

/-- The data of a function `ℕ → ℕ → ℕ` by recursion on its first argument. -/
structure FRec where
  /-- The value at `zero`, a closed term of `ℕ → ℕ`. -/
  z : Raw
  /-- The body of the step, `g r m`, for `r = R n` and the argument `m`. -/
  g : Raw → Raw → Raw
  hz : Closed z
  hg : ∀ s r m, (g r m).sub s = g (r.sub s) (m.sub s)
  dz : Der [] (.tm z (pi N N))
  dg : {Γ : List Raw} → Ctx Γ → {r m : Raw} → Der Γ (.tm r (pi N N)) → Der Γ (.tm m N) →
    Der Γ (.tm (g r m) N)

namespace FRec
variable (F : FRec)

/-- The step `λr. λm. g r m`, over `n : ℕ`. -/
abbrev S1 : Raw := lam (fam Pf (var 0)) (fam Pf (succ (var 1))) (lam N N (F.g (var 1) (var 0)))
/-- The step `λn. λr. λm. g r m`. -/
abbrev S : Raw := lam N T1 F.S1

theorem hgr (r : Nat → Nat) (a m : Raw) : (F.g a m).ren r = F.g (a.ren r) (m.ren r) := by
  simp only [Raw.ren_eq_sub, F.hg]

theorem hS : Closed F.S := .of_sub fun _ => by have hg := F.hg; have hgr := F.hgr; closed

section
variable {Γ : List Raw} (c : Ctx Γ)

def tyPf0 : Der (N :: Γ) (.ty (fam Pf (var 0))) := tyPf (c.cons (natG c)) (.var (natG c))

/-- `n : ℕ, r : Pf n ⊢ λm. g r m : Pf (succ n)`. -/
def S2G : Der (fam Pf (var 0) :: N :: Γ)
    (.tm (lam N N (F.g (var 1) (var 0))) (fam Pf (succ (var 1)))) :=
  have c2 := (c.cons (natG c)).cons (tyPf0 c)
  have n1 : Der (fam Pf (var 0) :: N :: Γ) (.tm (var 1) N) := .wk (tyPf0 c) (.var (natG c))
  have r : Der (fam Pf (var 0) :: N :: Γ) (.tm (var 0) (pi N N)) :=
    .conv (castD (by closed) (.var (tyPf0 c))) (famPf c2 n1)
  have c3 := c2.cons (natG c2)
  .conv (.lam (natG c2) (F.dg c3 (.wk (natG c2) r) (.var (natG c2))))
    (.symTy (famPf c2 (succG c2 n1)))

/-- `n : ℕ ⊢ λr. λm. g r m : Π r : Pf n. Pf (succ n)`. -/
def S1G : Der (N :: Γ) (.tm F.S1 T1) := .lam (tyPf0 c) (F.S2G c)

end

/-- The data of the induction. -/
def ind : Ind where
  P := Pf
  z := F.z
  S := F.S
  hP := Pf_closed
  hz := F.hz
  hS := F.hS
  dP := dPf
  dz := .conv F.dz (.symTy (famPf .nil dZero))
  dS := .lam N_ty (F.S1G .nil)

/-- `R = λn. natRec Pf z S n : ℕ → ℕ → ℕ`. -/
def R : Raw := lam N (pi N N) (natRec Pf F.z F.S (var 0))

theorem hR : Closed F.R := .of_sub fun _ => by
  have hz := F.hz; have hg := F.hg; have hgr := F.hgr; simp only [R]; closed

/-- `R s t`. -/
abbrev ap2 (t s : Raw) : Raw := app N N (app N (pi N N) F.R s) t

section
variable {Γ : List Raw} (c : Ctx Γ)

/-- `n : ℕ ⊢ natRec Pf z S n : ℕ → ℕ`. -/
def bodyG : Der (N :: Γ) (.tm (natRec Pf F.z F.S (var 0)) (pi N N)) :=
  .conv (natInd (c.cons (natG c)) F.ind (.var (natG c))) (famPf (c.cons (natG c)) (.var (natG c)))

end

def dR : Der [] (.tm F.R (pi N (pi N N))) := .lam N_ty (F.bodyG .nil)

section
variable {Γ : List Raw} (c : Ctx Γ)

/-- `R s : ℕ → ℕ`. -/
def apG {s : Raw} (ds : Der Γ (.tm s N)) : Der Γ (.tm (app N (pi N N) F.R s) (pi N N)) :=
  have hR := F.hR
  castD (by closed) (.app (natG c) (piNTy (c.cons (natG c))) (lift (by closed) F.dR c) ds)

/-- `R s t : ℕ`. -/
def ap2G {t s : Raw} (dt : Der Γ (.tm t N)) (ds : Der Γ (.tm s N)) : Der Γ (.tm (F.ap2 t s) N) :=
  appN c (natG c) (F.apG c ds) dt

/-- `R s ≡ natRec Pf z S s`, by β. -/
def recBeta {s : Raw} (ds : Der Γ (.tm s N)) :
    Der Γ (.eqtm (app N (pi N N) F.R s) (natRec Pf F.z F.S s) (pi N N)) :=
  have hz := F.hz
  have hg := F.hg; have hgr := F.hgr
  castD (by closed) (.beta (F.bodyG c) ds)

/-- `R zero t ≡ z t`. -/
def eqZero {t : Raw} (dt : Der Γ (.tm t N)) : Der Γ (.eqtm (F.ap2 t zero) (app N N F.z t) N) :=
  have e : Der Γ (.eqtm (app N (pi N N) F.R zero) F.z (pi N N)) :=
    .tr (F.recBeta c (lift rfl dZero c))
      (.convEq (natRec_zero c F.ind) (famPf c (lift rfl dZero c)))
  .appEq (.rflTy (natG c)) (.rflTy (natG (c.cons (natG c)))) e (.rfl dt)

/-- `n : ℕ ⊢ R (succ n) t ≡ g (R n) t`. -/
def eqSucc0 {t : Raw} (dt : Der Γ (.tm t N)) :
    Der (N :: Γ) (.eqtm (F.ap2 t.wk (succ (var 0))) (F.g (app N (pi N N) F.R (var 0)) t.wk) N) :=
  have hz := F.hz
  have hS := F.hS
  have hR := F.hR
  have hg := F.hg; have hgr := F.hgr
  have c' := c.cons (natG c)
  have n : Der (N :: Γ) (.tm (var 0) N) := .var (natG c)
  have dt' : Der (N :: Γ) (.tm t.wk N) := .wk (natG c) dt
  have dr : Der (N :: Γ) (.tm (natRec Pf F.z F.S (var 0)) (fam Pf (var 0))) := natInd c' F.ind n
  have dr' : Der (N :: Γ) (.tm (natRec Pf F.z F.S (var 0)) (pi N N)) := .conv dr (famPf c' n)
  -- `R (succ n) ≡ natRec (succ n) ≡ S n (natRec n)`
  have e1 := F.recBeta c' (succG c' n)
  have e2 : Der (N :: Γ) (.eqtm (natRec Pf F.z F.S (succ (var 0)))
      (appS Pf F.S (var 0) (natRec Pf F.z F.S (var 0))) (pi N N)) :=
    .convEq (natRec_succ c' F.ind n) (famPf c' (succG c' n))
  -- `S n r ≡ λm. g r m`, by β twice
  have tyP0 := tyPf0 c
  have c2 := c'.cons tyP0
  have e3a : Der (N :: Γ) (.eqtm (app N T1 F.S (var 0)) F.S1 T1) :=
    castD (by closed) (.beta (F.S1G c') n)
  have e3b : Der (N :: Γ) (.eqtm (appS Pf F.S (var 0) (natRec Pf F.z F.S (var 0)))
      (app (fam Pf (var 0)) (fam Pf (succ (var 1))) F.S1 (natRec Pf F.z F.S (var 0)))
      (fam Pf (succ (var 0)))) :=
    castD (by closed)
      (.appEq (.rflTy tyP0) (.rflTy (tyPf c2 (succG c2 (.wk tyP0 n)))) e3a (.rfl dr))
  have e3c : Der (N :: Γ) (.eqtm
      (app (fam Pf (var 0)) (fam Pf (succ (var 1))) F.S1 (natRec Pf F.z F.S (var 0)))
      (lam N N (F.g (natRec Pf F.z F.S (var 1)) (var 0))) (fam Pf (succ (var 0)))) :=
    castD (by closed) (.beta (F.S2G c) dr)
  have e3 := Der.convEq (.tr e3b e3c) (famPf c' (succG c' n))
  -- `R (succ n) t ≡ (λm. g (natRec n) m) t ≡ g (natRec n) t`
  have e4 : Der (N :: Γ) (.eqtm (F.ap2 t.wk (succ (var 0)))
      (app N N (lam N N (F.g (natRec Pf F.z F.S (var 1)) (var 0))) t.wk) N) :=
    .appEq (.rflTy (natG c')) (.rflTy (natG (c'.cons (natG c')))) (.tr e1 (.tr e2 e3)) (.rfl dt')
  have cN := c'.cons (natG c')
  have rw1 : Der (N :: N :: Γ) (.tm (natRec Pf F.z F.S (var 1)) (pi N N)) :=
    castD (by closed) (.wk (natG c') dr')
  have e5 : Der (N :: Γ) (.eqtm (app N N (lam N N (F.g (natRec Pf F.z F.S (var 1)) (var 0))) t.wk)
      (F.g (natRec Pf F.z F.S (var 0)) t.wk) N) :=
    castD (by closed) (.beta (F.dg cN rw1 (.var (natG c'))) dt')
  -- `g (natRec n) t ≡ g (R n) t`
  have cP := c'.cons (piNTy c')
  have e6 : Der (N :: Γ) (.eqtm (F.g (natRec Pf F.z F.S (var 0)) t.wk)
      (F.g (app N (pi N N) F.R (var 0)) t.wk) N) :=
    castD (by closed) (.cong (F.dg cP (.var (piNTy c')) (.wk (piNTy c') dt')) dr' (F.apG c' n)
      (.sym (F.recBeta c' n)))
  .tr e4 (.tr e5 e6)

/-- `R (succ s) t ≡ g (R s) t`. -/
def eqSucc {t s : Raw} (dt : Der Γ (.tm t N)) (ds : Der Γ (.tm s N)) :
    Der Γ (.eqtm (F.ap2 t (succ s)) (F.g (app N (pi N N) F.R s) t) N) :=
  have hR := F.hR
  have hg := F.hg; have hgr := F.hgr
  castD (by closed) (.sub (F.eqSucc0 c dt) ds)

end
end FRec

/-! ## Addition and multiplication -/

/-- Addition, by recursion on the second argument: `R zero = λm. m` and
`R (succ n) = λm. succ (R n m)`. -/
def addF : FRec where
  z := lam N N (var 0)
  g r m := succ (app N N r m)
  hz := .of_sub fun _ => rfl
  hg s r m := by rw [succ_sub]; rfl
  dz := .lam N_ty (.var N_ty)
  dg := fun {_} c {_ _} dr dm => succG c (appN c (natG c) dr dm)

/-- `addR : ℕ → ℕ → ℕ`, with `addR s t = t + s`. -/
def addR : Raw := addF.R
theorem addR_closed : Closed addR := addF.hR
/-- `t + s`. -/
abbrev plus (t s : Raw) : Raw := app N N (app N (pi N N) addR s) t

def plusG {Γ : List Raw} (c : Ctx Γ) {t s : Raw} (dt : Der Γ (.tm t N)) (ds : Der Γ (.tm s N)) :
    Der Γ (.tm (plus t s) N) := addF.ap2G c dt ds

/-- Multiplication, by recursion on the second argument: `R zero = λm. zero`,
`R (succ n) = λm. R n m + m`. -/
def mulF : FRec where
  z := lam N N zero
  g r m := plus (app N N r m) m
  hz := .of_sub fun _ => rfl
  hg s r m := by
    have h := addR_closed
    simp only [plus, Raw.sub, h.1]; rfl
  dz := .lam N_ty (lift rfl dZero c1)
  dg := fun {_} c {_ _} dr dm => plusG c (appN c (natG c) dr dm) dm

/-- `mulR : ℕ → ℕ → ℕ`, with `mulR s t = t × s`. -/
def mulR : Raw := mulF.R
theorem mulR_closed : Closed mulR := mulF.hR
/-- `t × s`. -/
abbrev times (t s : Raw) : Raw := app N N (app N (pi N N) mulR s) t

def timesG {Γ : List Raw} (c : Ctx Γ) {t s : Raw} (dt : Der Γ (.tm t N)) (ds : Der Γ (.tm s N)) :
    Der Γ (.tm (times t s) N) := mulF.ap2G c dt ds

/-! ### The computation rules -/

section
variable {Γ : List Raw} (c : Ctx Γ) {t s : Raw} (dt : Der Γ (.tm t N)) (ds : Der Γ (.tm s N))

/-- `t + zero ≡ t`. -/
def plus_zero : Der Γ (.eqtm (plus t zero) t N) :=
  .tr (addF.eqZero c dt) (castD (by closed) (.beta (.var (natG c)) dt))

/-- `t + succ s ≡ succ (t + s)`. -/
def plus_succ : Der Γ (.eqtm (plus t (succ s)) (succ (plus t s)) N) := addF.eqSucc c dt ds

/-- `t × zero ≡ zero`. -/
def times_zero : Der Γ (.eqtm (times t zero) zero N) :=
  .tr (mulF.eqZero c dt) (castD (by closed) (.beta (lift rfl dZero (c.cons (natG c))) dt))

/-- `t × succ s ≡ t × s + t`. -/
def times_succ : Der Γ (.eqtm (times t (succ s)) (plus (times t s) t) N) := mulF.eqSucc c dt ds

end

end Arithmetic

/-! ## The language of arithmetic -/

/-- The terms of arithmetic with at most `n` free variables: `var i` is the de Bruijn index `i`. -/
inductive ATm : Nat → Type where
  | var {n : Nat} : Fin n → ATm n
  | zero {n : Nat} : ATm n
  | succ {n : Nat} : ATm n → ATm n
  | add {n : Nat} : ATm n → ATm n → ATm n
  | mul {n : Nat} : ATm n → ATm n → ATm n

/-- The formulas of arithmetic with at most `n` free variables. `∀` and `∃` bind the variable
`0`. -/
inductive AFml : Nat → Type where
  | eq {n : Nat} : ATm n → ATm n → AFml n
  | bot {n : Nat} : AFml n
  | and {n : Nat} : AFml n → AFml n → AFml n
  | or {n : Nat} : AFml n → AFml n → AFml n
  | imp {n : Nat} : AFml n → AFml n → AFml n
  | all {n : Nat} : AFml (n + 1) → AFml n
  | ex {n : Nat} : AFml (n + 1) → AFml n

/-- `¬φ = φ → ⊥`. -/
abbrev AFml.neg {n : Nat} (φ : AFml n) : AFml n := .imp φ .bot

open Raw ModelExamples Arithmetic

/-- The term of `ℕ` that reads an arithmetic term. -/
def ATm.tm {n : Nat} : ATm n → Raw
  | .var i => .var i
  | .zero => ModelExamples.zero
  | .succ t => ModelExamples.succ t.tm
  | .add t s => plus t.tm s.tm
  | .mul t s => times t.tm s.tm

/-- The type that reads an arithmetic formula. -/
def AFml.ty {n : Nat} : AFml n → Raw
  | .eq t s => id N t.tm s.tm
  | .bot => empty
  | .and A B => sig A.ty B.ty.wk
  | .or A B => sig bool (ite univ (var 0) A.ty.wk B.ty.wk)
  | .imp A B => pi A.ty B.ty.wk
  | .all A => pi N A.ty
  | .ex A => sig N A.ty

/-- The context `ℕ, …, ℕ` of `n` variables. -/
abbrev ctxN (n : Nat) : List Raw := List.replicate n N

namespace Arithmetic

/-- The context `ℕ, …, ℕ` is well formed. -/
def cN : (n : Nat) → Ctx (ctxN n)
  | 0 => .nil
  | n + 1 => .cons (cN n) (natG (cN n))

/-- The variable `i < n` is a term of `ℕ`. -/
def varN : (n i : Nat) → i < n → Der (ctxN n) (.tm (.var i) N)
  | n + 1, 0, _ => .var (natG (cN n))
  | n + 1, i + 1, h => .wk (natG (cN n)) (varN n i (by omega))

end Arithmetic

/-- `t : ℕ` in the context of its variables. -/
def ATm.der {n : Nat} : (t : ATm n) → Der (ctxN n) (.tm t.tm N)
  | .var i => varN n i.val i.isLt
  | .zero => liftC rfl dZero (cN n)
  | .succ t => succG (cN n) t.der
  | .add t s => plusG (cN n) t.der s.der
  | .mul t s => timesG (cN n) t.der s.der

/-- `φ.ty : Type` in the context of its variables. -/
def AFml.tyU {n : Nat} : (φ : AFml n) → Der (ctxN n) (.tm φ.ty univ)
  | .eq t s => .idU (liftC rfl dN (cN n)) t.der s.der
  | .bot => liftC rfl .empty (cN n)
  | .and A B => .sigU A.tyU (.wk (.el A.tyU) B.tyU)
  | .or A B =>
    have cB := (cN n).cons (boolG (cN n))
    .sigU (liftC rfl .bool (cN n)) (.ite (C := univ) (univG (cB.cons (boolG cB)))
      (.var (boolG (cN n))) (.wk (boolG (cN n)) A.tyU) (.wk (boolG (cN n)) B.tyU))
  | .imp A B => .piU A.tyU (.wk (.el A.tyU) B.tyU)
  | .all A => .piU (liftC rfl dN (cN n)) A.tyU
  | .ex A => .sigU (liftC rfl dN (cN n)) A.tyU

/-- `φ.ty` is a type in the context of its variables. -/
def AFml.tyD {n : Nat} (φ : AFml n) : Der (ctxN n) (.ty φ.ty) := .el φ.tyU

end TTinZFC
