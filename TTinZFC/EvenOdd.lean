import TTinZFC.ModelExamples
/-! # Even and odd numbers

The natural numbers `ℕ = W b:2. ite b 1 0` of `ModelExamples.lean`, a function `double`, the types
`Even n` and `Odd n`, and a derivation of `⊢ evenOdd : Π n:ℕ. Σ b:2. ite b (Even n) (Odd n)`.

The derivation is built from derived rules: induction on `ℕ` with the cases `zero` and `succ`
(`natInd`), and its two computation rules (`natRec_zero`, `natRec_succ`). The derived rules are Lean
functions that build derivations. They hold in every well-formed context `Γ`, and they take the
motive as a closed family `P : ℕ → Type`, that is, a raw term without free variables. -/

namespace TTinZFC.EvenOdd
open Raw ModelExamples

/-! ## Tools -/

/-- A raw term without free variables: substitution and renaming leave it unchanged. -/
abbrev Closed (t : Raw) : Prop := (∀ s, t.sub s = t) ∧ ∀ r, t.ren r = t

theorem Closed.of_sub {t : Raw} (h : ∀ s, t.sub s = t) : Closed t :=
  ⟨h, fun r => by rw [Raw.ren_eq_sub]; exact h _⟩

theorem ups_upR (s : Nat → Raw) (r : Nat → Nat) :
    (fun i => ups s (upR r i)) = ups (fun i => s (r i)) := by
  funext i; cases i <;> rfl

theorem sub_ren (t : Raw) : ∀ (r : Nat → Nat) (s : Nat → Raw),
    (t.ren r).sub s = t.sub (fun i => s (r i)) := by
  induction t <;> intro r s <;> simp only [Raw.ren, Raw.sub, ups_upR, *]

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
  have dSa : Der Γ (.tm (app N (pi (fam m.P (var 0)) (fam m.P (succ (var 1)))) m.S (app Brt N f star))
      (pi (fam m.P (app Brt N f star)) (fam m.P (succ (app Brt N f star).wk)))) :=
    castD (by closed) (.app (natG c) dSty (lift (by closed) m.dS c) da)
  have tyPa := famTy c hP m.dP da
  have res : Der Γ (.tm (caseT m.P m.S f h) (fam m.P (succ (app Brt N f star)))) :=
    castD (by closed) (.app tyPa (famTy (c.cons tyPa) hP m.dP (succG (c.cons tyPa) (.wk tyPa da))) dSa dih)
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
  have tyBB : Der (pi Brf N :: Γ) (.ty (pi (hTy m.P Brf (var 0)) (fam m.P (sup bool Br ff (var 1))))) :=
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
  have bodyF : Der (pi Brf N :: Γ) (.tm (lam (hTy m.P Brf (var 0)) (fam m.P (sup bool Br ff (var 1))) m.z)
      (pi (hTy m.P Brf (var 0)) (fam m.P (sup bool Br ff (var 1))))) :=
    .lam tyH (caseFG cH m (.wk tyH (.var tyA)))
  have e3 : Der Γ (.eqtm
      (app (pi Brf N) (pi (hTy m.P Brf (var 0)) (fam m.P (sup bool Br ff (var 1)))) (F0 m.P m.z) zeroF)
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
      (app (pi Brt N) (pi (hTy m.P Brt (var 0)) (fam m.P (sup bool Br tt (var 1)))) (T0 m.P m.S) fn1)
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
  have eSucc : Der (N :: Γ) (.eqty (fam m.P (succ (app Brt N fn1 star))) (fam m.P (succ (var 0)))) :=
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

/-! ## double -/

/-- The family `λ_:ℕ. ℕ`. -/
abbrev Pd : Raw := lam N univ N
/-- The case `succ` of `double`: `λn:ℕ. λr:ℕ. succ (succ r)`. -/
abbrev Sd : Raw := lam N (pi (fam Pd (var 0)) (fam Pd (succ (var 1))))
  (lam (fam Pd (var 0)) (fam Pd (succ (var 1))) (succ (succ (var 0))))
/-- `double = λn:ℕ. natRec Pd zero Sd n`. It is a definition and not an abbreviation, so that
`simp` rewrites its substitutions by `double_closed` instead of computing them. -/
def double : Raw := lam N N (natRec Pd zero Sd (var 0))
/-- `double t`. -/
abbrev dbl (t : Raw) : Raw := app N N double t

def dPd : Der [] (.tm Pd (pi N univ)) := .lam N_ty (.wk N_ty dN)

/-- `Pd t ≡ ℕ`. -/
def famPd {Γ : List Raw} (c : Ctx Γ) {t : Raw} (dt : Der Γ (.tm t N)) : Der Γ (.eqty (fam Pd t) N) :=
  .elEq (.beta (lift rfl dN (c.cons (natG c))) dt)

def c1 : Ctx [N] := .cons .nil N_ty

section
variable {Γ : List Raw} (c : Ctx Γ)

/-- `Pd n : Type`, over `n : ℕ`. -/
def tyPd0 : Der (N :: Γ) (.ty (fam Pd (var 0))) :=
  famTy (c.cons (natG c)) (.of_sub fun _ => rfl) dPd (.var (natG c))
def cPd : Ctx (fam Pd (var 0) :: N :: Γ) := .cons (c.cons (natG c)) (tyPd0 c)

/-- `n : ℕ, r : Pd n ⊢ succ (succ r) : Pd (succ n)`. -/
def SdBody : Der (fam Pd (var 0) :: N :: Γ) (.tm (succ (succ (var 0))) (fam Pd (succ (var 1)))) :=
  have r : Der (fam Pd (var 0) :: N :: Γ) (.tm (var 0) N) :=
    .conv (.var (tyPd0 c)) (famPd (cPd c) (.wk (tyPd0 c) (.var (natG c))))
  .conv (succG (cPd c) (succG (cPd c) r))
    (.symTy (famPd (cPd c) (succG (cPd c) (.wk (tyPd0 c) (.var (natG c))))))

/-- `λr. succ (succ r)`, over `n : ℕ`. -/
def SdLam : Der (N :: Γ) (.tm (lam (fam Pd (var 0)) (fam Pd (succ (var 1))) (succ (succ (var 0))))
    (pi (fam Pd (var 0)) (fam Pd (succ (var 1))))) :=
  .lam (tyPd0 c) (SdBody c)

end

/-- The data of the recursion `double`. -/
def indD : Ind where
  P := Pd
  z := zero
  S := Sd
  hP := .of_sub fun _ => rfl
  hz := .of_sub fun _ => rfl
  hS := .of_sub fun _ => rfl
  dP := dPd
  dz := .conv dZero (.symTy (famPd .nil dZero))
  dS := .lam N_ty (SdLam .nil)

/-- `n : ℕ ⊢ natRec Pd zero Sd n : ℕ`, in any context. -/
def doubleBody {Γ : List Raw} (c : Ctx Γ) : Der (N :: Γ) (.tm (natRec Pd zero Sd (var 0)) N) :=
  .conv (natInd (c.cons (natG c)) indD (.var (natG c))) (famPd (c.cons (natG c)) (.var (natG c)))

theorem double_closed : Closed double := .of_sub fun _ => rfl

/-- `⊢ double : ℕ → ℕ`. -/
def dDouble : Der [] (.tm double (pi N N)) := .lam N_ty (doubleBody .nil)

/-- `double t : ℕ`. -/
def dblG {Γ : List Raw} (c : Ctx Γ) {t : Raw} (dt : Der Γ (.tm t N)) : Der Γ (.tm (dbl t) N) :=
  appN c (natG c) (lift rfl dDouble c) dt

/-- `double t ≡ natRec Pd zero Sd t`, by β. -/
def dbl_beta {Γ : List Raw} (c : Ctx Γ) {t : Raw} (dt : Der Γ (.tm t N)) :
    Der Γ (.eqtm (dbl t) (natRec Pd zero Sd t) N) :=
  castD (by closed) (.beta (doubleBody c) dt)

/-- `⊢ double zero ≡ zero : ℕ`. -/
def dDouble0 : Der [] (.eqtm (dbl zero) zero N) :=
  .tr (dbl_beta .nil dZero) (.convEq (natRec_zero .nil indD) (famPd .nil dZero))

/-- `n : ℕ ⊢ double (succ n) ≡ succ (succ (double n)) : ℕ`, in any context. -/
def dDoubleSG {Γ : List Raw} (c : Ctx Γ) :
    Der (N :: Γ) (.eqtm (dbl (succ (var 0))) (succ (succ (dbl (var 0)))) N) :=
  have c' := c.cons (natG c)
  have n : Der (N :: Γ) (.tm (var 0) N) := .var (natG c)
  have r : Der (N :: Γ) (.tm (natRec Pd zero Sd (var 0)) N) := doubleBody c
  have r' : Der (N :: Γ) (.tm (natRec Pd zero Sd (var 0)) (fam Pd (var 0))) :=
    .conv r (.symTy (famPd c' n))
  -- `double (succ n) ≡ natRec (succ n) ≡ Sd n (natRec n)`
  have e1 := dbl_beta c' (succG c' n)
  have e2 : Der (N :: Γ) (.eqtm (natRec Pd zero Sd (succ (var 0)))
      (appS Pd Sd (var 0) (natRec Pd zero Sd (var 0))) N) :=
    .convEq (natRec_succ c' indD n) (famPd c' (succG c' n))
  -- `Sd n r ≡ succ (succ r)`, by β twice
  have e3 : Der (N :: Γ) (.eqtm (app N (pi (fam Pd (var 0)) (fam Pd (succ (var 1)))) Sd (var 0))
      (lam (fam Pd (var 0)) (fam Pd (succ (var 1))) (succ (succ (var 0))))
      (pi (fam Pd (var 0)) (fam Pd (succ (var 1))))) :=
    .beta (SdLam c') n
  have e4 := Der.convEq (.tr (.appEq (.rflTy (tyPd0 c)) (.rflTy (famTy (cPd c) indD.hP dPd
      (succG (cPd c) (.wk (tyPd0 c) n)))) e3 (.rfl r')) (.beta (SdBody c) r'))
    (famPd c' (succG c' n))
  -- `succ (succ (natRec n)) ≡ succ (succ (double n))`
  have ss : Der (N :: N :: Γ) (.tm (succ (succ (var 0))) N) :=
    succG (c'.cons (natG c')) (succG (c'.cons (natG c')) (.var (natG c')))
  have e5 := Der.cong ss r (dblG c' n) (.sym (dbl_beta c' n))
  have hD := double_closed
  castD (by closed) (.tr e1 (.tr e2 (.tr e4 e5)))

/-- `n : ℕ ⊢ double (succ n) ≡ succ (succ (double n)) : ℕ`. -/
def dDoubleS : Der [N] (.eqtm (dbl (succ (var 0))) (succ (succ (dbl (var 0)))) N) := dDoubleSG .nil

/-! ## Even and odd -/

/-- `Even n = Σ k:ℕ. Id ℕ n (double k)`. -/
abbrev Even (n : Raw) : Raw := sig N (id N n.wk (dbl (var 0)))
/-- `Odd n = Σ k:ℕ. Id ℕ n (succ (double k))`. -/
abbrev Odd (n : Raw) : Raw := sig N (id N n.wk (succ (dbl (var 0))))
/-- `EO n = Σ b:2. ite b (Even n) (Odd n)`. -/
abbrev EO (n : Raw) : Raw := sig bool (ite univ (var 0) (Even n.wk) (Odd n.wk))
/-- The family `λn:ℕ. EO n`. -/
abbrev Peo : Raw := lam N univ (EO (var 0))

section
variable {Γ : List Raw} (c : Ctx Γ)

def evenU {n : Raw} (dn : Der Γ (.tm n N)) : Der Γ (.tm (Even n) univ) :=
  have cN := c.cons (natG c)
  .sigU (lift rfl dN c) (.idU (lift rfl dN cN) (.wk (natG c) dn) (dblG cN (.var (natG c))))

def oddU {n : Raw} (dn : Der Γ (.tm n N)) : Der Γ (.tm (Odd n) univ) :=
  have cN := c.cons (natG c)
  .sigU (lift rfl dN c) (.idU (lift rfl dN cN) (.wk (natG c) dn) (succG cN (dblG cN (.var (natG c)))))

/-- `ite b (Even n) (Odd n) : Type`, over `b : 2`. -/
def iteEOU {n : Raw} (dn : Der Γ (.tm n N)) :
    Der (bool :: Γ) (.tm (ite univ (var 0) (Even n.wk) (Odd n.wk)) univ) :=
  have cB := c.cons (boolG c)
  .ite (C := univ) (univG (cB.cons (boolG cB))) (.var (boolG c)) (evenU cB (.wk (boolG c) dn))
    (oddU cB (.wk (boolG c) dn))

def EOU {n : Raw} (dn : Der Γ (.tm n N)) : Der Γ (.tm (EO n) univ) :=
  .sigU (lift rfl .bool c) (iteEOU c dn)

/-- `Peo t ≡ EO t`. -/
def famPeo {t : Raw} (dt : Der Γ (.tm t N)) : Der Γ (.eqty (fam Peo t) (EO t)) :=
  have hD := double_closed
  castD (by closed) (.elEq (.beta (EOU (c.cons (natG c)) (.var (natG c))) dt))

end

def dPeo : Der [] (.tm Peo (pi N univ)) := .lam N_ty (EOU c1 (.var N_ty))

/-- The case `zero`: `⟨tt, ⟨zero, refl⟩⟩ : EO zero`, since `double zero ≡ zero`. -/
abbrev zeo : Raw := pair bool (ite univ (var 0) (Even zero) (Odd zero)) tt
  (pair N (id N zero (dbl (var 0))) zero (refl N zero))

def dzeo : Der [] (.tm zeo (fam Peo zero)) :=
  have hD := double_closed
  have cB : Ctx [bool] := .cons .nil bool_ty
  have dB : Der [N] (.ty (id N zero (dbl (var 0)))) :=
    .id (natG c1) (lift rfl dZero c1) (dblG c1 (.var N_ty))
  have b : Der [] (.tm (refl N zero) (id N zero (dbl zero))) :=
    .conv (.refl dZero) (.idEq (.rflTy N_ty) (.rfl dZero) (.sym dDouble0))
  have ev : Der [] (.tm (pair N (id N zero (dbl (var 0))) zero (refl N zero)) (Even zero)) :=
    .pair dB dZero (castD (by closed) b)
  have e : Der [] (.eqty (Even zero) (ite univ tt (Even zero) (Odd zero))) :=
    .symTy (.elEq (.iteT (C := univ) (.wk bool_ty .univ) (evenU .nil dZero) (oddU .nil dZero)))
  .conv (.pair (.el (iteEOU .nil dZero)) .tt (castD (by closed) (.conv ev e)))
    (.symTy (famPeo .nil dZero))

/-! ### The case `succ`

In the context `[ih : Peo n, n : ℕ]`: by cases on `fst ih`, with the motive
`M b = ite b (Even n) (Odd n) → EO (succ n)`, applied to `snd ih`. -/

/-- The context `n : ℕ, ih : Peo n`. -/
abbrev ΔS : List Raw := [fam Peo (var 0), N]
def tyPeo0 : Der [N] (.ty (fam Peo (var 0))) :=
  famTy c1 (.of_sub fun _ => have hD := double_closed; by closed) dPeo (.var N_ty)
def cS : Ctx ΔS := .cons c1 tyPeo0

/-- The motive `M b = ite b (Even n) (Odd n) → EO (succ n)`, over `b : 2`. -/
abbrev Mb : Raw := pi (ite univ (var 0) (Even (var 2)) (Odd (var 2))) (EO (succ (var 3)))

/-- The case `b = tt`: from `p : Even n`, `⟨ff, ⟨fst p, refl⟩⟩ : EO (succ n)`. -/
abbrev caseE : Raw := lam (ite univ tt (Even (var 1)) (Odd (var 1))) (EO (succ (var 2)))
  (pair bool (ite univ (var 0) (Even (succ (var 3))) (Odd (succ (var 3)))) ff
    (pair N (id N (succ (var 3)) (succ (dbl (var 0))))
      (fst N (id N (var 3) (dbl (var 0))) (var 0)) (refl N (succ (var 2)))))

/-- The case `b = ff`: from `p : Odd n`, `⟨tt, ⟨succ (fst p), refl⟩⟩ : EO (succ n)`. -/
abbrev caseO : Raw := lam (ite univ ff (Even (var 1)) (Odd (var 1))) (EO (succ (var 2)))
  (pair bool (ite univ (var 0) (Even (succ (var 3))) (Odd (succ (var 3)))) tt
    (pair N (id N (succ (var 3)) (dbl (var 0)))
      (succ (fst N (id N (var 3) (succ (dbl (var 0)))) (var 0))) (refl N (succ (var 2)))))

/-- `fst ih`, `snd ih` and the body of the case `succ`. -/
abbrev Bih : Raw := ite univ (var 0) (Even (var 2)) (Odd (var 2))
abbrev bodyS : Raw :=
  app (ite univ (fst bool Bih (var 0)) (Even (var 1)) (Odd (var 1))) (EO (succ (var 2)))
    (ite Mb (fst bool Bih (var 0)) caseE caseO) (snd bool Bih (var 0))
abbrev Seo : Raw := lam N (pi (fam Peo (var 0)) (fam Peo (succ (var 1))))
  (lam (fam Peo (var 0)) (fam Peo (succ (var 1))) bodyS)

def nS : Der ΔS (.tm (var 1) N) := .wk tyPeo0 (.var N_ty)

/-- `M b` is a type over `b : 2`. -/
def tyBih : Der (bool :: ΔS) (.ty Bih) := .el (iteEOU cS nS)

/-- The type `ite b (Even n) (Odd n)` at `b = tt` or `ff`, and its context. -/
def tyPb {b : Raw} (db : Der ΔS (.tm b bool)) :
    Der ΔS (.ty (ite univ b (Even (var 1)) (Odd (var 1)))) :=
  have hD := double_closed
  .el (castD (by closed) (.sub (iteEOU cS nS) db))

section
variable {b : Raw} (db : Der ΔS (.tm b bool))

def cPb : Ctx (ite univ b (Even (var 1)) (Odd (var 1)) :: ΔS) := .cons cS (tyPb db)
def n2 : Der (ite univ b (Even (var 1)) (Odd (var 1)) :: ΔS) (.tm (var 2) N) := .wk (tyPb db) nS

end

/-- The case `b = tt` of the case distinction. -/
def dCaseE : Der ΔS (.tm caseE (Mb.inst tt)) :=
  have hD := double_closed
  have tyP := tyPb (ttG cS)
  have c := cPb (ttG cS)
  have n := n2 (ttG cS)
  have cN := c.cons (natG c)
  have pE : Der _ (.tm (var 0) (Even (var 2))) := .conv (castD (by closed) (.var tyP))
    (.elEq (.iteT (C := univ) (univG (c.cons (boolG c))) (evenU c n) (oddU c n)))
  have tyI : Der (N :: _) (.ty (id N (var 3) (dbl (var 0)))) :=
    .id (natG cN) (.wk (natG c) n) (dblG cN (.var (natG c)))
  have k := Der.fst (natG c) tyI pE
  have e : Der _ (.tm (snd N (id N (var 3) (dbl (var 0))) (var 0))
      (id N (var 2) (dbl (fst N (id N (var 3) (dbl (var 0))) (var 0))))) :=
    castD (by closed) (.snd (natG c) tyI pE)
  have eS : Der _ (.eqtm (succ (var 2)) (succ (dbl (fst N (id N (var 3) (dbl (var 0))) (var 0)))) N) :=
    castD (by closed) (.cong (succG cN (.var (natG c))) n (dblG c k) (.reflect e n (dblG c k)))
  have tyO : Der (N :: _) (.ty (id N (succ (var 3)) (succ (dbl (var 0))))) :=
    .id (natG cN) (succG cN (.wk (natG c) n)) (succG cN (dblG cN (.var (natG c))))
  have inner := Der.pair tyO k (castD (by closed)
    (.conv (.refl (succG c n)) (.idEq (.rflTy (natG c)) (.rfl (succG c n)) eS)))
  have eOdd : Der _ (.eqty (Odd (succ (var 2)))
      (ite univ ff (Even (succ (var 2))) (Odd (succ (var 2))))) :=
    .symTy (.elEq (.iteF (C := univ) (univG (c.cons (boolG c))) (evenU c (succG c n))
      (oddU c (succG c n))))
  castD (by closed) (.lam tyP (.pair (.el (iteEOU c (succG c n))) (ffG c)
    (castD (by closed) (.conv inner eOdd))))

/-- The case `b = ff` of the case distinction. -/
def dCaseO : Der ΔS (.tm caseO (Mb.inst ff)) :=
  have hD := double_closed
  have tyP := tyPb (ffG cS)
  have c := cPb (ffG cS)
  have n := n2 (ffG cS)
  have cN := c.cons (natG c)
  have pO : Der _ (.tm (var 0) (Odd (var 2))) := .conv (castD (by closed) (.var tyP))
    (.elEq (.iteF (C := univ) (univG (c.cons (boolG c))) (evenU c n) (oddU c n)))
  have tyI : Der (N :: _) (.ty (id N (var 3) (succ (dbl (var 0))))) :=
    .id (natG cN) (.wk (natG c) n) (succG cN (dblG cN (.var (natG c))))
  have k := Der.fst (natG c) tyI pO
  have e : Der _ (.tm (snd N (id N (var 3) (succ (dbl (var 0)))) (var 0))
      (id N (var 2) (succ (dbl (fst N (id N (var 3) (succ (dbl (var 0)))) (var 0)))))) :=
    castD (by closed) (.snd (natG c) tyI pO)
  have eS1 : Der _ (.eqtm (succ (var 2))
      (succ (succ (dbl (fst N (id N (var 3) (succ (dbl (var 0)))) (var 0))))) N) :=
    castD (by closed) (.cong (succG cN (.var (natG c))) n (succG c (dblG c k))
      (.reflect e n (succG c (dblG c k))))
  have eS2 : Der _ (.eqtm (dbl (succ (fst N (id N (var 3) (succ (dbl (var 0)))) (var 0))))
      (succ (succ (dbl (fst N (id N (var 3) (succ (dbl (var 0)))) (var 0))))) N) :=
    castD (by closed) (.sub (dDoubleSG c) k)
  have tyE : Der (N :: _) (.ty (id N (succ (var 3)) (dbl (var 0)))) :=
    .id (natG cN) (succG cN (.wk (natG c) n)) (dblG cN (.var (natG c)))
  have inner := Der.pair tyE (succG c k) (castD (by closed)
    (.conv (.refl (succG c n)) (.idEq (.rflTy (natG c)) (.rfl (succG c n)) (.tr eS1 (.sym eS2)))))
  have eEven : Der _ (.eqty (Even (succ (var 2)))
      (ite univ tt (Even (succ (var 2))) (Odd (succ (var 2))))) :=
    .symTy (.elEq (.iteT (C := univ) (univG (c.cons (boolG c))) (evenU c (succG c n))
      (oddU c (succG c n))))
  castD (by closed) (.lam tyP (.pair (.el (iteEOU c (succG c n))) (ttG c)
    (castD (by closed) (.conv inner eEven))))

/-- `n : ℕ, ih : Peo n ⊢ (ite (fst ih) caseE caseO) (snd ih) : Peo (succ n)`. -/
def dBodyS : Der ΔS (.tm bodyS (fam Peo (succ (var 1)))) :=
  have hD := double_closed
  have ihE : Der ΔS (.tm (var 0) (EO (var 1))) := .conv (castD (by closed) (.var tyPeo0)) (famPeo cS nS)
  have dfst := Der.fst (boolG cS) tyBih ihE
  have cB := (cS.cons (boolG cS)).cons tyBih
  have tyM : Der (bool :: ΔS) (.ty Mb) :=
    .pi tyBih (.el (EOU cB (succG cB (.wk tyBih (.wk (boolG cS) nS)))))
  have dIte : Der ΔS (.tm (ite Mb (fst bool Bih (var 0)) caseE caseO)
      (pi (ite univ (fst bool Bih (var 0)) (Even (var 1)) (Odd (var 1))) (EO (succ (var 2))))) :=
    castD (by closed) (.ite tyM dfst dCaseE dCaseO)
  have dSnd : Der ΔS (.tm (snd bool Bih (var 0))
      (ite univ (fst bool Bih (var 0)) (Even (var 1)) (Odd (var 1)))) :=
    castD (by closed) (.snd (boolG cS) tyBih ihE)
  have tyD := tyPb dfst
  have cD := cS.cons tyD
  have dApp : Der ΔS (.tm bodyS (EO (succ (var 1)))) :=
    castD (by closed) (.app tyD (.el (EOU cD (succG cD (.wk tyD nS)))) dIte dSnd)
  .conv dApp (.symTy (famPeo cS (succG cS nS)))

/-- The data of the induction `evenOdd`. -/
def indEO : Ind where
  P := Peo
  z := zeo
  S := Seo
  hP := .of_sub fun _ => have hD := double_closed; by closed
  hz := .of_sub fun _ => have hD := double_closed; by closed
  hS := .of_sub fun _ => have hD := double_closed; by closed
  dP := dPeo
  dz := dzeo
  dS := .lam N_ty (.lam tyPeo0 dBodyS)

/-! ## The theorem -/

/-- `evenOdd = λn:ℕ. natRec Peo zeo Seo n`. -/
abbrev evenOdd : Raw := lam N (EO (var 0)) (natRec Peo zeo Seo (var 0))

/-- `⊢ evenOdd : Π n:ℕ. Σ b:2. ite b (Even n) (Odd n)`. -/
def dEvenOdd : Der [] (.tm evenOdd (pi N (EO (var 0)))) :=
  .lam N_ty (.conv (natInd c1 indEO (.var N_ty)) (famPeo c1 (.var N_ty)))

/-- **Every natural number is even or odd, in ZFC.** The translation of `dEvenOdd`. The proof
term is not computed here. -/
theorem evenOdd_zfc : Prf ZFC [] (judg [] (.tm evenOdd (pi N (EO (var 0))))) :=
  interpretation dEvenOdd

end TTinZFC.EvenOdd
