import TTinZFC.Tactic
/-!
# A small library of ZFC theorems

Defined formulas, as formulas with parameters (`F n`), each with an equation that unfolds it
(`zunfold`), and named lemmas about them. A lemma is a `Thm` in any context; its proof is a lemma
step (`Thm.lem`), so it is checked once however often it is used.

* the empty set `Emp⟨e⟩` and `One⟨o⟩ = {∅}`;
* the unordered pair `Up⟨p, a, b⟩ = {a, b}` and the ordered pair `Pair⟨p, a, b⟩ = ⟨a, b⟩`
  (Kuratowski), with existence, uniqueness and injectivity, and the projections `Fst`, `Snd`;
* `Sub⟨a, b⟩ : a ⊆ b`, the union `Un2⟨c, a, b⟩` and the power set `Pow⟨q, a⟩`;
* a bound for `A × B`, and the product `Prod⟨c, a, b⟩`;
* `GUf⟨u⟩`: `u` is a Grothendieck universe; it contains `∅`, `{∅}`, `{∅, {∅}}` and `ω`, and it is
  closed under subsets of its elements, pairs, unions of families, power sets, products and sets
  of functions (`guSub`, `guPair`, `guUnion`, `guPow`, `guProd`, `guFun`, `guOmega`);
* for any formula `φ`: a set is determined by its elements (`setUniq`), and, by Replacement, the
  image and the graph of a function defined by `φ` (`image`, `graph`).

A schema lemma takes the formula `φ` as an argument; its variables `0, 1` are the arguments, its
other variables are names of the caller.
-/

namespace TTinZFC
open Fml

/-- `GU(u)`, as a formula with a parameter. -/
def GUf : F 1 := ⟨fGU, by
  simp [fGU, fUp, fEmp, fSuc, fPair, bd, Fml.and, Fml.ex, Fml.iff, Fml.or, Fml.ren, pl, up, cons]⟩

@[zsimp] theorem fGU_at (i k : Nat) : fGU.ren (pl [i] k) = GUf.ap [i] := by
  unfold F.ap; apply ren_congr; intro n h
  have : n = 0 := by have := GUf.bd; simp only [GUf] at this; omega
  subst this; rfl

namespace Lib
open Tac

variable {Γ : List Fml}

/-! ### Definitions -/

theorem bd_ap_le {n : Nat} (X : F n) (l : List Nat) (m : Nat) (hl : n ≤ l.length)
    (h : ∀ a ∈ l, a < m) : (X.ap l).bd ≤ m := F.bd_ap X l m hl h

/-- Proves the bound of a defined formula. -/
macro "fbd" : tactic => `(tactic| simp [Fml.bd, Fml.and, Fml.or, Fml.iff, Fml.ex, Fml.neg,
  Nat.sub_le_iff_le_add, Nat.max_le, bd_ap_le])

/-- `e = ∅`. -/
def Emp : F 1 := ⟨fml%[e] ∀ z, z ∉ e, by fbd⟩
/-- `p = {a, b}`. -/
def Up : F 3 := ⟨fml%[p, a, b] ∀ z, z ∈ p ↔ z = a ∨ z = b, by fbd⟩
/-- `p = ⟨a, b⟩ = {{a}, {a, b}}`. -/
def Pair : F 3 := ⟨fml%[p, a, b] ∀ z, z ∈ p ↔ Up⟨z, a, a⟩ ∨ Up⟨z, a, b⟩, by fbd⟩
/-- `o = {∅}`. -/
def One : F 1 := ⟨fml%[o] ∀ z, z ∈ o ↔ Emp⟨z⟩, by fbd⟩
/-- `t = {∅, {∅}}`. -/
def Two : F 1 := ⟨fml%[t] ∀ z, z ∈ t ↔ Emp⟨z⟩ ∨ One⟨z⟩, by fbd⟩
/-- `a ⊆ b`. -/
def Sub : F 2 := ⟨fml%[a, b] ∀ z, z ∈ a → z ∈ b, by fbd⟩
/-- `c = a ∪ b`. -/
def Un2 : F 3 := ⟨fml%[c, a, b] ∀ z, z ∈ c ↔ z ∈ a ∨ z ∈ b, by fbd⟩
/-- `q = 𝒫 a`. -/
def Pow : F 2 := ⟨fml%[q, a] ∀ z, z ∈ q ↔ Sub⟨z, a⟩, by fbd⟩
/-- `c = a × b`. -/
def Prod : F 3 := ⟨fml%[c, a, b] ∀ p, p ∈ c ↔ ∃ x ∈ a, ∃ y ∈ b, Pair⟨p, x, y⟩, by fbd⟩
/-- `x` is the first component of `p`. -/
def Fst : F 2 := ⟨fml%[p, x] ∃ y, Pair⟨p, x, y⟩, by fbd⟩
/-- `y` is the second component of `p`. -/
def Snd : F 2 := ⟨fml%[p, y] ∃ x, Pair⟨p, x, y⟩, by fbd⟩
/-- `⟨x, y⟩ ∈ f`. -/
def Ap : F 3 := ⟨fml%[f, x, y] ∃ p, p ∈ f ∧ Pair⟨p, x, y⟩, by fbd⟩
/-- `f` is a function on `a`: a set of pairs `⟨x, y⟩` with `x ∈ a`, one for each `x ∈ a`. -/
def Suc : F 2 := ⟨fml%[y, x] ∀ z, z ∈ y ↔ z ∈ x ∨ z = x, by fbd⟩

def Ind : F 1 := ⟨fml%[w] (∃ e ∈ w, Emp⟨e⟩) ∧ ∀ x ∈ w, ∃ y ∈ w, Suc⟨y, x⟩, by fbd⟩

def Omega : F 1 := ⟨fml%[o] ∀ z, z ∈ o ↔ ∀ w, Ind⟨w⟩ → z ∈ w, by fbd⟩

def Fn : F 2 := ⟨fml%[f, a] (∀ p, p ∈ f → ∃ x ∈ a, ∃ y, Pair⟨p, x, y⟩) ∧
  ∀ x ∈ a, ∃ y, Ap⟨f, x, y⟩ ∧ ∀ y', Ap⟨f, x, y'⟩ → y' = y, by fbd⟩

theorem Emp_def (e : Nat) : Emp.ap [e] = fml% ∀ z, z ∉ e := by
  rw [F.ap_def _ _ (by simp)]; simp only [Emp, zsimp]
theorem Up_def (p a b : Nat) : Up.ap [p, a, b] = fml% ∀ z, z ∈ p ↔ z = a ∨ z = b := by
  rw [F.ap_def _ _ (by simp)]; simp only [Up, zsimp]
theorem Pair_def (p a b : Nat) :
    Pair.ap [p, a, b] = fml% ∀ z, z ∈ p ↔ Up⟨z, a, a⟩ ∨ Up⟨z, a, b⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Pair, zsimp]
theorem One_def (o : Nat) : One.ap [o] = fml% ∀ z, z ∈ o ↔ Emp⟨z⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [One, zsimp]
theorem Two_def (t : Nat) : Two.ap [t] = fml% ∀ z, z ∈ t ↔ Emp⟨z⟩ ∨ One⟨z⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Two, zsimp]
theorem Sub_def (a b : Nat) : Sub.ap [a, b] = fml% ∀ z, z ∈ a → z ∈ b := by
  rw [F.ap_def _ _ (by simp)]; simp only [Sub, zsimp]
theorem Un2_def (c a b : Nat) : Un2.ap [c, a, b] = fml% ∀ z, z ∈ c ↔ z ∈ a ∨ z ∈ b := by
  rw [F.ap_def _ _ (by simp)]; simp only [Un2, zsimp]
theorem Pow_def (q a : Nat) : Pow.ap [q, a] = fml% ∀ z, z ∈ q ↔ Sub⟨z, a⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Pow, zsimp]
theorem Prod_def (c a b : Nat) :
    Prod.ap [c, a, b] = fml% ∀ p, p ∈ c ↔ ∃ x ∈ a, ∃ y ∈ b, Pair⟨p, x, y⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Prod, zsimp]
theorem Fst_def (p x : Nat) : Fst.ap [p, x] = fml% ∃ y, Pair⟨p, x, y⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Fst, zsimp]
theorem Snd_def (p y : Nat) : Snd.ap [p, y] = fml% ∃ x, Pair⟨p, x, y⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Snd, zsimp]
theorem Ap_def (f x y : Nat) : Ap.ap [f, x, y] = fml% ∃ p, p ∈ f ∧ Pair⟨p, x, y⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Ap, zsimp]
theorem Suc_def (y x : Nat) : Suc.ap [y, x] = fml% ∀ z, z ∈ y ↔ z ∈ x ∨ z = x := by
  rw [F.ap_def _ _ (by simp)]; simp only [Suc, zsimp]
theorem Ind_def (w : Nat) :
    Ind.ap [w] = fml% (∃ e ∈ w, Emp⟨e⟩) ∧ ∀ x ∈ w, ∃ y ∈ w, Suc⟨y, x⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Ind, zsimp]
theorem Omega_def (o : Nat) : Omega.ap [o] = fml% ∀ z, z ∈ o ↔ ∀ w, Ind⟨w⟩ → z ∈ w := by
  rw [F.ap_def _ _ (by simp)]; simp only [Omega, zsimp]
theorem Fn_def (f a : Nat) : Fn.ap [f, a] = fml% (∀ p, p ∈ f → ∃ x ∈ a, ∃ y, Pair⟨p, x, y⟩) ∧
    ∀ x ∈ a, ∃ y, Ap⟨f, x, y⟩ ∧ ∀ y', Ap⟨f, x, y'⟩ → y' = y := by
  rw [F.ap_def _ _ (by simp)]; simp only [Fn, zsimp]

/-! ### Sets given by their elements -/

/-- A set is determined by its elements. -/
def setUniq (φ : Fml) : Thm Γ (fml% ∀ a, ∀ b, (∀ z, z ∈ a ↔ {φ}⟨z⟩) → (∀ z, z ∈ b ↔ {φ}⟨z⟩) →
    a = b) := .lem "set.uniq" (by
  zintro a b ha hb
  zapply Thm.ax .ext [a, b]
  zintro z; zsplit
  · zintro h; zapply hb z; zexact ha z h
  · zintro h; zapply ha z; zexact hb z h)

/-! ### The empty set -/

def empEx : Thm Γ (fml% ∃ e, Emp⟨e⟩) := .lem "emp.ex" (by
  zobtain ⟨e, he⟩ := Thm.ax (.sep .bot) [0]
  zexists e
  zunfold Emp_def
  zintro z h
  zobtain ⟨_, h'⟩ := he z h
  zexact h')

def empUniq : Thm Γ (fml% ∀ a, ∀ b, Emp⟨a⟩ → Emp⟨b⟩ → a = b) := .lem "emp.uniq" (by
  zintro a b ha hb
  zunfold Emp_def at ha
  zunfold Emp_def at hb
  zapply Thm.ax .ext [a, b]
  zintro z; zsplit
  · zintro h; zexfalso; zexact ha z h
  · zintro h; zexfalso; zexact hb z h)

/-! ### Unordered pairs -/

def upEx : Thm Γ (fml% ∀ a, ∀ b, ∃ p, Up⟨p, a, b⟩) := .lem "up.ex" (by
  zintro a b
  zunfold Up_def
  zexact Thm.ax .pair [a, b])

def upUniq : Thm Γ (fml% ∀ a, ∀ b, ∀ p, ∀ q, Up⟨p, a, b⟩ → Up⟨q, a, b⟩ → p = q) :=
  .lem "up.uniq" (by
  zintro a b p q hp hq
  zunfold Up_def at hp
  zunfold Up_def at hq
  zexact setUniq (fml%[z] z = a ∨ z = b) p q hp hq)

def upMemL : Thm Γ (fml% ∀ a, ∀ b, ∀ p, Up⟨p, a, b⟩ → a ∈ p) := .lem "up.memL" (by
  zintro a b p h
  zunfold Up_def at h
  zapply h a; zleft; zrfl)

def upMemR : Thm Γ (fml% ∀ a, ∀ b, ∀ p, Up⟨p, a, b⟩ → b ∈ p) := .lem "up.memR" (by
  zintro a b p h
  zunfold Up_def at h
  zapply h b; zright; zrfl)

def upCases : Thm Γ (fml% ∀ a, ∀ b, ∀ p, ∀ z, Up⟨p, a, b⟩ → z ∈ p → z = a ∨ z = b) :=
  .lem "up.cases" (by
  zintro a b p z h hz
  zunfold Up_def at h
  zexact h z hz)

/-! ### `{∅}` -/

def oneEx : Thm Γ (fml% ∃ o, One⟨o⟩) := .lem "one.ex" (by
  zobtain ⟨e, he⟩ := empEx
  zobtain ⟨o, ho⟩ := upEx e e
  zexists o
  zunfold One_def
  zintro z; zsplit
  · zintro hz
    zcases upCases e e o z ho hz with k k <;> (zrw ← k using fml%[v] Emp⟨v⟩; zexact he)
  · zintro hz
    zhave k := empUniq z e hz he
    zrw ← k using fml%[v] v ∈ o
    zexact upMemL e e o ho)

def oneUniq : Thm Γ (fml% ∀ a, ∀ b, One⟨a⟩ → One⟨b⟩ → a = b) := .lem "one.uniq" (by
  zintro a b ha hb
  zunfold One_def at ha
  zunfold One_def at hb
  zexact setUniq (fml%[z] Emp⟨z⟩) a b ha hb)

/-- `∅ ≠ {∅}`. -/
def empNotOne : Thm Γ (fml% ∀ v, Emp⟨v⟩ → One⟨v⟩ → ⊥) := .lem "emp.not.one" (by
  zintro v he ho
  zunfold One_def at ho
  zhave m : fml% v ∈ v
  · zapply ho v; zexact he
  zunfold Emp_def at he
  zexact he v m)

/-- Excluded middle. -/
def em (φ : Fml) : Thm Γ (fml% {φ} ∨ ¬ {φ}) := by
  zbycontra h
  zapply h; zright
  zintro k
  zapply h; zleft
  zexact k

/-- A set whose elements are `∅` is `∅` or `{∅}`. -/
def subOne : Thm Γ (fml% ∀ y, (∀ z ∈ y, Emp⟨z⟩) → Emp⟨y⟩ ∨ One⟨y⟩) := .lem "sub.one" (by
  zintro y h
  zcases em (fml% ∃ z, z ∈ y) with k k
  · zright
    zobtain ⟨z0, hz0⟩ := k
    zunfold One_def
    zintro z; zsplit
    · zintro hz; zexact h z hz
    · zintro hz
      zhave e := empUniq z z0 hz (h z0 hz0)
      zrw ← e using fml%[v] v ∈ y
      zexact hz0
  · zleft
    zunfold Emp_def
    zintro z hz
    zapply k
    zexists z; zexact hz)

/-! ### `{∅, {∅}}` -/

def twoEx : Thm Γ (fml% ∃ t, Two⟨t⟩) := .lem "two.ex" (by
  zobtain ⟨e, he⟩ := empEx
  zobtain ⟨o, ho⟩ := oneEx
  zobtain ⟨t, ht⟩ := upEx e o
  zexists t
  zunfold Two_def
  zintro z; zsplit
  · zintro hz
    zcases upCases e o t z ht hz with k k
    · zleft; zrw ← k using fml%[w] Emp⟨w⟩; zexact he
    · zright; zrw ← k using fml%[w] One⟨w⟩; zexact ho
  · zintro hz
    zcases hz with k k
    · zhave m := empUniq z e k he
      zrw ← m using fml%[w] w ∈ t
      zexact upMemL e o t ht
    · zhave m := oneUniq z o k ho
      zrw ← m using fml%[w] w ∈ t
      zexact upMemR e o t ht)

def twoUniq : Thm Γ (fml% ∀ a, ∀ b, Two⟨a⟩ → Two⟨b⟩ → a = b) := .lem "two.uniq" (by
  zintro a b ha hb
  zunfold Two_def at ha
  zunfold Two_def at hb
  zexact setUniq (fml%[z] Emp⟨z⟩ ∨ One⟨z⟩) a b ha hb)

/-! ### Ordered pairs -/

def pairEx : Thm Γ (fml% ∀ a, ∀ b, ∃ p, Pair⟨p, a, b⟩) := .lem "pair.ex" (by
  zintro a b
  zobtain ⟨s, hs⟩ := upEx a a
  zobtain ⟨t, ht⟩ := upEx a b
  zobtain ⟨p, hp⟩ := upEx s t
  zexists p
  zunfold Pair_def
  zintro z; zsplit
  · zintro hz
    zcases upCases s t p z hp hz with k k
    · zleft; zrw ← k using fml%[v] Up⟨v, a, a⟩; zexact hs
    · zright; zrw ← k using fml%[v] Up⟨v, a, b⟩; zexact ht
  · zintro hz
    zcases hz with k k
    · zhave e := upUniq a a z s k hs
      zrw ← e using fml%[v] v ∈ p
      zexact upMemL s t p hp
    · zhave e := upUniq a b z t k ht
      zrw ← e using fml%[v] v ∈ p
      zexact upMemR s t p hp)

def pairUniq : Thm Γ (fml% ∀ a, ∀ b, ∀ p, ∀ q, Pair⟨p, a, b⟩ → Pair⟨q, a, b⟩ → p = q) :=
  .lem "pair.uniq" (by
  zintro a b p q hp hq
  zunfold Pair_def at hp
  zunfold Pair_def at hq
  zexact setUniq (fml%[z] Up⟨z, a, a⟩ ∨ Up⟨z, a, b⟩) p q hp hq)

/-- `⟨a, b⟩ = ⟨c, d⟩` implies `a = c` and `b = d`. -/
def pairInj : Thm Γ (fml% ∀ a, ∀ b, ∀ c, ∀ d, ∀ p, Pair⟨p, a, b⟩ → Pair⟨p, c, d⟩ →
    a = c ∧ b = d) := .lem "pair.inj" (by
  zintro a b c d p h1 h2
  zunfold Pair_def at h1
  zunfold Pair_def at h2
  zobtain ⟨s, hs⟩ := upEx a a
  zobtain ⟨t, ht⟩ := upEx a b
  -- `{a} ∈ p`, so `{a} = {c}` or `{a} = {c, d}`; in both cases `c = a`
  zhave hsp : fml% Up⟨s, c, c⟩ ∨ Up⟨s, c, d⟩
  · zapply h2 s; zapply h1 s; zleft; zexact hs
  zhave hca : fml% c = a
  · zhave hcs : fml% c ∈ s
    · zcases hsp with k k
      · zexact upMemL c c s k
      · zexact upMemL c d s k
    zcases upCases a a s c hs hcs with k k <;> zexact k
  -- `{a, b} ∈ p`, so `{a, b} = {c}` or `{a, b} = {c, d}`
  zhave htp : fml% Up⟨t, c, c⟩ ∨ Up⟨t, c, d⟩
  · zapply h2 t; zapply h1 t; zright; zexact ht
  zsplit
  · zsymm; zexact hca
  · zcases htp with k k
    · -- `b = c`; and `{c, d} ∈ p` is `{a}` or `{a, b}`, so `d = a` or `d = b`
      zhave hbc : fml% b = c
      · zcases upCases c c t b k (upMemR a b t ht) with e e <;> zexact e
      zobtain ⟨r, hr⟩ := upEx c d
      zhave hrp : fml% Up⟨r, a, a⟩ ∨ Up⟨r, a, b⟩
      · zapply h1 r; zapply h2 r; zright; zexact hr
      zcases hrp with k' k'
      · zcases upCases a a r d k' (upMemR c d r hr) with e e <;>
          (ztrans c; zexact hbc; ztrans a; zexact hca; zsymm; zexact e)
      · zcases upCases a b r d k' (upMemR c d r hr) with e e
        · ztrans c; zexact hbc; ztrans a; zexact hca; zsymm; zexact e
        · zsymm; zexact e
    · -- `b = c` or `b = d`; if `b = c`, then `d = a` or `d = b`
      zcases upCases c d t b k (upMemR a b t ht) with e e
      · zcases upCases a b t d ht (upMemR c d t k) with e' e'
        · ztrans c; zexact e; ztrans a; zexact hca; zsymm; zexact e'
        · zsymm; zexact e'
      · zexact e)

/-- The first component of `⟨a, b⟩` is `a`. -/
def fstPair : Thm Γ (fml% ∀ p, ∀ a, ∀ b, Pair⟨p, a, b⟩ → ∀ x, Fst⟨p, x⟩ ↔ x = a) :=
  .lem "fst.pair" (by
  zintro p a b h x
  zunfold Fst_def
  zsplit
  · zintro hx
    zobtain ⟨y, hy⟩ := hx
    zobtain ⟨e, _⟩ := pairInj x y a b p hy h
    zexact e
  · zintro e
    zexists b
    zrw ← e using fml%[v] Pair⟨p, v, b⟩
    zexact h)

/-- The second component of `⟨a, b⟩` is `b`. -/
def sndPair : Thm Γ (fml% ∀ p, ∀ a, ∀ b, Pair⟨p, a, b⟩ → ∀ y, Snd⟨p, y⟩ ↔ y = b) :=
  .lem "snd.pair" (by
  zintro p a b h y
  zunfold Snd_def
  zsplit
  · zintro hy
    zobtain ⟨x, hx⟩ := hy
    zobtain ⟨_, e⟩ := pairInj x y a b p hx h
    zexact e
  · zintro e
    zexists a
    zrw ← e using fml%[v] Pair⟨p, a, v⟩
    zexact h)

/-! ### Unions, power sets, products -/

def un2Ex : Thm Γ (fml% ∀ a, ∀ b, ∃ c, Un2⟨c, a, b⟩) := .lem "un2.ex" (by
  zintro a b
  zobtain ⟨s, hs⟩ := upEx a b
  zobtain ⟨c, hc⟩ := Thm.ax .union [s]
  zexists c
  zunfold Un2_def
  zintro z; zsplit
  · zintro hz
    zobtain ⟨y, hy, hzy⟩ := hc z hz
    zcases upCases a b s y hs hy with e e
    · zleft; zrw e using fml%[v] z ∈ v; zexact hzy
    · zright; zrw e using fml%[v] z ∈ v; zexact hzy
  · zintro hz
    zapply hc z
    zcases hz with k k
    · zexists a; zsplit
      · zexact upMemL a b s hs
      · zexact k
    · zexists b; zsplit
      · zexact upMemR a b s hs
      · zexact k)

def powEx : Thm Γ (fml% ∀ a, ∃ q, Pow⟨q, a⟩) := .lem "pow.ex" (by
  zintro a
  zunfold Pow_def Sub_def
  zexact Thm.ax .power [a])

/-- `𝒫𝒫(a ∪ b)` contains every pair `⟨x, y⟩` with `x ∈ a` and `y ∈ b`. -/
def pairPow : Thm Γ (fml% ∀ a, ∀ b, ∀ c, ∀ q, ∀ w, Un2⟨c, a, b⟩ → Pow⟨q, c⟩ → Pow⟨w, q⟩ →
    ∀ x ∈ a, ∀ y ∈ b, ∀ p, Pair⟨p, x, y⟩ → p ∈ w) := .lem "pair.pow" (by
  zintro a b c q w hc hq hw x hx y hy p hp
  zunfold Pow_def at hw
  zunfold Pow_def at hq
  zunfold Un2_def at hc
  zunfold Pair_def at hp
  zapply hw p
  zunfold Sub_def
  zintro z hz
  zapply hq z
  zunfold Sub_def
  zintro v hv
  zapply hc v
  zcases hp z hz with k k
  · zleft
    zcases upCases x x z v k hv with e e <;> (zrw ← e using fml%[u] u ∈ a; zexact hx)
  · zcases upCases x y z v k hv with e e
    · zleft; zrw ← e using fml%[u] u ∈ a; zexact hx
    · zright; zrw ← e using fml%[u] u ∈ b; zexact hy)

/-- A set that contains every pair `⟨x, y⟩` with `x ∈ a` and `y ∈ b`: `𝒫𝒫(a ∪ b)`. -/
def prodBound : Thm Γ (fml% ∀ a, ∀ b, ∃ w, ∀ x ∈ a, ∀ y ∈ b, ∀ p, Pair⟨p, x, y⟩ → p ∈ w) :=
  .lem "prod.bound" (by
  zintro a b
  zobtain ⟨c, hc⟩ := un2Ex a b
  zobtain ⟨q, hq⟩ := powEx c
  zobtain ⟨w, hw⟩ := powEx q
  zexists w
  zexact pairPow a b c q w hc hq hw)

def prodEx : Thm Γ (fml% ∀ a, ∀ b, ∃ c, Prod⟨c, a, b⟩) := .lem "prod.ex" (by
  zintro a b
  zobtain ⟨w, hw⟩ := prodBound a b
  zobtain ⟨c, hc⟩ := Thm.ax (.sep (fml%[p] ∃ x ∈ a, ∃ y ∈ b, Pair⟨p, x, y⟩)) [w]
  zexists c
  zunfold Prod_def
  zintro p; zsplit
  · zintro h
    zobtain ⟨_, k⟩ := hc p h
    zexact k
  · zintro h
    zapply hc p
    zsplit
    · zobtain ⟨x, hx, y, hy, hp⟩ := h
      zexact hw x hx y hy p hp
    · zexact h)

def prodUniq : Thm Γ (fml% ∀ a, ∀ b, ∀ c, ∀ d, Prod⟨c, a, b⟩ → Prod⟨d, a, b⟩ → c = d) :=
  .lem "prod.uniq" (by
  zintro a b c d hc hd
  zunfold Prod_def at hc
  zunfold Prod_def at hd
  zexact setUniq (fml%[p] ∃ x ∈ a, ∃ y ∈ b, Pair⟨p, x, y⟩) c d hc hd)

/-! ### Replacement: the image and the graph of a definable function -/

/-- The image of `a` under the function defined by `φ⟨x, y⟩`. -/
def image (φ : Fml) : Thm Γ (fml% ∀ a, (∀ x ∈ a, ∃! y, {φ}⟨x, y⟩) →
    ∃ b, ∀ y, y ∈ b ↔ ∃ x ∈ a, {φ}⟨x, y⟩) := .lem "image" (by
  zintro a h
  zapply Thm.ax (.repl (fml%[y, x] {φ}⟨x, y⟩)) [a]
  zintro x hx
  zobtain ⟨y, hy, hu⟩ := h x hx
  zexists y
  zintro y'; zsplit
  · zintro h'; zexact hu y' h'
  · zintro e; zrw ← e using fml%[v] {φ}⟨x, v⟩; zexact hy)

/-- The graph on `a` of the function defined by `φ⟨x, y⟩`. -/
def graph (φ : Fml) : Thm Γ (fml% ∀ a, (∀ x ∈ a, ∃! y, {φ}⟨x, y⟩) →
    ∃ g, ∀ p, p ∈ g ↔ ∃ x ∈ a, ∃ y, {φ}⟨x, y⟩ ∧ Pair⟨p, x, y⟩) := .lem "graph" (by
  zintro a h
  zapply image (fml%[x, p] ∃ y, {φ}⟨x, y⟩ ∧ Pair⟨p, x, y⟩) a
  zintro x hx
  zobtain ⟨y, hy, hu⟩ := h x hx
  zobtain ⟨p, hp⟩ := pairEx x y
  zexists p; zsplit
  · zexists y; zsplit
    · zexact hy
    · zexact hp
  · zintro q hq
    zobtain ⟨y', hy', hq'⟩ := hq
    zhave e := hu y' hy'
    zapply pairUniq x y q p
    · zrw e using fml%[v] Pair⟨q, x, v⟩; zexact hq'
    · zexact hp)

/-! ### Sets of functions -/

/-- The set of functions `f` on `a` with `φ⟨x, f(x)⟩` for `x ∈ a`, if `φ⟨x, y⟩` bounds `y` by a set
`w`: a subset of `𝒫(a × w)`, by Separation. -/
def funSet (φ : Fml) : Thm Γ (fml% ∀ a, ∀ w, (∀ x ∈ a, ∀ y, {φ}⟨x, y⟩ → y ∈ w) →
    ∃ s, ∀ f, f ∈ s ↔ Fn⟨f, a⟩ ∧ ∀ x ∈ a, ∀ y, Ap⟨f, x, y⟩ → {φ}⟨x, y⟩) := .lem "fun.set" (by
  zintro a w hw
  zobtain ⟨c, hc⟩ := prodEx a w
  zobtain ⟨q, hq⟩ := powEx c
  zobtain ⟨s, hs⟩ :=
    Thm.ax (.sep (fml%[f] Fn⟨f, a⟩ ∧ ∀ x ∈ a, ∀ y, Ap⟨f, x, y⟩ → {φ}⟨x, y⟩)) [q]
  zexists s
  zintro f; zsplit
  · zintro k
    zobtain ⟨_, k'⟩ := hs f k
    zexact k'
  · zintro k
    zapply hs f; zsplit
    · zunfold Pow_def at hq
      zapply hq f
      zunfold Sub_def
      zintro p hp
      zunfold Prod_def at hc
      zapply hc p
      zobtain ⟨hfn, hv⟩ := k
      zunfold Fn_def at hfn
      zobtain ⟨h1, _⟩ := hfn
      zobtain ⟨x, hx, y, hpxy⟩ := h1 p hp
      zexists x; zsplit
      · zexact hx
      · zexists y; zsplit
        · zapply hw x hx y
          zapply hv x hx y
          zunfold Ap_def
          zexists p; zsplit
          · zexact hp
          · zexact hpxy
        · zexact hpxy
    · zexact k)

/-! ### The universe -/

theorem GUf_def (u : Nat) : GUf.ap [u] = fGU.at_ [u] 0 := F.ap_def _ _ (by simp)

/-- `∅ ∈ u`: `u` contains an infinite set, which contains `∅`, and `u` is transitive. -/
def guEmp : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∃ e ∈ u, Emp⟨e⟩) := .lem "gu.emp" (by
  zintro u hu
  zunfold GUf_def fGU fUp fEmp fSuc fPair at hu
  zobtain ⟨ht, _, _, ⟨w, hw, ⟨e, he, hee⟩, _⟩, _⟩ := hu
  zexists e; zsplit
  · zexact ht w hw e he
  · zunfold Emp_def; zexact hee)

/-- `{∅} ∈ u`: `u` is closed under pairs. -/
def guOne : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∃ o ∈ u, One⟨o⟩) := .lem "gu.one" (by
  zintro u hu
  zobtain ⟨e, heu, he⟩ := guEmp u hu
  zunfold GUf_def fGU fUp fEmp fSuc fPair at hu
  zobtain ⟨_, hp, _⟩ := hu
  zobtain ⟨o, hou, ho⟩ := hp e heu e heu
  zexists o; zsplit
  · zexact hou
  · zunfold One_def
    zintro z; zsplit
    · zintro hz
      zcases ho z hz with k k <;> (zrw ← k using fml%[v] Emp⟨v⟩; zexact he)
    · zintro hz
      zapply ho z; zleft; zexact empUniq z e hz he)

/-- `{∅, {∅}} ∈ u`: `u` is closed under pairs. -/
def guTwo : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∃ t ∈ u, Two⟨t⟩) := .lem "gu.two" (by
  zintro u hu
  zobtain ⟨e, heu, he⟩ := guEmp u hu
  zobtain ⟨o, hou, ho⟩ := guOne u hu
  zunfold GUf_def fGU fUp fEmp fSuc fPair at hu
  zobtain ⟨_, hp, _⟩ := hu
  zobtain ⟨t, htu, ht⟩ := hp e heu o hou
  zexists t; zsplit
  · zexact htu
  · zunfold Two_def
    zintro z; zsplit
    · zintro hz
      zcases ht z hz with k k
      · zright; zrw ← k using fml%[w] One⟨w⟩; zexact ho
      · zleft; zrw ← k using fml%[w] Emp⟨w⟩; zexact he
    · zintro hz
      zapply ht z
      zcases hz with k k
      · zright; zexact empUniq z e k he
      · zleft; zexact oneUniq z o k ho)

/-- `u` is closed under subsets of its elements: a subset of `x ∈ u` is in `𝒫 x ∈ u`. -/
def guSub : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∀ x ∈ u, ∀ z, Sub⟨z, x⟩ → z ∈ u) := .lem "gu.sub" (by
  zintro u hu x hx z hz
  zunfold GUf_def fGU fUp fEmp fSuc fPair at hu
  zobtain ⟨ht, _, hpow, _, _⟩ := hu
  zobtain ⟨q, hqu, hq⟩ := hpow x hx
  zapply ht q hqu z
  zapply hq z
  zunfold Sub_def at hz
  zexact hz)

/-- **Unions of families**: for `i ∈ u` and a function `φ` from `i` to `u`, `⋃_{x ∈ i} φ(x) ∈ u`. -/
def guUnion (φ : Fml) : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∀ i ∈ u,
    (∀ x ∈ i, ∃ y ∈ u, {φ}⟨x, y⟩ ∧ ∀ y', {φ}⟨x, y'⟩ → y' = y) →
    ∃ s ∈ u, ∀ z, z ∈ s ↔ ∃ x ∈ i, ∃ y, {φ}⟨x, y⟩ ∧ z ∈ y) := .lem "gu.union" (by
  zintro u hu i hi hF
  zhave hfun : fml% ∀ x ∈ i, ∃! y, {φ}⟨x, y⟩
  · zintro x hx
    zobtain ⟨y, _, hy, hyu⟩ := hF x hx
    zexists y; zsplit
    · zexact hy
    · zexact hyu
  zobtain ⟨g, hg⟩ := graph φ i hfun
  -- `⟨x, y⟩ ∈ g` iff `φ(x, y)`, for `x ∈ i`
  zhave hgr : fml% ∀ x ∈ i, ∀ y, (∃ p, Pair⟨p, x, y⟩ ∧ p ∈ g) ↔ {φ}⟨x, y⟩
  · zintro x hx y; zsplit
    · zintro k
      zobtain ⟨p, hp, hpg⟩ := k
      zobtain ⟨x', _, y', hy', hq⟩ := hg p hpg
      zobtain ⟨e1, e2⟩ := pairInj x y x' y' p hp hq
      zrw ← e1 using fml%[v] {φ}⟨v, y⟩
      zrw ← e2 using fml%[v] {φ}⟨x', v⟩
      zexact hy'
    · zintro k
      zobtain ⟨p, hp⟩ := pairEx x y
      zexists p; zsplit
      · zexact hp
      · zapply hg p
        zexists x; zsplit
        · zexact hx
        · zexists y; zsplit
          · zexact k
          · zexact hp
  zhave hprem : fml% ∀ x ∈ i, ∃ y ∈ u, ∀ v, (∃ p, Pair⟨p, x, v⟩ ∧ p ∈ g) ↔ v = y
  · zintro x hx
    zobtain ⟨y, hyu, hy, hyuq⟩ := hF x hx
    zexists y; zsplit
    · zexact hyu
    · zintro v; zsplit
      · zintro k
        zapply hyuq v
        zapply hgr x hx v; zexact k
      · zintro e
        zapply hgr x hx v
        zrw ← e using fml%[w] {φ}⟨x, w⟩
        zexact hy
  zunfold Pair_def Up_def at hgr
  zunfold Pair_def Up_def at hprem
  zunfold GUf_def fGU fUp fEmp fSuc fPair at hu
  zobtain ⟨_, _, _, _, hun⟩ := hu
  zobtain ⟨s, hsu, hs⟩ := hun i hi g hprem
  zexists s; zsplit
  · zexact hsu
  · zintro z; zsplit
    · zintro hz
      zobtain ⟨x, hx, y, hxy, hzy⟩ := hs z hz
      zexists x; zsplit
      · zexact hx
      · zexists y; zsplit
        · zapply hgr x hx y; zexact hxy
        · zexact hzy
    · zintro k
      zobtain ⟨x, hx, y, hxy, hzy⟩ := k
      zapply hs z
      zexists x; zsplit
      · zexact hx
      · zexists y; zsplit
        · zapply hgr x hx y; zexact hxy
        · zexact hzy)

/-- `𝒫 x ∈ u` for `x ∈ u`. -/
def guPow : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∀ x ∈ u, ∃ q ∈ u, Pow⟨q, x⟩) := .lem "gu.pow" (by
  zintro u hu x hx
  zunfold GUf_def fGU fUp fEmp fSuc fPair at hu
  zobtain ⟨_, _, hpow, _, _⟩ := hu
  zobtain ⟨q, hqu, hq⟩ := hpow x hx
  zexists q; zsplit
  · zexact hqu
  · zunfold Pow_def Sub_def; zexact hq)

/-- `{a, b} ∈ u` for `a, b ∈ u`. -/
def guUp : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∀ a ∈ u, ∀ b ∈ u, ∃ p ∈ u, Up⟨p, a, b⟩) := .lem "gu.up" (by
  zintro u hu a ha b hb
  zunfold GUf_def fGU fUp fEmp fSuc fPair at hu
  zobtain ⟨_, hp, _⟩ := hu
  zobtain ⟨p, hpu, hp'⟩ := hp b hb a ha
  zexists p; zsplit
  · zexact hpu
  · zunfold Up_def; zexact hp')

/-- **Pairs**: `⟨a, b⟩ ∈ u` for `a, b ∈ u`: it is a subset of `{{a}, {a, b}} ∈ u`. -/
def guPair : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∀ a ∈ u, ∀ b ∈ u, ∀ p, Pair⟨p, a, b⟩ → p ∈ u) :=
  .lem "gu.pair" (by
  zintro u hu a ha b hb p hp
  zobtain ⟨s, hsu, hs⟩ := guUp u hu a ha a ha
  zobtain ⟨t, htu, ht⟩ := guUp u hu a ha b hb
  zobtain ⟨r, hru, hr⟩ := guUp u hu s hsu t htu
  zapply guSub u hu r hru p
  zunfold Sub_def
  zintro z hz
  zunfold Pair_def at hp
  zcases hp z hz with k k
  · zhave e := upUniq a a z s k hs
    zrw ← e using fml%[v] v ∈ r
    zexact upMemL s t r hr
  · zhave e := upUniq a b z t k ht
    zrw ← e using fml%[v] v ∈ r
    zexact upMemR s t r hr)

/-- `a ∪ b ∈ u` for `a, b ∈ u`: the union of the family `x ↦ x` on `{a, b}`. -/
def guUn2 : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∀ a ∈ u, ∀ b ∈ u, ∃ c ∈ u, Un2⟨c, a, b⟩) := .lem "gu.un2" (by
  zintro u hu a ha b hb
  zobtain ⟨i, hiu, hi⟩ := guUp u hu a ha b hb
  zhave hF : fml% ∀ x ∈ i, ∃ y ∈ u, y = x ∧ ∀ y', y' = x → y' = y
  · zintro x hx
    zexists x; zsplit
    · zcases upCases a b i x hi hx with e e
      · zrw ← e using fml%[v] v ∈ u; zexact ha
      · zrw ← e using fml%[v] v ∈ u; zexact hb
    · zsplit
      · zrfl
      · zintro y' e; zexact e
  zobtain ⟨c, hcu, hc⟩ := guUnion (fml%[x, y] y = x) u hu i hiu hF
  zexists c; zsplit
  · zexact hcu
  · zunfold Un2_def
    zintro z; zsplit
    · zintro hz
      zobtain ⟨x, hx, y, e, hzy⟩ := hc z hz
      zcases upCases a b i x hi hx with e' e'
      · zleft
        zrw e' using fml%[v] z ∈ v
        zrw e using fml%[v] z ∈ v
        zexact hzy
      · zright
        zrw e' using fml%[v] z ∈ v
        zrw e using fml%[v] z ∈ v
        zexact hzy
    · zintro k
      zapply hc z
      zcases k with k k
      · zexists a; zsplit
        · zexact upMemL a b i hi
        · zexists a; zsplit
          · zrfl
          · zexact k
      · zexists b; zsplit
        · zexact upMemR a b i hi
        · zexists b; zsplit
          · zrfl
          · zexact k)

/-- **Products**: `a × b ∈ u` for `a, b ∈ u`: it is a subset of `𝒫𝒫(a ∪ b) ∈ u`. -/
def guProd : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∀ a ∈ u, ∀ b ∈ u, ∀ c, Prod⟨c, a, b⟩ → c ∈ u) :=
  .lem "gu.prod" (by
  zintro u hu a ha b hb c hc
  zobtain ⟨d, hdu, hd⟩ := guUn2 u hu a ha b hb
  zobtain ⟨q, hqu, hq⟩ := guPow u hu d hdu
  zobtain ⟨w, hwu, hw⟩ := guPow u hu q hqu
  zapply guSub u hu w hwu c
  zunfold Sub_def
  zintro p hpc
  zunfold Prod_def at hc
  zobtain ⟨x, hx, y, hy, hp⟩ := hc p hpc
  zexact pairPow a b d q w hd hq hw x hx y hy p hp)

/-- **Sets of functions**: a set of functions from `a ∈ u` to `w ∈ u` is in `u`: it is a subset of
`𝒫(a × w) ∈ u`. -/
def guFun : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∀ a ∈ u, ∀ w ∈ u, ∀ s,
    (∀ f ∈ s, Fn⟨f, a⟩ ∧ ∀ x ∈ a, ∀ y, Ap⟨f, x, y⟩ → y ∈ w) → s ∈ u) := .lem "gu.fun" (by
  zintro u hu a ha w hw s hs
  zobtain ⟨c, hc⟩ := prodEx a w
  zhave hcu := guProd u hu a ha w hw c hc
  zobtain ⟨q, hqu, hq⟩ := guPow u hu c hcu
  zapply guSub u hu q hqu s
  zunfold Sub_def
  zintro f hf
  zunfold Pow_def at hq
  zapply hq f
  zunfold Sub_def
  zintro p hp
  zunfold Prod_def at hc
  zapply hc p
  zobtain ⟨hfn, hv⟩ := hs f hf
  zunfold Fn_def at hfn
  zobtain ⟨h1, _⟩ := hfn
  zobtain ⟨x, hx, y, hpxy⟩ := h1 p hp
  zexists x; zsplit
  · zexact hx
  · zexists y; zsplit
    · zapply hv x hx y
      zunfold Ap_def
      zexists p; zsplit
      · zexact hp
      · zexact hpxy
    · zexact hpxy)

/-- `u` has an inductive element. -/
def guInd : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∃ w ∈ u, Ind⟨w⟩) := .lem "gu.ind" (by
  zintro u hu
  zunfold GUf_def fGU fUp fEmp fSuc fPair at hu
  zobtain ⟨_, _, _, hinf, _⟩ := hu
  zunfold Ind_def Emp_def Suc_def
  zexact hinf)

/-- **`ω ∈ u`**: `ω`, the intersection of the inductive sets, is a subset of an inductive element. -/
def guOmega : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∃ o ∈ u, Omega⟨o⟩) := .lem "gu.omega" (by
  zintro u hu
  zobtain ⟨w, hwu, hw⟩ := guInd u hu
  zobtain ⟨o, ho⟩ := Thm.ax (.sep (fml%[z] ∀ v, Ind⟨v⟩ → z ∈ v)) [w]
  zexists o; zsplit
  · zapply guSub u hu w hwu o
    zunfold Sub_def
    zintro z hz
    zobtain ⟨k, _⟩ := ho z hz
    zexact k
  · zunfold Omega_def
    zintro z; zsplit
    · zintro hz
      zobtain ⟨_, k⟩ := ho z hz
      zexact k
    · zintro k
      zapply ho z; zsplit
      · zexact k w hw
      · zexact k)

end TTinZFC.Lib
