import TTinZFC.Omega
/-!
# The bridge between `⟦ℕ⟧` and `ω`

Under the hypothesis `GU(u)`, ZFC compares the reading of arithmetic in the type theory
(`AFml.ty`, interpreted in `sets` by `den`) with its reading in ZFC (`AFml.zfcB`, `Omega.lean`).

* **Trees.** `NT⟨y⟩`: `y` is the set of trees of `ℕ = W b : 2. ite b 1 0`, `ZT⟨z⟩`: `z` is the tree
  of `0`, and `ST⟨s, v⟩`: `s` is the tree of `succ v`. `natVal`: `⟦ℕ⟧ = y` at every point.
  `zeroAt`, `succAt`: the values of `zero` and `succ t`.
* **The isomorphism (a).** `RN⟨w, m, o⟩`: `m ∈ ω = o` and `w = succ^m(0)`, given by recursion on
  `ω` (`Iter`, `Omega.lean`). `rnIso`: `R` is a bijection between `⟦ℕ⟧` and `ω`. It respects `0`
  and `succ` (`rnZT`, `rnST`), and `+` and `×` (`addOK`, `mulOK`: the values of `⟦addR⟧` and
  `⟦mulR⟧` are related to `Add` and `Mul`).
* **Terms.** `termBr`: at a point `c` whose variables are related to `ν` (`Env`), the value of `t`
  is related to `m` iff `t.zfc ν m`.
* **Formulas (b).** `bridge`: at such a point, `⟦φ.ty⟧` has an element (`Inh`) iff `φ.zfcB ν o`.
  The cases are the lemmas `eqSem`, `botSem`, `andSem`, `orSem`, `impIntro`, `impElim`, `sigSem`,
  `piElim` and `piIntro`.

**The axiom of choice** is used in one place: `choiceFn`, which `piIntro` uses, which `bridge`
uses only in the case `∀`. A function that picks an element of `⟦A⟧(n)` for every `n` is needed
to give an element of `⟦Π n : ℕ. A⟧`.
-/

-- Closed proofs are computed when they are used, not when the module is loaded.
set_option compiler.extract_closed false

namespace TTinZFC.Lib
open Fml Tac

variable {Γ : List Fml}

/-- `K = {⟨∅, ∅⟩, ⟨1, 1⟩}`, the branching of `ℕ`: the label `b ∈ 2` has the branches `b`. -/
def KN : F 1 := ⟨fml%[K] ∀ p, p ∈ K ↔ ∃ b, (Emp⟨b⟩ ∨ One⟨b⟩) ∧ Pair⟨p, b, b⟩, by fbd⟩
/-- `y` is the set of trees of `K = {⟨∅, ∅⟩, ⟨1, 1⟩}`. -/
def NT : F 1 := ⟨fml%[y] ∃ K, KN⟨K⟩ ∧ Wt⟨y, K⟩, by fbd⟩
/-- `z = sup(∅, ∅)`: the tree of zero. -/
def ZT : F 1 := ⟨fml%[z] ∃ e, Emp⟨e⟩ ∧ Sup⟨z, e, e⟩, by fbd⟩
/-- `s = sup(1, f)` with `f = {⟨∅, v⟩}`: the successor tree of `v`. -/
def ST : F 2 := ⟨fml%[s, v] ∃ o, One⟨o⟩ ∧ ∃ f, Fn⟨f, o⟩ ∧ (∀ e, Emp⟨e⟩ → Ap⟨f, e, v⟩) ∧
  Sup⟨s, o, f⟩, by fbd⟩

theorem KN_def (K : Nat) :
    KN.ap [K] = fml% ∀ p, p ∈ K ↔ ∃ b, (Emp⟨b⟩ ∨ One⟨b⟩) ∧ Pair⟨p, b, b⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [KN, zsimp]
theorem NT_def (y : Nat) : NT.ap [y] = fml% ∃ K, KN⟨K⟩ ∧ Wt⟨y, K⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [NT, zsimp]
theorem ZT_def (z : Nat) : ZT.ap [z] = fml% ∃ e, Emp⟨e⟩ ∧ Sup⟨z, e, e⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [ZT, zsimp]
theorem ST_def (s v : Nat) : ST.ap [s, v] = fml% ∃ o, One⟨o⟩ ∧ ∃ f, Fn⟨f, o⟩ ∧
    (∀ e, Emp⟨e⟩ → Ap⟨f, e, v⟩) ∧ Sup⟨s, o, f⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [ST, zsimp]

/-- The values of `K`: `K(b) = b` for `b ∈ 2`. -/
def knAp : Thm Γ (fml% ∀ K, KN⟨K⟩ → ∀ a, ∀ d, Ap⟨K, a, d⟩ ↔ (Emp⟨a⟩ ∨ One⟨a⟩) ∧ d = a) :=
  .lem "kn.ap" (by
  zintro K hK a d
  zunfold KN_def at hK
  zsplit
  · zintro h
    zunfold Ap_def at h
    zobtain ⟨p, hp, hpad⟩ := h
    zobtain ⟨b, hb, hpb⟩ := hK p hp
    zobtain ⟨e1, e2⟩ := pairInj a d b b p hpad hpb
    zsplit
    · zrw ← e1 using fml%[v] Emp⟨v⟩ ∨ One⟨v⟩
      zexact hb
    · ztrans b
      · zexact e2
      · zsymm; zexact e1
  · zintro h
    zobtain ⟨hb, e⟩ := h
    zobtain ⟨p, hp⟩ := pairEx a a
    zunfold Ap_def
    zexists p; zsplit
    · zapply hK p
      zexists a; zsplit
      · zexact hb
      · zexact hp
    · zrw ← e using fml%[v] Pair⟨p, a, v⟩
      zexact hp)

/-- `K = {⟨∅, ∅⟩, ⟨1, 1⟩}` exists. -/
def knEx : Thm Γ (fml% ∃ K, KN⟨K⟩) := .lem "kn.ex" (by
  zobtain ⟨e, he⟩ := empEx
  zobtain ⟨o, ho⟩ := oneEx
  zobtain ⟨p, hp⟩ := pairEx e e
  zobtain ⟨q, hq⟩ := pairEx o o
  zobtain ⟨K, hK⟩ := upEx p q
  zexists K
  zunfold KN_def
  zintro r; zsplit
  · zintro hr
    zcases upCases p q K r hK hr with k k
    · zexists e; zsplit
      · zleft; zexact he
      · zrw ← k using fml%[v] Pair⟨v, e, e⟩
        zexact hp
    · zexists o; zsplit
      · zright; zexact ho
      · zrw ← k using fml%[v] Pair⟨v, o, o⟩
        zexact hq
  · zintro h
    zobtain ⟨b, hb, hrb⟩ := h
    zunfold Up_def at hK
    zapply hK r
    zcases hb with k k
    · zleft
      zhave eb := empUniq b e k he
      zapply pairUniq b b r p hrb
      zrw ← eb using fml%[v] Pair⟨p, v, v⟩
      zexact hp
    · zright
      zhave eb := oneUniq b o k ho
      zapply pairUniq b b r q hrb
      zrw ← eb using fml%[v] Pair⟨q, v, v⟩
      zexact hq)

/-- `K` is a function. -/
def knFun : Thm Γ (fml% ∀ K, KN⟨K⟩ → FunK⟨K⟩) := .lem "kn.fun" (by
  zintro K hK
  zunfold FunK_def
  zintro a d d' h h'
  zobtain ⟨_, e⟩ := knAp K hK a d h
  zobtain ⟨_, e'⟩ := knAp K hK a d' h'
  ztrans a
  · zexact e'
  · zsymm; zexact e)

/-- `⟦ℕ⟧` exists. -/
def ntEx : Thm Γ (fml% ∃ y, NT⟨y⟩) := .lem "nt.ex" (by
  zobtain ⟨K, hK⟩ := knEx
  zobtain ⟨y, hy⟩ := wEx K
  zexists y
  zunfold NT_def
  zexists K; zsplit
  · zexact hK
  · zexact hy)

/-- `⟦ℕ⟧` is unique. -/
def ntUniq : Thm Γ (fml% ∀ y, ∀ y', NT⟨y⟩ → NT⟨y'⟩ → y' = y) := .lem "nt.uniq" (by
  zintro y y' h h'
  zunfold NT_def at h
  zunfold NT_def at h'
  zobtain ⟨K, hK, hy⟩ := h
  zobtain ⟨K', hK', hy'⟩ := h'
  zhave eK : fml% K' = K
  · zunfold KN_def at hK
    zunfold KN_def at hK'
    zexact setUniq (fml%[p] ∃ b, (Emp⟨b⟩ ∨ One⟨b⟩) ∧ Pair⟨p, b, b⟩) K' K hK' hK
  zhave hy2 : fml% Wt⟨y', K⟩
  · zrw eK using fml%[v] Wt⟨y', v⟩
    zexact hy'
  zexact wUniq K y y' hy hy2)

/-- The empty function. -/
def fnEmp : Thm Γ (fml% ∀ e, ∀ y, Emp⟨e⟩ → FnTo⟨e, e, y⟩) := .lem "fn.emp" (by
  zintro e y he
  zunfold FnTo_def; zsplit
  · zunfold Fn_def; zsplit
    · zintro p hp
      zexfalso; zunfold Emp_def at he; zexact he p hp
    · zintro x hx
      zexfalso; zunfold Emp_def at he; zexact he x hx
  · zintro b t h
    zexfalso
    zunfold Ap_def at h
    zobtain ⟨p, hp, _⟩ := h
    zunfold Emp_def at he; zexact he p hp)

/-- `f = {⟨∅, v⟩}` is a function on `1`. -/
def fnOne : Thm Γ (fml% ∀ v, ∃ o, One⟨o⟩ ∧ ∃ f, Fn⟨f, o⟩ ∧
    ∀ x, ∀ w, Ap⟨f, x, w⟩ ↔ Emp⟨x⟩ ∧ w = v) :=
  .lem "fn.one" (by
  zintro v
  zobtain ⟨e, he⟩ := empEx
  zobtain ⟨o, ho⟩ := oneEx
  zobtain ⟨q, hq⟩ := pairEx e v
  zobtain ⟨f, hf⟩ := upEx q q
  zhave hap := apSingle q e v f hq hf
  zhave hap' : fml% ∀ x, ∀ w, Ap⟨f, x, w⟩ ↔ Emp⟨x⟩ ∧ w = v
  · zintro x w; zsplit
    · zintro k
      zobtain ⟨e1, e2⟩ := hap x w k
      zsplit
      · zrw ← e1 using fml%[z] Emp⟨z⟩
        zexact he
      · zexact e2
    · zintro k
      zobtain ⟨hx, e2⟩ := k
      zapply hap x w; zsplit
      · zexact empUniq x e hx he
      · zexact e2
  zexists o; zsplit
  · zexact ho
  zexists f; zsplit
  · zunfold Fn_def; zsplit
    · zintro p hp
      zhave e1 : fml% p = q
      · zcases upCases q q f p hf hp with k k <;> zexact k
      zexists e; zsplit
      · zunfold One_def at ho; zapply ho e; zexact he
      · zexists v
        zrw ← e1 using fml%[z] Pair⟨z, e, v⟩
        zexact hq
    · zintro x hx
      zexists v; zsplit
      · zapply hap' x v; zsplit
        · zunfold One_def at ho; zexact ho x hx
        · zrfl
      · zintro w k
        zobtain ⟨_, k'⟩ := hap' x w k
        zexact k'
  · zexact hap')

/-- From `NT⟨y⟩`, its branching. -/
def ntK : Thm Γ (fml% ∀ y, NT⟨y⟩ → ∃ K, KN⟨K⟩ ∧ Wt⟨y, K⟩) := .lem "nt.K" (by
  zintro y h
  zunfold NT_def at h
  zexact h)

/-- `0 ∈ ⟦ℕ⟧`. -/
def ztIn : Thm Γ (fml% ∀ y, NT⟨y⟩ → ∀ z, ZT⟨z⟩ → z ∈ y) := .lem "zt.in" (by
  zintro y hy z hz
  zobtain ⟨K, hK, hyK⟩ := ntK y hy
  zunfold ZT_def at hz
  zobtain ⟨e, he, hs⟩ := hz
  zhave hcl := wClosed K y hyK
  zunfold Closed_def at hcl
  zhave hap : fml% Ap⟨K, e, e⟩
  · zapply knAp K hK e e; zsplit
    · zleft; zexact he
    · zrfl
  zexact hcl e e hap e (fnEmp e y he) z hs)

/-- `0` exists. -/
def ztEx : Thm Γ (fml% ∃ z, ZT⟨z⟩) := .lem "zt.ex" (by
  zobtain ⟨y, hy⟩ := ntEx
  zobtain ⟨K, hK, hyK⟩ := ntK y hy
  zobtain ⟨e, he⟩ := empEx
  zhave hap : fml% Ap⟨K, e, e⟩
  · zapply knAp K hK e e; zsplit
    · zleft; zexact he
    · zrfl
  zobtain ⟨z, hz⟩ := supEx K y hyK e e hap e (fnEmp e y he)
  zexists z
  zunfold ZT_def
  zexists e; zsplit
  · zexact he
  · zexact hz)

/-- `0` is unique. -/
def ztUniq : Thm Γ (fml% ∀ z, ∀ z', ZT⟨z⟩ → ZT⟨z'⟩ → z' = z) := .lem "zt.uniq" (by
  zintro z z' h h'
  zunfold ZT_def at h
  zunfold ZT_def at h'
  zobtain ⟨e, he, hs⟩ := h
  zobtain ⟨e', he', hs'⟩ := h'
  zhave ee := empUniq e' e he' he
  zhave hs2 : fml% Sup⟨z', e, e⟩
  · zrw ee using fml%[v] Sup⟨z', v, v⟩
    zexact hs'
  zexact supUniq z z' e e hs hs2)

/-- The successor tree is unique. -/
def stUniq : Thm Γ (fml% ∀ s, ∀ s', ∀ v, ST⟨s, v⟩ → ST⟨s', v⟩ → s' = s) := .lem "st.uniq" (by
  zintro s s' v h h'
  zunfold ST_def at h
  zunfold ST_def at h'
  zobtain ⟨o, ho, f, hf, hfv, hs⟩ := h
  zobtain ⟨o', ho', f', hf', hfv', hs'⟩ := h'
  zhave eo := oneUniq o' o ho' ho
  zhave hf2 : fml% Fn⟨f', o⟩
  · zrw eo using fml%[w] Fn⟨f', w⟩
    zexact hf'
  zhave ef : fml% f' = f
  · zapply fnExt f' f o hf2 hf
    zintro b w hb
    zhave hbo := apDom f' o b w hf2 hb
    zunfold One_def at ho
    zhave hbe := ho b hbo
    zhave e1 := apUniq f' o b w v hf2 hb (hfv' b hbe)
    zrw e1 using fml%[z] Ap⟨f, b, z⟩
    zexact hfv b hbe
  zhave hs2 : fml% Sup⟨s', o, f⟩
  · zrw eo using fml%[w] Sup⟨s', w, f⟩
    zrw ef using fml%[w] Sup⟨s', o', w⟩
    zexact hs'
  zexact supUniq s s' o f hs hs2)

/-- From `ST⟨s, v⟩` with `v ∈ y`: the function `{⟨∅, v⟩}` is into `y`. -/
def stFnTo : Thm Γ (fml% ∀ y, ∀ v ∈ y, ∀ o, ∀ f, Fn⟨f, o⟩ → One⟨o⟩ → (∀ e, Emp⟨e⟩ → Ap⟨f, e, v⟩) →
    FnTo⟨f, o, y⟩) := .lem "st.fnTo" (by
  zintro y v hv o f hf ho hfv
  zunfold FnTo_def; zsplit
  · zexact hf
  · zintro b t hbt
    zhave hbo := apDom f o b t hf hbt
    zunfold One_def at ho
    zhave hbe := ho b hbo
    zhave e1 := apUniq f o b t v hf hbt (hfv b hbe)
    zrw e1 using fml%[w] w ∈ y
    zexact hv)

/-- `succ v ∈ ⟦ℕ⟧` for `v ∈ ⟦ℕ⟧`. -/
def stIn : Thm Γ (fml% ∀ y, NT⟨y⟩ → ∀ v ∈ y, ∀ s, ST⟨s, v⟩ → s ∈ y) := .lem "st.in" (by
  zintro y hy v hv s hs
  zobtain ⟨K, hK, hyK⟩ := ntK y hy
  zunfold ST_def at hs
  zobtain ⟨o, ho, f, hf, hfv, hs'⟩ := hs
  zhave hcl := wClosed K y hyK
  zunfold Closed_def at hcl
  zhave hap : fml% Ap⟨K, o, o⟩
  · zapply knAp K hK o o; zsplit
    · zright; zexact ho
    · zrfl
  zexact hcl o o hap f (stFnTo y v hv o f hf ho hfv) s hs')

/-- `succ v` exists for `v ∈ ⟦ℕ⟧`. -/
def stEx : Thm Γ (fml% ∀ y, NT⟨y⟩ → ∀ v ∈ y, ∃ s, ST⟨s, v⟩) := .lem "st.ex" (by
  zintro y hy v hv
  zobtain ⟨K, hK, hyK⟩ := ntK y hy
  zobtain ⟨o, ho, f, hf, hap⟩ := fnOne v
  zhave hfv : fml% ∀ e, Emp⟨e⟩ → Ap⟨f, e, v⟩
  · zintro e he
    zapply hap e v; zsplit
    · zexact he
    · zrfl
  zhave hap : fml% Ap⟨K, o, o⟩
  · zapply knAp K hK o o; zsplit
    · zright; zexact ho
    · zrfl
  zobtain ⟨s, hs⟩ := supEx K y hyK o o hap f (stFnTo y v hv o f hf ho hfv)
  zexists s
  zunfold ST_def
  zexists o; zsplit
  · zexact ho
  · zexists f; zsplit
    · zexact hf
    · zsplit
      · zexact hfv
      · zexact hs)

/-- `succ` is injective on `⟦ℕ⟧`, and `0` is not a successor. -/
def stInj : Thm Γ (fml% ∀ y, NT⟨y⟩ → ∀ v ∈ y, ∀ v' ∈ y, ∀ s, ST⟨s, v⟩ → ST⟨s, v'⟩ → v' = v) :=
  .lem "st.inj" (by
  zintro y hy v hv v' hv' s hs hs'
  zobtain ⟨K, hK, hyK⟩ := ntK y hy
  zunfold ST_def at hs
  zunfold ST_def at hs'
  zobtain ⟨o, ho, f, hf, hfv, hsup⟩ := hs
  zobtain ⟨o', ho', f', hf', hfv', hsup'⟩ := hs'
  zobtain ⟨_, ef⟩ := supInj K y hyK s o o f o' o' f' (stFnTo y v hv o f hf ho hfv) hsup
    (stFnTo y v' hv' o' f' hf' ho' hfv') hsup'
  zobtain ⟨e, he⟩ := empEx
  zhave h1 := hfv' e he
  zhave h2 : fml% Ap⟨f, e, v'⟩
  · zrw ← ef using fml%[w] Ap⟨w, e, v'⟩
    zexact h1
  zexact apUniq f o e v v' hf (hfv e he) h2)

def ztNotSt : Thm Γ (fml% ∀ y, NT⟨y⟩ → ∀ v ∈ y, ∀ z, ZT⟨z⟩ → ST⟨z, v⟩ → ⊥) := .lem "zt.notSt" (by
  zintro y hy v hv z hz hs
  zobtain ⟨K, hK, hyK⟩ := ntK y hy
  zunfold ZT_def at hz
  zunfold ST_def at hs
  zobtain ⟨e, he, hsup⟩ := hz
  zobtain ⟨o, ho, f, hf, hfv, hsup'⟩ := hs
  zobtain ⟨eo, _⟩ := supInj K y hyK z e e e o o f (fnEmp e y he) hsup
    (stFnTo y v hv o f hf ho hfv) hsup'
  zhave ho2 : fml% One⟨e⟩
  · zrw ← eo using fml%[w] One⟨w⟩
    zexact ho
  zexact empNotOne e he ho2)

/-- **Induction on `⟦ℕ⟧`**, for a formula `φ`. -/
def ntInd (φ : Fml) : Thm Γ (fml% ∀ y, NT⟨y⟩ → (∀ z, ZT⟨z⟩ → {φ}⟨z⟩) →
    (∀ v ∈ y, {φ}⟨v⟩ → ∀ s, ST⟨s, v⟩ → {φ}⟨s⟩) → ∀ w ∈ y, {φ}⟨w⟩) := .lem "nt.ind" (by
  zintro y hy h0 hs
  zobtain ⟨K, hK, hyK⟩ := ntK y hy
  zapply wInd φ K y hyK
  zintro a d had f hf hih s hsup
  zobtain ⟨ha, ed⟩ := knAp K hK a d had
  zunfold FnTo_def at hf
  zobtain ⟨hfn, hfy⟩ := hf
  zhave hfn2 : fml% Fn⟨f, a⟩
  · zrw ed using fml%[w] Fn⟨f, w⟩
    zexact hfn
  zcases ha with ha ha
  · zapply h0 s
    zunfold ZT_def
    zexists a; zsplit
    · zexact ha
    · zhave hfe : fml% Emp⟨f⟩
      · zunfold Fn_def at hfn2
        zobtain ⟨h1, _⟩ := hfn2
        zunfold Emp_def
        zintro p hp
        zobtain ⟨x, hx, _⟩ := h1 p hp
        zunfold Emp_def at ha
        zexact ha x hx
      zhave ef := empUniq f a hfe ha
      zrw ef using fml%[w] Sup⟨s, a, w⟩
      zexact hsup
  · zobtain ⟨e, he⟩ := empEx
    zhave hea : fml% e ∈ a
    · zunfold One_def at ha; zapply ha e; zexact he
    zhave hfn3 := hfn2
    zunfold Fn_def at hfn3
    zobtain ⟨_, h2⟩ := hfn3
    zobtain ⟨t, ht, _⟩ := h2 e hea
    zhave hty := hfy e t ht
    zapply hs t hty (hih e t ht) s
    zunfold ST_def
    zexists a; zsplit
    · zexact ha
    · zexists f; zsplit
      · zexact hfn2
      · zsplit
        · zintro e' he'
          zhave ee := empUniq e' e he' he
          zrw ← ee using fml%[w] Ap⟨f, w, t⟩
          zexact ht
        · zexact hsup)

/-! ### The isomorphism between `⟦ℕ⟧` and `ω` -/

/-- The step `v' = succ v` of the relation. -/
def STG : Fml := fml%[v, v', p] ST⟨v', v⟩
/-- `R⟨w, m, o⟩`: `m ∈ o` and `w = succ^m(0)`, by recursion on `ω` (`Iter`). -/
def RN : Fml := fml%[w, m, o] m ∈ o ∧ ∃ z, ZT⟨z⟩ ∧ {Iter STG}⟨w, z, m, z⟩

/-- An element of `ω` is `∅` or a successor in `ω`. -/
def omegaCases : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ n ∈ o, Emp⟨n⟩ ∨ ∃ k ∈ o, Suc⟨n, k⟩) :=
  .lem "omega.cases" (by
  zintro o ho
  zapply omegaInd (fml%[n] Emp⟨n⟩ ∨ ∃ k ∈ o, Suc⟨n, k⟩) o ho
  · zintro e he; zleft; zexact he
  · zintro n hn _ m hm
    zright; zexists n; zsplit
    · zexact hn
    · zexact hm)

def stgUniq : Thm Γ (fml% ∀ p, ∀ v, ∀ v', ∀ v'', {STG}⟨v, v', p⟩ → {STG}⟨v, v'', p⟩ → v'' = v') :=
  .lem "stg.uniq" (by
  zintro p v v' v'' h h'
  zunfold STG at h
  zunfold STG at h'
  zexact stUniq v' v'' v h h')

/-- `R(0, ∅)`. -/
def rnZero : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ z, ZT⟨z⟩ → ∀ e, Emp⟨e⟩ → {RN}⟨z, e, o⟩) :=
  .lem "rn.zero" (by
  zintro o ho z hz e he
  zunfold RN; zsplit
  · zexact omegaEmp o ho e he
  · zexists z; zsplit
    · zexact hz
    · zexact iterZero STG e z z he)

/-- `R(w, m) → R(succ w, m + 1)`. -/
def rnSucc : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ w, ∀ m, {RN}⟨w, m, o⟩ → ∀ s, ST⟨s, w⟩ → ∀ m',
    Suc⟨m', m⟩ → {RN}⟨s, m', o⟩) := .lem "rn.succ" (by
  zintro o ho w m h s hs m' hm'
  zunfold RN at h
  zobtain ⟨hm, z, hz, hI⟩ := h
  zunfold RN; zsplit
  · zexact omegaSuc o ho m hm m' hm'
  · zexists z; zsplit
    · zexact hz
    · zhave hG : fml% {STG}⟨w, s, z⟩
      · zunfold STG; zexact hs
      zexact iterSucc STG o ho m hm z z w s m' hI hG hm')

/-- `R` is functional. -/
def rnUniq : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ w, ∀ w', ∀ m, {RN}⟨w, m, o⟩ → {RN}⟨w', m, o⟩ →
    w' = w) := .lem "rn.uniq" (by
  zintro o ho w w' m h h'
  zunfold RN at h
  zunfold RN at h'
  zobtain ⟨hm, z, hz, hI⟩ := h
  zobtain ⟨_, z', hz', hI'⟩ := h'
  zhave ez := ztUniq z z' hz hz'
  zhave hI2 : fml% {Iter STG}⟨w', z, m, z⟩
  · zrw ez using fml%[v] {Iter STG}⟨w', v, m, v⟩
    zexact hI'
  zexact iterUniq STG o ho z (stgUniq z) m hm z w w' hI hI2)

/-- `R` is total on `ω`. -/
def rnTot : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ y, NT⟨y⟩ → ∀ m ∈ o, ∃ w ∈ y, {RN}⟨w, m, o⟩) :=
  .lem "rn.tot" (by
  zintro o ho y hy m hm
  zobtain ⟨z, hz⟩ := ztEx
  zhave hW : fml% ∀ v ∈ y, ∃ v' ∈ y, {STG}⟨v, v', z⟩
  · zintro v hv
    zobtain ⟨s, hs⟩ := stEx y hy v hv
    zexists s; zsplit
    · zexact stIn y hy v hv s hs
    · zunfold STG; zexact hs
  zobtain ⟨w, hw, hI⟩ := iterEx STG o ho z y hW z (ztIn y hy z hz) m hm
  zexists w; zsplit
  · zexact hw
  · zunfold RN; zsplit
    · zexact hm
    · zexists z; zsplit
      · zexact hz
      · zexact hI)

/-- `R` is into `⟦ℕ⟧`. -/
def rnIn : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ y, NT⟨y⟩ → ∀ w, ∀ m, {RN}⟨w, m, o⟩ → w ∈ y) :=
  .lem "rn.in" (by
  zintro o ho y hy w m h
  zhave h2 := h
  zunfold RN at h2
  zobtain ⟨hm, _⟩ := h2
  zobtain ⟨w', hw', h'⟩ := rnTot o ho y hy m hm
  zhave e := rnUniq o ho w' w m h' h
  zrw ← e using fml%[v] v ∈ y
  zexact hw')

/-- `R(w, k + 1)` gives `w = succ v` with `R(v, k)`. -/
def rnSuccInv : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ y, NT⟨y⟩ → ∀ k ∈ o, ∀ m, Suc⟨m, k⟩ → ∀ w,
    {RN}⟨w, m, o⟩ → ∃ v, {RN}⟨v, k, o⟩ ∧ ST⟨w, v⟩) := .lem "rn.succInv" (by
  zintro o ho y hy k hk m hm w h
  zobtain ⟨v, hv, hR⟩ := rnTot o ho y hy k hk
  zobtain ⟨s, hs⟩ := stEx y hy v hv
  zhave h2 := rnSucc o ho v k hR s hs m hm
  zhave e := rnUniq o ho s w m h2 h
  zexists v; zsplit
  · zexact hR
  · zrw ← e using fml%[x] ST⟨x, v⟩
    zexact hs)

/-- `R(w, m)` with `w = 0` is `m = ∅`. -/
def rnZT : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ y, NT⟨y⟩ → ∀ z, ZT⟨z⟩ → ∀ m, {RN}⟨z, m, o⟩ ↔ Emp⟨m⟩) :=
  .lem "rn.zt" (by
  zintro o ho y hy z hz m
  zsplit
  · zintro h
    zhave h2 := h
    zunfold RN at h2
    zobtain ⟨hm, _⟩ := h2
    zcases omegaCases o ho m hm with k k
    · zexact k
    · zobtain ⟨n, hn, hmn⟩ := k
      zobtain ⟨v, hv, hzv⟩ := rnSuccInv o ho y hy n hn m hmn z h
      zexfalso
      zexact ztNotSt y hy v (rnIn o ho y hy v n hv) z hz hzv
  · zintro h
    zexact rnZero o ho z hz m h)

/-- `R(succ v, m')` is `m' = m + 1` with `R(v, m)`. -/
def rnST : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ y, NT⟨y⟩ → ∀ v ∈ y, ∀ s, ST⟨s, v⟩ → ∀ m',
    {RN}⟨s, m', o⟩ ↔ ∃ m, {RN}⟨v, m, o⟩ ∧ Suc⟨m', m⟩) := .lem "rn.st" (by
  zintro o ho y hy v hv s hs m'
  zsplit
  · zintro h
    zhave h2 := h
    zunfold RN at h2
    zobtain ⟨hm, _⟩ := h2
    zcases omegaCases o ho m' hm with k k
    · zexfalso
      zobtain ⟨z, hz⟩ := ztEx
      zhave hz' := rnZero o ho z hz m' k
      zhave e := rnUniq o ho z s m' hz' h
      zhave hz2 : fml% ZT⟨s⟩
      · zrw ← e using fml%[x] ZT⟨x⟩
        zexact hz
      zexact ztNotSt y hy v hv s hz2 hs
    · zobtain ⟨n, hn, hmn⟩ := k
      zobtain ⟨v', hv', hsv'⟩ := rnSuccInv o ho y hy n hn m' hmn s h
      zhave e := stInj y hy v hv v' (rnIn o ho y hy v' n hv') s hs hsv'
      zexists n; zsplit
      · zrw e using fml%[x] {RN}⟨x, n, o⟩
        zexact hv'
      · zexact hmn
  · zintro h
    zobtain ⟨m, hR, hm⟩ := h
    zexact rnSucc o ho v m hR s hs m' hm)

/-- `R` is injective. -/
def rnInj : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ y, NT⟨y⟩ → ∀ m ∈ o, ∀ m', ∀ w, {RN}⟨w, m, o⟩ →
    {RN}⟨w, m', o⟩ → m' = m) := .lem "rn.inj" (by
  zintro o ho y hy
  zapply omegaInd (fml%[m] ∀ m', ∀ w, {RN}⟨w, m, o⟩ → {RN}⟨w, m', o⟩ → m' = m) o ho
  · zintro e he m' w h h'
    zobtain ⟨z, hz⟩ := ztEx
    zhave hz' := rnZero o ho z hz e he
    zhave ew := rnUniq o ho z w e hz' h
    zhave hzw : fml% {RN}⟨z, m', o⟩
    · zrw ew using fml%[x] {RN}⟨x, m', o⟩
      zexact h'
    zhave k := rnZT o ho y hy z hz m' hzw
    zexact empUniq m' e k he
  · zintro n hn ih m hm m' w h h'
    zobtain ⟨v, hv, hwv⟩ := rnSuccInv o ho y hy n hn m hm w h
    zhave hvy := rnIn o ho y hy v n hv
    zhave k := rnST o ho y hy v hvy w hwv m' h'
    zobtain ⟨n', hv', hm'⟩ := k
    zhave en := ih n' v hv hv'
    zhave hm2 : fml% Suc⟨m', n⟩
    · zrw en using fml%[x] Suc⟨m', x⟩
      zexact hm'
    zexact sucUniq m' m n hm2 hm)

/-- `R` is onto `⟦ℕ⟧`. -/
def rnSurj : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ y, NT⟨y⟩ → ∀ w ∈ y, ∃ m, {RN}⟨w, m, o⟩) :=
  .lem "rn.surj" (by
  zintro o ho y hy
  zapply ntInd (fml%[w] ∃ m, {RN}⟨w, m, o⟩) y hy
  · zintro z hz
    zobtain ⟨e, he⟩ := empEx
    zexists e
    zexact rnZero o ho z hz e he
  · zintro v _ ih s hs
    zobtain ⟨m, hm⟩ := ih
    zobtain ⟨m', hm'⟩ := sucEx m
    zexists m'
    zexact rnSucc o ho v m hm s hs m' hm')

end TTinZFC.Lib

namespace TTinZFC.Bridge
open Fml Tac Lib Cat CwF ModelExamples

/-- The interpretations of a derivation in `sets`, over every interpretation of its context. -/
abbrev sg {Γ : List Raw} {j : J} (d : Der Γ j) : SoundG setsModel Γ j := sound setsModel d

/-- `⟦Γ⟧` defines one set. -/
def defOf {Γ : List Raw} (c : (ctxI setsModel Γ).1) : Def (ctx Γ) :=
  defCast (ctx_fml Γ c).1 (ob setsModel c).ex

/-- `⟦A⟧` is a function on `⟦Γ⟧`. -/
def funOf {Γ : List Raw} {A : Raw} (d : Der Γ (.ty A)) : Fun (ctx Γ) (den A) := proof d

/-- **Weakening of a type**: on `⟦Γ.A⟧`, `⟦B.wk⟧ = ⟦B⟧ ∘ p`. -/
def wkTy {Γ : List Raw} {A B : Raw} (dA : Der Γ (.ty A)) (dB : Der Γ (.ty B)) :
    FEq (extF (ctx Γ) (den A)) (den B.wk) (compF (den B) pF) :=
  let c := (sg dA).1
  let xA : (ITy setsModel A (ob setsModel c) (en setsModel c)).Carrier := (sg dA).2 c
  let A' := (ITy setsModel A (ob setsModel c) (en setsModel c)).ty xA
  let xB : (ITy setsModel B (ob setsModel c) (en setsModel c)).Carrier := (sg dB).2 c
  let r := (renameI setsModel (CwF.sets.p A') Nat.succ (Renames.wk (en setsModel c) A') B).2 xB
  have hc := ctx_fml Γ c
  feqCast (cong₂ extF hc.1 ((fml_interp A hc.2).2 xA))
    ((fml_interp (B.ren Nat.succ) (hc.2.ext A')).2 r.1)
    (congrArg (fun φ => compF φ pF) ((fml_interp B hc.2).2 xB)) r.2

/-- **A closed term does not depend on the point**: on `⟦Γ⟧`, `⟦t⟧ = ⟦t⟧ ∘ !`, with `!(x) = ∅`. -/
def closedTm {Γ : List Raw} {t T : Raw} (dt : Der [] (.tm t T)) (c : (ctxI setsModel Γ).1) :
    FEq (ctx Γ) (den t) (compF (den t) (fml%[x, y, u] Emp⟨y⟩)) :=
  let c0 := (sg dt).1
  let xt := ((sg dt).2 c0).1
  let R : Renames (M := CwF.sets) (Cat.bang (ob setsModel c)) (fun i => i) (en setsModel c0)
      (en setsModel c) := fun _ h => absurd h (Nat.not_lt_zero _)
  let r := (renameI setsModel (Cat.bang (ob setsModel c)) (fun i => i) R t).1 xt
  have hc := ctx_fml Γ c
  feqCast hc.1 (((fml_interp (t.ren fun i => i) hc.2).1 r.1).trans (by rw [Raw.ren_idR]))
    (congrArg (fun φ => compF φ (fml%[x, y, u] Emp⟨y⟩)) ((fml_interp t (ctx_fml [] c0).2).1 xt))
    (r.2.2 : FEq _ ((ITm setsModel (t.ren fun i => i) _ _).tm r.1).fml _)

/-- The formula of `ℕ = W b:2. ite b 1 0`. -/
abbrev NF : Fml := wF BoolF (IteF qF OneF EmpF)
theorem den_N : den N = NF := rfl

/-- **`⟦ℕ⟧` is the set of trees of `{⟨∅, ∅⟩, ⟨1, 1⟩}`**, at every point. -/
def natAt : Thm [] (fml% ∀ u, ∀ x, ∀ y, {NF}⟨x, y, u⟩ → NT⟨y⟩) := .lem "nat.at" (by
  zintro u x y hy
  zunfold wF at hy
  zobtain ⟨K, hK, hW⟩ := hy
  zunfold WOp at hW
  zunfold NT_def
  zexists K; zsplit
  · zunfold KN_def
    zunfold lamF at hK
    zintro p; zsplit
    · zintro hp
      zobtain ⟨a, ha, c, hc, b, hb, hpab⟩ := hK p hp
      zunfold InT BoolF at ha
      zobtain ⟨s, hs, has⟩ := ha
      zunfold Two_def at hs
      zunfold IteF qF OneF EmpF at hb
      zobtain ⟨v, hv, hb'⟩ := hb
      zhave ev := sndPair c x a hc v hv
      zexists a; zsplit
      · zexact hs a has
      · zcases hb' with k k
        · zobtain ⟨hov, hob⟩ := k
          zhave hoa : fml% One⟨a⟩
          · zrw ev using fml%[w] One⟨w⟩
            zexact hov
          zhave e := oneUniq b a hob hoa
          zrw e using fml%[w] Pair⟨p, a, w⟩
          zexact hpab
        · zobtain ⟨hnov, heb⟩ := k
          zhave hea : fml% Emp⟨a⟩
          · zcases hs a has with k2 k2
            · zexact k2
            · zexfalso; zapply hnov
              zrw ← ev using fml%[w] One⟨w⟩
              zexact k2
          zhave e := empUniq b a heb hea
          zrw e using fml%[w] Pair⟨p, a, w⟩
          zexact hpab
    · zintro hp
      zobtain ⟨b, hb, hpb⟩ := hp
      zobtain ⟨c, hc⟩ := pairEx x b
      zapply hK p
      zexists b; zsplit
      · zunfold InT BoolF
        zobtain ⟨s, hs⟩ := twoEx
        zexists s; zsplit
        · zexact hs
        · zunfold Two_def at hs
          zapply hs b; zexact hb
      · zexists c; zsplit
        · zexact hc
        · zexists b; zsplit
          · zunfold IteF qF OneF EmpF
            zexists b; zsplit
            · zapply sndPair c x b hc b; zrfl
            · zcases hb with k k
              · zright; zsplit
                · zintro k2; zexact empNotOne b k k2
                · zexact k
              · zleft; zsplit
                · zexact k
                · zexact k
          · zexact hpb
  · zexact hW)

/-- The formula of `zero = sup ff (λx. abort x)`. -/
abbrev ZeroF : Fml := supF EmpF (lamF (IteF EmpF OneF EmpF) BotF)
theorem den_zero : den zero = ZeroF := rfl

/-- **`⟦zero⟧ = sup(∅, ∅)`**, at every point. -/
def zeroAt : Thm [] (fml% ∀ u, ∀ x, ∀ w, {ZeroF}⟨x, w, u⟩ → ZT⟨w⟩) := .lem "zero.at" (by
  zintro u x w hw
  zunfold supF at hw
  zobtain ⟨c, hc, hs⟩ := hw
  zunfold pairF EmpF at hc
  zobtain ⟨a0, ha0, g, hg, hc'⟩ := hc
  zunfold SupOp at hs
  zobtain ⟨a1, f1, hc1, hs1⟩ := hs
  zobtain ⟨e1, e2⟩ := pairInj a0 g a1 f1 c hc' hc1
  zhave hge : fml% Emp⟨g⟩
  · zunfold lamF BotF at hg
    zunfold Emp_def
    zintro z hz
    zobtain ⟨a, ha, c1, hc1, b, k, hp⟩ := hg z hz
    zexact k
  zhave eg := empUniq g a0 hge ha0
  zunfold ZT_def
  zexists a0; zsplit
  · zexact ha0
  · zrw eg using fml%[v] Sup⟨w, a0, v⟩
    zrw ← e1 using fml%[v] Sup⟨w, v, g⟩
    zrw ← e2 using fml%[v] Sup⟨w, a1, v⟩
    zexact hs1)

/-- The formula of `ite tt 1 0`. -/
abbrev BrT : Fml := IteF OneF OneF EmpF

/-- The elements of `⟦ite tt 1 0⟧ = 1`. -/
def brTMem : Thm [] (fml% ∀ u, ∀ x, ∀ z, {InT BrT}⟨x, z, u⟩ ↔ Emp⟨z⟩) := .lem "brT.mem" (by
  zintro u x z
  zunfold InT IteF OneF EmpF
  zsplit
  · zintro h
    zobtain ⟨S, ⟨v, hv, k⟩, hz⟩ := h
    zcases k with k k
    · zobtain ⟨_, hS⟩ := k
      zunfold One_def at hS
      zexact hS z hz
    · zobtain ⟨k1, _⟩ := k
      zexfalso; zexact k1 hv
  · zintro h
    zobtain ⟨o, ho⟩ := oneEx
    zexists o; zsplit
    · zexists o; zsplit
      · zexact ho
      · zleft; zsplit
        · zexact ho
        · zexact ho
    · zunfold One_def at ho
      zapply ho z; zexact h)

section
variable {X t t' : Fml}

/-- **`⟦succ t⟧ = sup(1, {⟨∅, ⟦t⟧⟩})`**, for `⟦t.wk⟧ = ⟦t⟧ ∘ p` on `X.(ite tt 1 0)`. -/
def succAt (hX : Def X) (hA : Fun X BrT) (ht : Fun X t) (e : FEq (extF X BrT) t' (compF t pF)) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X}⟨x, u⟩ → ∀ v, {t}⟨x, v, u⟩ → ∀ s,
      {supF OneF (lamF BrT t')}⟨x, s, u⟩ → ST⟨s, v⟩) := .lem "succ.at" (by
  have ht' : Fun (extF X BrT) t' :=
    Fun.congr (FEq.symm e) (comp_fun (p_fun hX hA) (p_into hX hA) ht)
  zhave he := e
  zintro u hu x hx v hv s hs
  zunfold supF at hs
  zobtain ⟨c, hc, hs'⟩ := hs
  zunfold pairF OneF at hc
  zobtain ⟨a0, ha0, g, hg, hc'⟩ := hc
  zunfold SupOp at hs'
  zobtain ⟨a1, f1, hc1, hs1⟩ := hs'
  zobtain ⟨e1, e2⟩ := pairInj a0 g a1 f1 c hc' hc1
  zhave hap : fml% ∀ z, ∀ b, Ap⟨g, z, b⟩ ↔ Emp⟨z⟩ ∧ b = v
  · zintro z b; zsplit
    · zintro k
      zobtain ⟨hz, c2, hc2, hb⟩ := lam_ap BrT t' u x g hg z b k
      zsplit
      · zapply brTMem u x z; zexact hz
      · zhave hc2' := ext_pair hX hA u hu x hx z hz c2 hc2
        zhave hb2 := he u hu c2 hc2' b hb
        zhave hb3 := compP_at t u c2 x z hc2 b hb2
        zexact Fun.uniq ht u hu x hx v hv b hb3
    · zintro k
      zobtain ⟨hz, eb⟩ := k
      zhave hz' : fml% {InT BrT}⟨x, z, u⟩
      · zapply brTMem u x z; zexact hz
      zobtain ⟨c2, hc2⟩ := pairEx x z
      zapply lam_ap BrT t' u x g hg z b; zsplit
      · zexact hz'
      · zexists c2; zsplit
        · zexact hc2
        · zhave hc2' := ext_pair hX hA u hu x hx z hz' c2 hc2
          zapply he u hu c2 hc2' b
          zapply compP_at t u c2 x z hc2 b
          zrw ← eb using fml%[w] {t}⟨x, w, u⟩
          zexact hv
  zhave hA0 : fml% {BrT}⟨x, a0, u⟩
  · zunfold IteF OneF EmpF
    zexists a0; zsplit
    · zexact ha0
    · zleft; zsplit
      · zexact ha0
      · zexact ha0
  zunfold ST_def
  zexists a0; zsplit
  · zexact ha0
  · zexists g; zsplit
    · zexact lam_fn hX hA ht' u hu x hx g hg a0 hA0
    · zsplit
      · zintro e0 he0
        zapply hap e0 v; zsplit
        · zexact he0
        · zrfl
      · zrw ← e1 using fml%[w] Sup⟨s, w, g⟩
        zrw ← e2 using fml%[w] Sup⟨s, a1, w⟩
        zexact hs1)
end

/-! ### From the theorems of judgements -/

section
variable {X t s A G : Fml}

/-- The theorem of `t : A` gives that `t` is a function. -/
def tmFun (h : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In X}⟨γ, u⟩ →
    ∃ y, ({t}⟨γ, y, u⟩ ∧ ∀ y', {t}⟨γ, y', u⟩ → y' = y) ∧ {InT A}⟨γ, y, u⟩)) : Fun X t :=
  .lem "tm.fun" (by
  zintro u hu γ hγ
  zobtain ⟨y, ⟨hy, hyu⟩, _⟩ := h u hu γ hγ
  zexists y; zsplit
  · zexact hy
  · zexact hyu)

/-- The theorem of `t : A` gives that the values of `t` are in `A`. -/
def tmInto (h : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In X}⟨γ, u⟩ →
    ∃ y, ({t}⟨γ, y, u⟩ ∧ ∀ y', {t}⟨γ, y', u⟩ → y' = y) ∧ {InT A}⟨γ, y, u⟩)) : IntoT X t A :=
  .lem "tm.into" (by
  zintro u hu γ hγ y' hy'
  zobtain ⟨y, ⟨_, hyu⟩, hA⟩ := h u hu γ hγ
  zhave e := hyu y' hy'
  zrw ← e using fml%[v] {InT A}⟨γ, v, u⟩
  zexact hA)

/-- The theorem of `t ≡ s : A` gives that a value of `t` is a value of `s`. -/
def eqtmVal (h : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In X}⟨γ, u⟩ →
    ∃ y, ({t}⟨γ, y, u⟩ ∧ ∀ y', {t}⟨γ, y', u⟩ → y' = y) ∧
      ({s}⟨γ, y, u⟩ ∧ ∀ y', {s}⟨γ, y', u⟩ → y' = y) ∧ {InT A}⟨γ, y, u⟩)) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In X}⟨γ, u⟩ → ∀ y, {t}⟨γ, y, u⟩ → {s}⟨γ, y, u⟩) :=
  .lem "eqtm.val" (by
  zintro u hu γ hγ y' hy'
  zobtain ⟨y, ⟨_, hyu⟩, ⟨hs, _⟩, _⟩ := h u hu γ hγ
  zhave e := hyu y' hy'
  zrw ← e using fml%[v] {s}⟨γ, v, u⟩
  zexact hs)

/-- The values of `ℕ` at a point. -/
def natVal (hN : Fun X NF) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X}⟨x, u⟩ → ∀ y, NT⟨y⟩ →
    {NF}⟨x, y, u⟩) := .lem "nat.val" (by
  zintro u hu x hx y hy
  zobtain ⟨y', hy', _⟩ := hN u hu x hx
  zhave e := ntUniq y y' hy (natAt u x y' hy')
  zrw e using fml%[v] {NF}⟨x, v, u⟩
  zexact hy')

/-- The elements of `ℕ` at a point. -/
def natMem (hN : Fun X NF) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X}⟨x, u⟩ → ∀ y, NT⟨y⟩ →
    ∀ a, {InT NF}⟨x, a, u⟩ ↔ a ∈ y) := .lem "nat.mem" (by
  zintro u hu x hx y hy a
  zhave k := val_mem hN u hu x hx y (natVal hN u hu x hx y hy)
  zexact k a)

/-- `y = G(∅)(b)(a)`: the value of a closed function `G : ℕ → ℕ → ℕ`. -/
def App2 (G : Fml) : Fml := fml%[y, a, b, u] ∃ e, Emp⟨e⟩ ∧ ∃ g, {G}⟨e, g, u⟩ ∧ ∃ h, Ap⟨g, b, h⟩ ∧
  Ap⟨h, a, y⟩

/-- The value of `G s t` at a point, for a closed `G`. -/
def app2At (hG : FEq X G (compF G (fml%[x, y, u] Emp⟨y⟩))) (ht : Fun X t) (hs : Fun X s) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X}⟨x, u⟩ → ∀ a, {t}⟨x, a, u⟩ → ∀ b, {s}⟨x, b, u⟩ →
      ∀ y, {appF (appF G s) t}⟨x, y, u⟩ ↔ {App2 G}⟨y, a, b, u⟩) := .lem "app2.at" (by
  zhave hG' := hG
  zintro u hu x hx a ha b hb y
  zunfold appF App2
  zsplit
  · zintro k
    zobtain ⟨h, ⟨g, hg, b', hb', hgb⟩, a', ha', hha⟩ := k
    zhave ea := Fun.uniq ht u hu x hx a ha a' ha'
    zhave eb := Fun.uniq hs u hu x hx b hb b' hb'
    zobtain ⟨e, he, hge⟩ := hG' u hu x hx g hg
    zexists e; zsplit
    · zexact he
    · zexists g; zsplit
      · zexact hge
      · zexists h; zsplit
        · zrw eb using fml%[v] Ap⟨g, v, h⟩
          zexact hgb
        · zrw ea using fml%[v] Ap⟨h, v, y⟩
          zexact hha
  · zintro k
    zobtain ⟨e, he, g, hge, h, hgb, hha⟩ := k
    zexists h; zsplit
    · zexists g; zsplit
      · zapply hG' u hu x hx g
        zexists e; zsplit
        · zexact he
        · zexact hge
      · zexists b; zsplit
        · zexact hb
        · zexact hgb
    · zexists a; zsplit
      · zexact ha
      · zexact hha)
end

/-! ### `+` and `×` -/

/-- `R(w, m)` gives `m ∈ ω`. -/
def rnOmega : Thm [] (fml% ∀ o, ∀ w, ∀ m, {RN}⟨w, m, o⟩ → m ∈ o) := .lem "rn.omega" (by
  zintro o w m h
  zunfold RN at h
  zobtain ⟨k, _⟩ := h
  zexact k)

/-- **`R` is a bijection between `⟦ℕ⟧ = y` and `ω = o`.** -/
def rnIso : Thm [] (fml% ∀ o, Omega⟨o⟩ → ∀ y, NT⟨y⟩ →
    (∀ w, ∀ m, {RN}⟨w, m, o⟩ → w ∈ y ∧ m ∈ o) ∧
    (∀ m ∈ o, ∃ w, {RN}⟨w, m, o⟩) ∧ (∀ w ∈ y, ∃ m, {RN}⟨w, m, o⟩) ∧
    (∀ w, ∀ w', ∀ m, {RN}⟨w, m, o⟩ → {RN}⟨w', m, o⟩ → w' = w) ∧
    (∀ w, ∀ m, ∀ m', {RN}⟨w, m, o⟩ → {RN}⟨w, m', o⟩ → m' = m)) := .lem "rn.iso" (by
  zintro o ho y hy
  zsplit
  · zintro w m h; zsplit
    · zexact rnIn o ho y hy w m h
    · zexact rnOmega o w m h
  · zsplit
    · zintro m hm
      zobtain ⟨w, _, hw⟩ := rnTot o ho y hy m hm
      zexists w; zexact hw
    · zsplit
      · zexact rnSurj o ho y hy
      · zsplit
        · zexact rnUniq o ho
        · zintro w m m' h h'
          zexact rnInj o ho y hy m (rnOmega o w m h) m' w h h')

section
variable {GA GM : Fml}

/-- The statement that the closed function `G` computes `Add` (or `Mul`) through `R`. -/
def Computes (G O : Fml) : Fml := fml% ∀ u, GUf⟨u⟩ → ∀ o, Omega⟨o⟩ → ∀ y, NT⟨y⟩ → ∀ mb ∈ o,
  ∀ b, {RN}⟨b, mb, o⟩ → ∀ a, ∀ ma, {RN}⟨a, ma, o⟩ → ∀ w, {App2 G}⟨w, a, b, u⟩ → ∀ m,
    {O}⟨m, ma, mb⟩ → {RN}⟨w, m, o⟩

/-- **`G` computes `+`**, from `G(∅)(0)(a) = a` and `G(∅)(succ b)(a) = succ (G(∅)(b)(a))`. -/
def addCorrect (hZ : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ z, ZT⟨z⟩ → ∀ w,
      {App2 GA}⟨w, a, z, u⟩ → w = a))
    (hS : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ b ∈ y, ∀ s, ST⟨s, b⟩ → ∀ w,
      {App2 GA}⟨w, a, s, u⟩ → ∃ w', {App2 GA}⟨w', a, b, u⟩ ∧ ST⟨w, w'⟩)) :
    Thm [] (Computes GA (fml%[c, a, b] Add⟨c, a, b⟩)) := .lem "add.correct" (by
  zunfold Computes
  zintro u hu o ho y hy
  zapply omegaInd (fml%[mb] ∀ b, {RN}⟨b, mb, o⟩ → ∀ a, ∀ ma, {RN}⟨a, ma, o⟩ → ∀ w,
    {App2 GA}⟨w, a, b, u⟩ → ∀ m, Add⟨m, ma, mb⟩ → {RN}⟨w, m, o⟩) o ho
  · zintro e he b hb a ma ha w hw m hm
    zobtain ⟨z, hz⟩ := ztEx
    zhave eb := rnUniq o ho z b e (rnZero o ho z hz e he) hb
    zhave hw2 : fml% {App2 GA}⟨w, a, z, u⟩
    · zrw eb using fml%[v] {App2 GA}⟨w, a, v, u⟩
      zexact hw
    zhave ew := hZ u hu y hy a (rnIn o ho y hy a ma ha) z hz w hw2
    zhave em := addUniq o ho e (omegaEmp o ho e he) ma ma m (addZero ma e he) hm
    zrw ← em using fml%[v] {RN}⟨w, v, o⟩
    zrw ← ew using fml%[v] {RN}⟨v, ma, o⟩
    zexact ha
  · zintro n hn ih mb hmb b hb a ma ha w hw m hm
    zobtain ⟨v, hv, hbv⟩ := rnSuccInv o ho y hy n hn mb hmb b hb
    zhave hvy := rnIn o ho y hy v n hv
    zhave hay := rnIn o ho y hy a ma ha
    zobtain ⟨w', hw', hww'⟩ := hS u hu y hy a hay v hvy b hbv w hw
    zhave hma := rnOmega o a ma ha
    zobtain ⟨m', _, hm'⟩ := addTot o ho ma hma n hn
    zhave hR' := ih v hv a ma ha w' hw' m' hm'
    zobtain ⟨m'', hm''⟩ := sucEx m'
    zhave hR := rnSucc o ho w' m' hR' w hww' m'' hm''
    zhave hAdd := addSucc o ho n hn ma m' m'' mb hm' hm'' hmb
    zhave em := addUniq o ho mb (omegaSuc o ho n hn mb hmb) ma m'' m hAdd hm
    zrw ← em using fml%[x] {RN}⟨w, x, o⟩
    zexact hR)

/-- **`G` computes `×`**, from `G(∅)(0)(a) = 0` and `G(∅)(succ b)(a) = G(∅)(b)(a) + a`. -/
def mulCorrect (hA : Thm [] (Computes GA (fml%[c, a, b] Add⟨c, a, b⟩)))
    (hZ : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ z, ZT⟨z⟩ → ∀ w,
      {App2 GM}⟨w, a, z, u⟩ → ZT⟨w⟩))
    (hS : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ b ∈ y, ∀ s, ST⟨s, b⟩ → ∀ w,
      {App2 GM}⟨w, a, s, u⟩ → ∃ w', {App2 GM}⟨w', a, b, u⟩ ∧ {App2 GA}⟨w, w', a, u⟩)) :
    Thm [] (Computes GM (fml%[c, a, b] Mul⟨c, a, b⟩)) := .lem "mul.correct" (by
  zhave hA' := hA
  zunfold Computes at hA'
  zunfold Computes
  zintro u hu o ho y hy
  zapply omegaInd (fml%[mb] ∀ b, {RN}⟨b, mb, o⟩ → ∀ a, ∀ ma, {RN}⟨a, ma, o⟩ → ∀ w,
    {App2 GM}⟨w, a, b, u⟩ → ∀ m, Mul⟨m, ma, mb⟩ → {RN}⟨w, m, o⟩) o ho
  · zintro e he b hb a ma ha w hw m hm
    zobtain ⟨z, hz⟩ := ztEx
    zhave eb := rnUniq o ho z b e (rnZero o ho z hz e he) hb
    zhave hw2 : fml% {App2 GM}⟨w, a, z, u⟩
    · zrw eb using fml%[v] {App2 GM}⟨w, a, v, u⟩
      zexact hw
    zhave hzw := hZ u hu y hy a (rnIn o ho y hy a ma ha) z hz w hw2
    zhave hma := rnOmega o a ma ha
    zhave em := mulUniq o ho ma hma e (omegaEmp o ho e he) e m (mulZero ma e he) hm
    zrw ← em using fml%[v] {RN}⟨w, v, o⟩
    zexact rnZero o ho w hzw e he
  · zintro n hn ih mb hmb b hb a ma ha w hw m hm
    zobtain ⟨v, hv, hbv⟩ := rnSuccInv o ho y hy n hn mb hmb b hb
    zhave hvy := rnIn o ho y hy v n hv
    zhave hay := rnIn o ho y hy a ma ha
    zobtain ⟨w', hw', hww'⟩ := hS u hu y hy a hay v hvy b hbv w hw
    zhave hma := rnOmega o a ma ha
    zobtain ⟨m', hm'o, hm'⟩ := mulTot o ho ma hma n hn
    zhave hR' := ih v hv a ma ha w' hw' m' hm'
    zobtain ⟨m'', _, hAdd⟩ := addTot o ho m' hm'o ma hma
    zhave hR := hA' u hu o ho y hy ma hma a ha w' m' hR' w hww' m'' hAdd
    zhave hMul := mulSucc o ho n hn ma m' m'' mb hm' hAdd hmb
    zhave em := mulUniq o ho ma hma mb (omegaSuc o ho n hn mb hmb) m'' m hMul hm
    zrw ← em using fml%[x] {RN}⟨w, x, o⟩
    zexact hR)
end

/-! ### Invariance and points -/

/-- **Weakening of a term**: on `⟦Γ.A⟧`, `⟦t.wk⟧ = ⟦t⟧ ∘ p`. -/
def wkTm {Γ : List Raw} {A t T : Raw} (dA : Der Γ (.ty A)) (dt : Der Γ (.tm t T)) :
    FEq (extF (ctx Γ) (den A)) (den t.wk) (compF (den t) pF) :=
  let c := (sg dA).1
  let xA : (ITy setsModel A (ob setsModel c) (en setsModel c)).Carrier := (sg dA).2 c
  let A' := (ITy setsModel A (ob setsModel c) (en setsModel c)).ty xA
  let xt := ((sg dt).2 c).1
  let r := (renameI setsModel (CwF.sets.p A') Nat.succ (Renames.wk (en setsModel c) A') t).1 xt
  have hc := ctx_fml Γ c
  feqCast (cong₂ extF hc.1 ((fml_interp A hc.2).2 xA))
    ((fml_interp (t.ren Nat.succ) (hc.2.ext A')).1 r.1)
    (congrArg (fun φ => compF φ pF) ((fml_interp t hc.2).1 xt))
    (r.2.2 : FEq _ ((ITm setsModel (t.ren Nat.succ) _ _).tm r.1).fml _)

/-- `t` is a function on `⟦Γ⟧`, for `Γ ⊢ t : A`. -/
def funTm {Γ : List Raw} {t A : Raw} (d : Der Γ (.tm t A)) : Fun (ctx Γ) (den t) := tmFun (proof d)

/-- The point `∅` of the empty context. -/
def pt0 : Thm [] (fml% ∀ u, ∀ e, Emp⟨e⟩ → {In (ctx [])}⟨e, u⟩) := .lem "pt0" (by
  zintro u e he
  zunfold In ctx
  zobtain ⟨o, ho⟩ := oneEx
  zexists o; zsplit
  · zexact ho
  · zunfold One_def at ho
    zapply ho e; zexact he)

section
variable {X : Fml}

/-- The point `⟨x, a⟩` of `X.ℕ`. -/
def ptN (hX : Def X) (hN : Fun X NF) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X}⟨x, u⟩ → ∀ y,
    NT⟨y⟩ → ∀ a ∈ y, ∀ c, Pair⟨c, x, a⟩ → {In (extF X NF)}⟨c, u⟩) := .lem "ptN" (by
  zintro u hu x hx y hy a ha c hc
  zhave hm : fml% {InT NF}⟨x, a, u⟩
  · zapply natMem hN u hu x hx y hy a; zexact ha
  zexact ext_pair hX hN u hu x hx a hm c hc)
end

/-- `var 0` at `⟨x, a⟩` is `a`. -/
def var0At : Thm [] (fml% ∀ u, ∀ c, ∀ x, ∀ a, Pair⟨c, x, a⟩ → ∀ v, {varF 0}⟨c, v, u⟩ ↔ v = a) :=
  .lem "var0.at" (by
  zintro u c x a hc v
  zunfold varF qF
  zexact sndPair c x a hc v)

/-- `var 1` at `⟨⟨x₀, a⟩, b⟩` is `a`. -/
def var1At : Thm [] (fml% ∀ u, ∀ c, ∀ x, ∀ b, Pair⟨c, x, b⟩ → ∀ x₀, ∀ a, Pair⟨x, x₀, a⟩ → ∀ v,
    {varF 1}⟨c, v, u⟩ ↔ v = a) := .lem "var1.at" (by
  zintro u c x b hc x₀ a hx v
  zunfold varF
  zsplit
  · zintro k
    zhave k2 := compP_at qF u c x b hc v k
    zapply sndPair x x₀ a hx v; zexact k2
  · zintro k
    zapply compP_at qF u c x b hc v
    zapply sndPair x x₀ a hx v; zexact k)

/-! ### `+` and `×` at points of `⟦ℕ⟧` and `⟦ℕ, ℕ⟧` -/

section
open Raw Arithmetic

def v0N : Der [N] (.tm (var 0) N) := varN 1 0 (by decide)
def v0NN : Der [N, N] (.tm (var 0) N) := varN 2 0 (by decide)
def v1NN : Der [N, N] (.tm (var 1) N) := varN 2 1 (by decide)
def zeroN : Der [N] (.tm zero N) := liftC rfl dZero (cN 1)
def brNN : Der [N, N] (.ty Brt) := liftC rfl brT (cN 2)
def succ0NN : Der [N, N] (.tm (succ (var 0)) N) := succG (cN 2) v0NN

/-- The point `⟨⟨∅, a⟩, b⟩` of `⟦ℕ, ℕ⟧`, and the values of the variables there. -/
def pt2 (_ : Unit) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ b ∈ y, ∃ γ,
    {In (ctx [N, N])}⟨γ, u⟩ ∧ {den (var 1)}⟨γ, a, u⟩ ∧ {den (var 0)}⟨γ, b, u⟩) :=
  have hp1 : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [])}⟨x, u⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ c,
      Pair⟨c, x, a⟩ → {In (ctx [N])}⟨c, u⟩) := ptN (defOf (sg N_ty).1) (funOf N_ty)
  have hp2 : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [N])}⟨x, u⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ c,
      Pair⟨c, x, a⟩ → {In (ctx [N, N])}⟨c, u⟩) := ptN (defOf (sg v0N).1) (funOf (natG (cN 1)))
  have h0 : Thm [] (fml% ∀ u, ∀ c, ∀ x, ∀ a, Pair⟨c, x, a⟩ → ∀ v, {den (var 0)}⟨c, v, u⟩ ↔
      v = a) := var0At
  have h1 : Thm [] (fml% ∀ u, ∀ c, ∀ x, ∀ b, Pair⟨c, x, b⟩ → ∀ x₀, ∀ a, Pair⟨x, x₀, a⟩ → ∀ v,
      {den (var 1)}⟨c, v, u⟩ ↔ v = a) := var1At
  .lem "pt2" (by
  zintro u hu y hy a ha b hb
  zobtain ⟨e, he⟩ := empEx
  zobtain ⟨γ1, hγ1⟩ := pairEx e a
  zobtain ⟨γ, hγ⟩ := pairEx γ1 b
  zhave m1 := hp1 u hu e (pt0 u e he) y hy a ha γ1 hγ1
  zexists γ; zsplit
  · zexact hp2 u hu γ1 m1 y hy b hb γ hγ
  · zsplit
    · zapply h1 u γ γ1 b hγ e a hγ1 a; zrfl
    · zapply h0 u γ γ1 b hγ b; zrfl)

/-- `G(∅)(0)(a) = a` for `G = addR`: `plus_zero` at `⟨∅, a⟩`. -/
def addZ (_ : Unit) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ z, ZT⟨z⟩ → ∀ w,
    {App2 (den addR)}⟨w, a, z, u⟩ → w = a) :=
  have hp1 : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [])}⟨x, u⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ c,
      Pair⟨c, x, a⟩ → {In (ctx [N])}⟨c, u⟩) := ptN (defOf (sg N_ty).1) (funOf N_ty)
  have h0 : Thm [] (fml% ∀ u, ∀ c, ∀ x, ∀ a, Pair⟨c, x, a⟩ → ∀ v, {den (var 0)}⟨c, v, u⟩ ↔
      v = a) := var0At
  have hz : Fun (ctx [N]) (den zero) := funTm zeroN
  have hz0 : Thm [] (fml% ∀ u, ∀ x, ∀ w, {den zero}⟨x, w, u⟩ → ZT⟨w⟩) := zeroAt
  have happ : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [N])}⟨x, u⟩ → ∀ a,
      {den (var 0)}⟨x, a, u⟩ → ∀ b, {den zero}⟨x, b, u⟩ →
      ∀ y, {den (plus (var 0) zero)}⟨x, y, u⟩ ↔ {App2 (den addR)}⟨y, a, b, u⟩) :=
    app2At (closedTm addF.dR (sg v0N).1) (funTm v0N) hz
  have heq : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In (ctx [N])}⟨γ, u⟩ → ∀ y,
      {den (plus (var 0) zero)}⟨γ, y, u⟩ → {den (var 0)}⟨γ, y, u⟩) :=
    eqtmVal (proof (plus_zero (cN 1) v0N))
  .lem "add.Z" (by
  zintro u hu y hy a ha z hz' w hw
  zobtain ⟨e, he⟩ := empEx
  zobtain ⟨γ, hγ⟩ := pairEx e a
  zhave hγX := hp1 u hu e (pt0 u e he) y hy a ha γ hγ
  zobtain ⟨z', hz'γ, _⟩ := hz u hu γ hγX
  zhave ez := ztUniq z z' hz' (hz0 u γ z' hz'γ)
  zhave hzγ : fml% {den zero}⟨γ, z, u⟩
  · zrw ez using fml%[v] {den zero}⟨γ, v, u⟩
    zexact hz'γ
  zhave hvγ : fml% {den (var 0)}⟨γ, a, u⟩
  · zapply h0 u γ e a hγ a; zrfl
  zhave hl : fml% {den (plus (var 0) zero)}⟨γ, w, u⟩
  · zapply happ u hu γ hγX a hvγ z hzγ w; zexact hw
  zhave hr := heq u hu γ hγX w hl
  zapply h0 u γ e a hγ w; zexact hr)

/-- `G(∅)(0)(a) = 0` for `G = mulR`: `times_zero` at `⟨∅, a⟩`. -/
def mulZ (_ : Unit) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ z, ZT⟨z⟩ → ∀ w,
    {App2 (den mulR)}⟨w, a, z, u⟩ → ZT⟨w⟩) :=
  have hp1 : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [])}⟨x, u⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ c,
      Pair⟨c, x, a⟩ → {In (ctx [N])}⟨c, u⟩) := ptN (defOf (sg N_ty).1) (funOf N_ty)
  have h0 : Thm [] (fml% ∀ u, ∀ c, ∀ x, ∀ a, Pair⟨c, x, a⟩ → ∀ v, {den (var 0)}⟨c, v, u⟩ ↔
      v = a) := var0At
  have hz : Fun (ctx [N]) (den zero) := funTm zeroN
  have hz0 : Thm [] (fml% ∀ u, ∀ x, ∀ w, {den zero}⟨x, w, u⟩ → ZT⟨w⟩) := zeroAt
  have happ : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [N])}⟨x, u⟩ → ∀ a,
      {den (var 0)}⟨x, a, u⟩ → ∀ b, {den zero}⟨x, b, u⟩ →
      ∀ y, {den (times (var 0) zero)}⟨x, y, u⟩ ↔ {App2 (den mulR)}⟨y, a, b, u⟩) :=
    app2At (closedTm mulF.dR (sg v0N).1) (funTm v0N) hz
  have heq : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In (ctx [N])}⟨γ, u⟩ → ∀ y,
      {den (times (var 0) zero)}⟨γ, y, u⟩ → {den zero}⟨γ, y, u⟩) :=
    eqtmVal (proof (times_zero (cN 1) v0N))
  .lem "mul.Z" (by
  zintro u hu y hy a ha z hz' w hw
  zobtain ⟨e, he⟩ := empEx
  zobtain ⟨γ, hγ⟩ := pairEx e a
  zhave hγX := hp1 u hu e (pt0 u e he) y hy a ha γ hγ
  zobtain ⟨z', hz'γ, _⟩ := hz u hu γ hγX
  zhave ez := ztUniq z z' hz' (hz0 u γ z' hz'γ)
  zhave hzγ : fml% {den zero}⟨γ, z, u⟩
  · zrw ez using fml%[v] {den zero}⟨γ, v, u⟩
    zexact hz'γ
  zhave hvγ : fml% {den (var 0)}⟨γ, a, u⟩
  · zapply h0 u γ e a hγ a; zrfl
  zhave hl : fml% {den (times (var 0) zero)}⟨γ, w, u⟩
  · zapply happ u hu γ hγX a hvγ z hzγ w; zexact hw
  zexact hz0 u γ w (heq u hu γ hγX w hl))

/-- The value of `succ (var 0)` at a point of `⟦ℕ, ℕ⟧`. -/
def succ0At (_ : Unit) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [N, N])}⟨x, u⟩ → ∀ v,
    {den (var 0)}⟨x, v, u⟩ → ∀ s, {den (succ (var 0))}⟨x, s, u⟩ → ST⟨s, v⟩) :=
  have e : FEq (extF (ctx [N, N]) (den Brt)) (den (Raw.wk (var 0))) (compF (den (var 0)) pF) :=
    wkTm brNN v0NN
  @succAt (ctx [N, N]) (den (var 0)) _ (defOf (sg v0NN).1) (funOf brNN) (funTm v0NN) e

/-- `succ (var 0)` at `γ` is `s`, for `s = succ b`. -/
def succ0Val (_ : Unit) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [N, N])}⟨x, u⟩ → ∀ b,
    {den (var 0)}⟨x, b, u⟩ → ∀ s, ST⟨s, b⟩ → {den (succ (var 0))}⟨x, s, u⟩) :=
  have hf : Fun (ctx [N, N]) (den (succ (var 0))) := funTm succ0NN
  .lem "succ0.val" (by
  zintro u hu x hx b hb s hs
  zobtain ⟨s', hs', _⟩ := hf u hu x hx
  zhave es := stUniq s s' b hs (succ0At () u hu x hx b hb s' hs')
  zrw es using fml%[v] {den (succ (var 0))}⟨x, v, u⟩
  zexact hs')

/-- `G(∅)(succ b)(a) = succ (G(∅)(b)(a))` for `G = addR`: `plus_succ` at `⟨⟨∅, a⟩, b⟩`. -/
def addS (_ : Unit) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ b ∈ y, ∀ s, ST⟨s, b⟩ → ∀ w,
    {App2 (den addR)}⟨w, a, s, u⟩ → ∃ w', {App2 (den addR)}⟨w', a, b, u⟩ ∧ ST⟨w, w'⟩) :=
  have dP : Der [N, N] (.tm (plus (var 1) (var 0)) N) := plusG (cN 2) v1NN v0NN
  have hG := closedTm addF.dR (sg v0NN).1
  have hP : Fun (ctx [N, N]) (den (plus (var 1) (var 0))) := funTm dP
  have hL : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [N, N])}⟨x, u⟩ → ∀ a,
      {den (var 1)}⟨x, a, u⟩ → ∀ b, {den (succ (var 0))}⟨x, b, u⟩ →
      ∀ y, {den (plus (var 1) (succ (var 0)))}⟨x, y, u⟩ ↔ {App2 (den addR)}⟨y, a, b, u⟩) :=
    app2At hG (funTm v1NN) (funTm succ0NN)
  have hPa : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [N, N])}⟨x, u⟩ → ∀ a,
      {den (var 1)}⟨x, a, u⟩ → ∀ b, {den (var 0)}⟨x, b, u⟩ →
      ∀ y, {den (plus (var 1) (var 0))}⟨x, y, u⟩ ↔ {App2 (den addR)}⟨y, a, b, u⟩) :=
    app2At hG (funTm v1NN) (funTm v0NN)
  have heq : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In (ctx [N, N])}⟨γ, u⟩ → ∀ y,
      {den (plus (var 1) (succ (var 0)))}⟨γ, y, u⟩ →
      {den (succ (plus (var 1) (var 0)))}⟨γ, y, u⟩) :=
    eqtmVal (proof (plus_succ (cN 2) v1NN v0NN))
  have hS : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [N, N])}⟨x, u⟩ → ∀ v,
      {den (plus (var 1) (var 0))}⟨x, v, u⟩ → ∀ s,
      {den (succ (plus (var 1) (var 0)))}⟨x, s, u⟩ → ST⟨s, v⟩) :=
    have e : FEq (extF (ctx [N, N]) (den Brt)) (den (Raw.wk (plus (var 1) (var 0))))
        (compF (den (plus (var 1) (var 0))) pF) := wkTm brNN dP
    @succAt (ctx [N, N]) (den (plus (var 1) (var 0))) _ (defOf (sg v0NN).1) (funOf brNN) hP e
  .lem "add.S" (by
  zintro u hu y hy a ha b hb s hs w hw
  zobtain ⟨γ, hγ, h1, h0⟩ := pt2 () u hu y hy a ha b hb
  zhave hsγ := succ0Val () u hu γ hγ b h0 s hs
  zhave hl : fml% {den (plus (var 1) (succ (var 0)))}⟨γ, w, u⟩
  · zapply hL u hu γ hγ a h1 s hsγ w; zexact hw
  zhave hr := heq u hu γ hγ w hl
  zobtain ⟨w', hw', _⟩ := hP u hu γ hγ
  zexists w'; zsplit
  · zapply hPa u hu γ hγ a h1 b h0 w'; zexact hw'
  · zexact hS u hu γ hγ w' hw' w hr)

/-- `G(∅)(succ b)(a) = G(∅)(b)(a) + a` for `G = mulR`: `times_succ` at `⟨⟨∅, a⟩, b⟩`. -/
def mulS (_ : Unit) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ b ∈ y, ∀ s, ST⟨s, b⟩ → ∀ w,
    {App2 (den mulR)}⟨w, a, s, u⟩ → ∃ w', {App2 (den mulR)}⟨w', a, b, u⟩ ∧
      {App2 (den addR)}⟨w, w', a, u⟩) :=
  have dT : Der [N, N] (.tm (times (var 1) (var 0)) N) := timesG (cN 2) v1NN v0NN
  have hM := closedTm mulF.dR (sg v0NN).1
  have hT : Fun (ctx [N, N]) (den (times (var 1) (var 0))) := funTm dT
  have hL : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [N, N])}⟨x, u⟩ → ∀ a,
      {den (var 1)}⟨x, a, u⟩ → ∀ b, {den (succ (var 0))}⟨x, b, u⟩ →
      ∀ y, {den (times (var 1) (succ (var 0)))}⟨x, y, u⟩ ↔ {App2 (den mulR)}⟨y, a, b, u⟩) :=
    app2At hM (funTm v1NN) (funTm succ0NN)
  have hTa : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [N, N])}⟨x, u⟩ → ∀ a,
      {den (var 1)}⟨x, a, u⟩ → ∀ b, {den (var 0)}⟨x, b, u⟩ →
      ∀ y, {den (times (var 1) (var 0))}⟨x, y, u⟩ ↔ {App2 (den mulR)}⟨y, a, b, u⟩) :=
    app2At hM (funTm v1NN) (funTm v0NN)
  have hR : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx [N, N])}⟨x, u⟩ → ∀ a,
      {den (times (var 1) (var 0))}⟨x, a, u⟩ → ∀ b, {den (var 1)}⟨x, b, u⟩ →
      ∀ y, {den (plus (times (var 1) (var 0)) (var 1))}⟨x, y, u⟩ ↔
        {App2 (den addR)}⟨y, a, b, u⟩) :=
    app2At (closedTm addF.dR (sg v0NN).1) hT (funTm v1NN)
  have heq : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In (ctx [N, N])}⟨γ, u⟩ → ∀ y,
      {den (times (var 1) (succ (var 0)))}⟨γ, y, u⟩ →
      {den (plus (times (var 1) (var 0)) (var 1))}⟨γ, y, u⟩) :=
    eqtmVal (proof (times_succ (cN 2) v1NN v0NN))
  .lem "mul.S" (by
  zintro u hu y hy a ha b hb s hs w hw
  zobtain ⟨γ, hγ, h1, h0⟩ := pt2 () u hu y hy a ha b hb
  zhave hsγ := succ0Val () u hu γ hγ b h0 s hs
  zhave hl : fml% {den (times (var 1) (succ (var 0)))}⟨γ, w, u⟩
  · zapply hL u hu γ hγ a h1 s hsγ w; zexact hw
  zhave hr := heq u hu γ hγ w hl
  zobtain ⟨w', hw', _⟩ := hT u hu γ hγ
  zexists w'; zsplit
  · zapply hTa u hu γ hγ a h1 b h0 w'; zexact hw'
  · zapply hR u hu γ hγ w' hw' a h1 w; zexact hr)

/-- **`addR` computes `+`.** -/
def addOK (_ : Unit) : Thm [] (Computes (den addR) (fml%[c, a, b] Add⟨c, a, b⟩)) :=
  addCorrect (addZ ()) (addS ())
/-- **`mulR` computes `×`.** -/
def mulOK (_ : Unit) : Thm [] (Computes (den mulR) (fml%[c, a, b] Mul⟨c, a, b⟩)) :=
  mulCorrect (addOK ()) (mulZ ()) (mulS ())
end

/-! ## The bridge -/

theorem cons_vcons {n : Nat} (m : Nat) (ν : Fin n → Nat) (i : Fin (n + 1)) :
    cons m id (vcons 0 (fun j => ν j + 1) i) = vcons m ν i := by
  rcases i with ⟨_ | k, h⟩ <;> rfl

theorem vcons_zero {n : Nat} (m : Nat) (ν : Fin n → Nat) (h : 0 < n + 1) : vcons m ν ⟨0, h⟩ = m :=
  rfl

attribute [local zsimp] ATm.zfc_ren AFml.zfcB_ren cons_vcons vcons_zero

/-- `T` has an element at `x`. -/
def Inh (T : Fml) : Fml := fml%[x, u] ∃ e, {InT T}⟨x, e, u⟩

/-- The variable `i` at `x` is related to `m`. -/
def envAt (i : Nat) : Fml := fml%[x, m, o, u] ∃ y, {varF i}⟨x, y, u⟩ ∧ {RN}⟨y, m, o⟩

/-- `EnvK k n ν x o u`: the variables `k, …, k + n - 1` at `x` are related to
`ν 0, …, ν (n - 1)`. -/
def EnvK (k : Nat) : (n : Nat) → (Fin n → Nat) → Nat → Nat → Nat → Fml
  | 0, _, _, _, _ => fml% ⊥ → ⊥
  | n + 1, ν, x, o, u =>
    let m := ν ⟨0, Nat.succ_pos n⟩
    fml% {envAt k}⟨x, m, o, u⟩ ∧ {EnvK (k + 1) n (fun i => ν i.succ) x o u}

/-- `Env n ν x o u`: the variables at `x` are related to `ν`. -/
abbrev Env (n : Nat) (ν : Fin n → Nat) (x o u : Nat) : Fml := EnvK 0 n ν x o u

/-- The variable `k + 1` at `⟨c, a⟩` is the variable `k` at `c`. -/
def envAtSucc (k : Nat) : Thm [] (fml% ∀ u, ∀ p, ∀ c, ∀ a, Pair⟨p, c, a⟩ → ∀ m, ∀ o,
    {envAt k}⟨c, m, o, u⟩ → {envAt (k + 1)}⟨p, m, o, u⟩) := .lem "envAt.succ" (by
  zintro u p c a hp m o h
  zunfold envAt at h
  zunfold envAt varF
  zobtain ⟨y, hy, hR⟩ := h
  zexists y; zsplit
  · zapply compP_at (varF k) u p c a hp y; zexact hy
  · zexact hR)

/-- The variable `0` at `⟨c, a⟩` is `a`. -/
def envAtZero : Thm [] (fml% ∀ u, ∀ p, ∀ c, ∀ a, Pair⟨p, c, a⟩ → ∀ m, ∀ o, {RN}⟨a, m, o⟩ →
    {envAt 0}⟨p, m, o, u⟩) := .lem "envAt.zero" (by
  zintro u p c a hp m o h
  zunfold envAt
  zexists a; zsplit
  · zapply var0At u p c a hp a; zrfl
  · zexact h)

/-- Extension of an environment along `⟨c, a⟩`. -/
def envKSucc (p c a o u : Nat) : (k n : Nat) → (ν : Fin n → Nat) →
    Thm [] (fml% Pair⟨p, c, a⟩ → {EnvK k n ν c o u} → {EnvK (k + 1) n ν p o u})
  | _, 0, _ => by
    zintro _ _
    zunfold EnvK
    zintro h; zexact h
  | k, n + 1, ν => by
    have ih := envKSucc p c a o u (k + 1) n (fun i => ν i.succ)
    zintro hp h
    zunfold EnvK at h
    zunfold EnvK
    zobtain ⟨h1, h2⟩ := h
    zsplit
    · zexact envAtSucc k u p c a hp (ν ⟨0, Nat.succ_pos n⟩) o h1
    · zexact ih hp h2

/-- `Env (n + 1) (vcons m ν) ⟨c, a⟩` from `R(a, m)` and `Env n ν c`. -/
def envExt (p c a m o u : Nat) {n : Nat} (ν : Fin n → Nat) :
    Thm [] (fml% Pair⟨p, c, a⟩ → {RN}⟨a, m, o⟩ → {Env n ν c o u} →
      {Env (n + 1) (vcons m ν) p o u}) :=
  have h := envKSucc p c a o u 0 n ν
  show Thm [] (fml% Pair⟨p, c, a⟩ → {RN}⟨a, m, o⟩ → {Env n ν c o u} →
    {envAt 0}⟨p, m, o, u⟩ ∧ {EnvK 1 n ν p o u}) by
  zintro hp hR hE
  zsplit
  · zexact envAtZero u p c a hp m o hR
  · zexact h hp hE

/-- The variable `i` from an environment. -/
def envGet (x o u : Nat) : (k n : Nat) → (ν : Fin n → Nat) → (i : Fin n) →
    Thm [] (.imp (EnvK k n ν x o u) ((envAt (k + i)).at_ [x, ν i, o, u] 0))
  | _, 0, _, i => i.elim0
  | k, n + 1, ν, ⟨0, _⟩ => by
    zintro h
    zunfold EnvK at h
    zobtain ⟨h1, _⟩ := h
    zexact h1
  | k, n + 1, ν, ⟨i + 1, hi⟩ => by
    have ih := envGet x o u (k + 1) n (fun j => ν j.succ) ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    have e : k + 1 + i = k + (i + 1) := by omega
    have ih' : Thm [] (.imp (EnvK (k + 1) n (fun j => ν j.succ) x o u)
        ((envAt (k + (i + 1))).at_ [x, ν ⟨i + 1, hi⟩, o, u] 0)) := by rw [← e]; exact ih
    zintro h
    zunfold EnvK at h
    zobtain ⟨_, h2⟩ := h
    zexact ih' h2

/-! ### Terms -/

/-- The value of `G b a` is related to `m` iff `m = O(ma, mb)` for the numbers of `a` and `b`. -/
def binSem (G : Fml) (O : F 3) (hok : Thm [] (Computes G (fml%[c, a, b] O⟨c, a, b⟩)))
    (htot : Thm [] (fml% ∀ o, Omega⟨o⟩ → ∀ a ∈ o, ∀ b ∈ o, ∃ c ∈ o, O⟨c, a, b⟩)) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ o, Omega⟨o⟩ → ∀ y, NT⟨y⟩ → ∀ a ∈ y, ∀ b ∈ y, ∀ w,
      {App2 G}⟨w, a, b, u⟩ → ∀ m, {RN}⟨w, m, o⟩ ↔
        ∃ ma, ∃ mb, {RN}⟨a, ma, o⟩ ∧ {RN}⟨b, mb, o⟩ ∧ O⟨m, ma, mb⟩) := .lem "bin.sem" (by
  zhave hok' := hok
  zunfold Computes at hok'
  zintro u hu o ho y hy a ha b hb w hw m
  zsplit
  · zintro h
    zobtain ⟨ma, hma⟩ := rnSurj o ho y hy a ha
    zobtain ⟨mb, hmb⟩ := rnSurj o ho y hy b hb
    zhave hmbo := rnOmega o b mb hmb
    zobtain ⟨m', hm'o, hO⟩ := htot o ho ma (rnOmega o a ma hma) mb hmbo
    zhave hR := hok' u hu o ho y hy mb hmbo b hmb a ma hma w hw m' hO
    zhave e := rnInj o ho y hy m' hm'o m w hR h
    zexists ma; zexists mb; zsplit
    · zexact hma
    · zsplit
      · zexact hmb
      · zrw ← e using fml%[v] O⟨v, ma, mb⟩
        zexact hO
  · zintro h
    zobtain ⟨ma, mb, hma, hmb, hO⟩ := h
    zexact hok' u hu o ho y hy mb (rnOmega o b mb hmb) b hmb a ma hma w hw m hO)

section
variable {X t : Fml}

/-- The values of a term of `ℕ` are in `⟦ℕ⟧`. -/
def valIn (hN : Fun X NF) (htN : IntoT X t NF) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c, {In X}⟨c, u⟩ →
    ∀ y, NT⟨y⟩ → ∀ v, {t}⟨c, v, u⟩ → v ∈ y) := .lem "val.in" (by
  zintro u hu c hc y hy v hv
  zapply natMem hN u hu c hc y hy v
  zexact htN u hu c hc v hv)
end

open Arithmetic in
/-- The term bridge for `G s t`, with `G` computing `O`, from those of `t` and `s`. -/
def binBr {n : Nat} (G : Raw) (dG : Der [] (.tm G (Raw.pi N (Raw.pi N N)))) (O : F 3)
    (hO : Thm [] (Computes (den G) (fml%[c, a, b] O⟨c, a, b⟩)))
    (htot : Thm [] (fml% ∀ o, Omega⟨o⟩ → ∀ a ∈ o, ∀ b ∈ o, ∃ c ∈ o, O⟨c, a, b⟩))
    (t s : ATm n) (ν : Fin n → Nat) (u o c y w m : Nat)
    (iht : (v m' : Nat) → Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ →
      {Env n ν c o u} → NT⟨y⟩ → {den t.tm}⟨c, v, u⟩ → ({RN}⟨v, m', o⟩ ↔ {t.zfc ν m'})))
    (ihs : (v m' : Nat) → Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ →
      {Env n ν c o u} → NT⟨y⟩ → {den s.tm}⟨c, v, u⟩ → ({RN}⟨v, m', o⟩ ↔ {s.zfc ν m'}))) :
    Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n ν c o u} → NT⟨y⟩ →
      {den (Raw.app N N (Raw.app N (Raw.pi N N) G s.tm) t.tm)}⟨c, w, u⟩ →
      ({RN}⟨w, m, o⟩ ↔ ∃ y', ∃ z', {t.zfc (fun i => ν i + 2) 1} ∧ {s.zfc (fun i => ν i + 2) 0} ∧
        O⟨m, y', z'⟩)) :=
  have hN : Fun (ctx (ctxN n)) NF := funOf (natG (cN n))
  have ht : Fun (ctx (ctxN n)) (den t.tm) := funTm t.der
  have hs : Fun (ctx (ctxN n)) (den s.tm) := funTm s.der
  have hint := valIn hN (tmInto (proof t.der))
  have hins := valIn hN (tmInto (proof s.der))
  have happ : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx (ctxN n))}⟨x, u⟩ → ∀ a,
      {den t.tm}⟨x, a, u⟩ → ∀ b, {den s.tm}⟨x, b, u⟩ →
      ∀ y, {den (Raw.app N N (Raw.app N (Raw.pi N N) G s.tm) t.tm)}⟨x, y, u⟩ ↔
        {App2 (den G)}⟨y, a, b, u⟩) :=
    app2At (closedTm dG (sg (natG (cN n))).1) ht hs
  have hb := binSem (den G) O hO htot
  by
  zintro hu ho hc hE hy hw
  zobtain ⟨a, ha, _⟩ := ht u hu c hc
  zobtain ⟨b, hb', _⟩ := hs u hu c hc
  zhave hw' : fml% {App2 (den G)}⟨w, a, b, u⟩
  · zapply happ u hu c hc a ha b hb' w; zexact hw
  zhave k := hb u hu o ho y hy a (hint u hu c hc y hy a ha) b (hins u hu c hc y hy b hb') w hw' m
  zsplit
  · zintro h
    zobtain ⟨ma, mb, hma, hmb, hO'⟩ := k h
    zexists ma; zexists mb; zsplit
    · zhave ih := iht a ma
      zapply ih hu ho hc hE hy ha; zexact hma
    · zsplit
      · zhave ih := ihs b mb
        zapply ih hu ho hc hE hy hb'; zexact hmb
      · zexact hO'
  · zintro h
    zobtain ⟨ma, mb, h1, h2, hO'⟩ := h
    zapply k
    zexists ma; zexists mb; zsplit
    · zhave ih := iht a ma
      zapply ih hu ho hc hE hy ha; zexact h1
    · zsplit
      · zhave ih := ihs b mb
        zapply ih hu ho hc hE hy hb'; zexact h2
      · zexact hO'

open Arithmetic in
/-- **The term bridge**: at a point `c` whose variables are related to `ν`, the value `w` of `t`
is related to `m` iff `t.zfc ν m`. -/
def termBr {n : Nat} : (t : ATm n) → (ν : Fin n → Nat) → (u o c y w m : Nat) →
    Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n ν c o u} → NT⟨y⟩ →
      {den t.tm}⟨c, w, u⟩ → ({RN}⟨w, m, o⟩ ↔ {t.zfc ν m}))
  | .var i, ν, u, o, c, y, w, m =>
    have hv : Fun (ctx (ctxN n)) (varF i) := funTm (ATm.var i).der
    have hg := envGet c o u 0 n ν i
    let mi := ν i
    show Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n ν c o u} →
      NT⟨y⟩ → {varF i}⟨c, w, u⟩ → ({RN}⟨w, m, o⟩ ↔ m = mi)) by
    zintro hu ho hc hE hy hw
    zhave k := hg hE
    zunfold envAt at k
    zobtain ⟨y', hy', hR⟩ := k
    zhave e := Fun.uniq hv u hu c hc w hw y' hy'
    zhave hR' : fml% {RN}⟨w, mi, o⟩
    · zrw e using fml%[v] {RN}⟨v, mi, o⟩
      zexact hR
    zsplit
    · zintro h
      zexact rnInj o ho y hy mi (rnOmega o w mi hR') m w hR' h
    · zintro h
      zrw ← h using fml%[v] {RN}⟨w, v, o⟩
      zexact hR'
  | .zero, _, u, o, c, y, w, m =>
    have hz : Thm [] (fml% ∀ u, ∀ x, ∀ w, {den zero}⟨x, w, u⟩ → ZT⟨w⟩) := zeroAt
    show Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n _ c o u} →
      NT⟨y⟩ → {den zero}⟨c, w, u⟩ → ({RN}⟨w, m, o⟩ ↔ Emp⟨m⟩)) by
    zintro _ ho _ _ hy hw
    zexact rnZT o ho y hy w (hz u c w hw) m
  | .succ t, ν, u, o, c, y, w, m =>
    have hX : Def (ctx (ctxN n)) := defOf (sg (natG (cN n))).1
    have hN : Fun (ctx (ctxN n)) NF := funOf (natG (cN n))
    have ht : Fun (ctx (ctxN n)) (den t.tm) := funTm t.der
    have hin := valIn hN (tmInto (proof t.der))
    have e : FEq (extF (ctx (ctxN n)) (den Brt)) (den (Raw.wk t.tm)) (compF (den t.tm) pF) :=
      wkTm (liftC rfl brT (cN n)) t.der
    have hs : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx (ctxN n))}⟨x, u⟩ → ∀ v,
        {den t.tm}⟨x, v, u⟩ → ∀ s, {den (succ t.tm)}⟨x, s, u⟩ → ST⟨s, v⟩) :=
      @succAt (ctx (ctxN n)) (den t.tm) _ hX (funOf (liftC rfl brT (cN n))) ht e
    show Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n ν c o u} →
      NT⟨y⟩ → {den (succ t.tm)}⟨c, w, u⟩ →
        ({RN}⟨w, m, o⟩ ↔ ∃ y', {t.zfc (fun i => ν i + 1) 0} ∧ Suc⟨m, y'⟩)) by
    zintro hu ho hc hE hy hw
    zobtain ⟨v, hv, _⟩ := ht u hu c hc
    zhave hvy := hin u hu c hc y hy v hv
    zhave k := rnST o ho y hy v hvy w (hs u hu c hc v hv w hw) m
    zsplit
    · zintro h
      zobtain ⟨m', hm', hsuc⟩ := k h
      zexists m'; zsplit
      · zhave ih := termBr t ν u o c y v m'
        zapply ih hu ho hc hE hy hv; zexact hm'
      · zexact hsuc
    · zintro h
      zobtain ⟨m', hm', hsuc⟩ := h
      zapply k; zexists m'; zsplit
      · zhave ih := termBr t ν u o c y v m'
        zapply ih hu ho hc hE hy hv; zexact hm'
      · zexact hsuc
  | .add t s, ν, u, o, c, y, w, m =>
    binBr addR addF.dR Add (addOK ()) addTot t s ν u o c y w m
      (fun v m' => termBr t ν u o c y v m') (fun v m' => termBr s ν u o c y v m')
  | .mul t s, ν, u, o, c, y, w, m =>
    binBr mulR mulF.dR Mul (mulOK ()) mulTot t s ν u o c y w m
      (fun v m' => termBr t ν u o c y v m') (fun v m' => termBr s ν u o c y v m')

/-! ### The axiom of choice -/

/-- **A choice function** for a family of nonempty sets `S(a)`, `a ∈ d`, given by a formula
`φ⟨a, s⟩` (`s = S(a)`): a function `g` on `d` with `g(a) ∈ S(a)`. It uses the **axiom of choice**
(a transversal of `{{a} × S(a) | a ∈ d}`), and it is the only place where the bridge uses it: in
the case `∀` (`piIntro`). -/
def choiceFn (φ : Fml) : Thm [] (fml% ∀ d, (∀ a ∈ d, ∃ s, {φ}⟨a, s⟩ ∧ (∃ b, b ∈ s) ∧
    ∀ s', {φ}⟨a, s'⟩ → s' = s) → ∃ g, Fn⟨g, d⟩ ∧ ∀ a ∈ d, ∀ b, Ap⟨g, a, b⟩ →
      ∃ s, {φ}⟨a, s⟩ ∧ b ∈ s) := .lem "choice.fn" (by
  zintro d hd
  -- `T = {a} × S(a)`
  zhave hψ : fml% ∀ a ∈ d, ∃! T, ∃ s, {φ}⟨a, s⟩ ∧ ∀ p, p ∈ T ↔ ∃ b ∈ s, Pair⟨p, a, b⟩
  · zintro a ha
    zobtain ⟨s, hs, _, hsu⟩ := hd a ha
    zobtain ⟨a1, ha1⟩ := upEx a a
    zobtain ⟨T, hT⟩ := prodEx a1 s
    zunfold Prod_def at hT
    zhave hTc : fml% ∀ p, p ∈ T ↔ ∃ b ∈ s, Pair⟨p, a, b⟩
    · zintro p; zsplit
      · zintro hp
        zobtain ⟨x, hx, b, hb, hpx⟩ := hT p hp
        zhave ex : fml% x = a
        · zcases upCases a a a1 x ha1 hx with k k <;> zexact k
        zexists b; zsplit
        · zexact hb
        · zrw ex using fml%[v] Pair⟨p, v, b⟩
          zexact hpx
      · zintro hp
        zobtain ⟨b, hb, hpb⟩ := hp
        zapply hT p
        zexists a; zsplit
        · zexact upMemL a a a1 ha1
        · zexists b; zsplit
          · zexact hb
          · zexact hpb
    zexists T; zsplit
    · zexists s; zsplit
      · zexact hs
      · zexact hTc
    · zintro T' hT'
      zobtain ⟨s', hs', hT'c⟩ := hT'
      zhave es := hsu s' hs'
      zapply setUniq (fml%[p] ∃ b ∈ s, Pair⟨p, a, b⟩) T' T
      · zrw es using fml%[v] ∀ p, p ∈ T' ↔ ∃ b ∈ v, Pair⟨p, a, b⟩
        zexact hT'c
      · zexact hTc
  zobtain ⟨F, hF⟩ := image (fml%[a, T] ∃ s, {φ}⟨a, s⟩ ∧ ∀ p, p ∈ T ↔ ∃ b ∈ s, Pair⟨p, a, b⟩) d hψ
  -- the elements of `F`
  zhave hFe : fml% ∀ x ∈ F, ∃ a ∈ d, ∃ s, {φ}⟨a, s⟩ ∧ ∀ p, p ∈ x ↔ ∃ b ∈ s, Pair⟨p, a, b⟩
  · zintro x hx
    zexact hF x hx
  zhave hne : fml% ∀ x ∈ F, ∃ z, z ∈ x
  · zintro x hx
    zobtain ⟨a, ha, s, hs, hxc⟩ := hFe x hx
    zobtain ⟨s0, _, hne0, hsu⟩ := hd a ha
    zhave es := hsu s hs
    zobtain ⟨b, hb⟩ := hne0
    zobtain ⟨p, hp⟩ := pairEx a b
    zexists p
    zapply hxc p
    zexists b; zsplit
    · zrw ← es using fml%[v] b ∈ v
      zexact hb
    · zexact hp
  zhave hdis : fml% ∀ x ∈ F, ∀ x' ∈ F, (∃ z, z ∈ x' ∧ z ∈ x) → x' = x
  · zintro x hx x' hx' hz
    zobtain ⟨z, hz', hz⟩ := hz
    zobtain ⟨a, ha, s, hs, hxc⟩ := hFe x hx
    zobtain ⟨a', _, s', hs', hx'c⟩ := hFe x' hx'
    zobtain ⟨b, _, hzb⟩ := hxc z hz
    zobtain ⟨b', _, hzb'⟩ := hx'c z hz'
    zobtain ⟨ea, _⟩ := pairInj a' b' a b z hzb' hzb
    zobtain ⟨s0, _, _, hsu⟩ := hd a ha
    zhave hs'a : fml% {φ}⟨a, s'⟩
    · zrw ea using fml%[v] {φ}⟨v, s'⟩
      zexact hs'
    zhave es := hsu s hs
    zhave es' := hsu s' hs'a
    zapply setUniq (fml%[p] ∃ b ∈ s, Pair⟨p, a, b⟩) x' x
    · zintro p; zsplit
      · zintro hp
        zobtain ⟨c, hc, hpc⟩ := hx'c p hp
        zexists c; zsplit
        · zrw ← es using fml%[v] c ∈ v
          zrw es' using fml%[v] c ∈ v
          zexact hc
        · zrw ea using fml%[v] Pair⟨p, v, c⟩
          zexact hpc
      · zintro hp
        zobtain ⟨c, hc, hpc⟩ := hp
        zapply hx'c p
        zexists c; zsplit
        · zrw ← es' using fml%[v] c ∈ v
          zrw es using fml%[v] c ∈ v
          zexact hc
        · zrw ← ea using fml%[v] Pair⟨p, v, c⟩
          zexact hpc
    · zexact hxc
  -- the axiom of choice: a transversal `t`
  zhave hch := Thm.ax Ax.choice [F]
  zhave hprem : fml% (∀ x ∈ F, ∃ z, z ∈ x) ∧ (∀ x ∈ F, ∀ x' ∈ F, (∃ z, z ∈ x' ∧ z ∈ x) → x' = x)
  · zsplit
    · zexact hne
    · zexact hdis
  zobtain ⟨t, ht⟩ := hch hprem
  zobtain ⟨g, hg⟩ := Thm.ax (.sep (fml%[v] ∃ x ∈ F, v ∈ x)) [t]
  -- an element of `g` with first component `a`
  zhave hgp : fml% ∀ p ∈ g, ∀ a, ∀ b, Pair⟨p, a, b⟩ → a ∈ d ∧ ∃ s, {φ}⟨a, s⟩ ∧ b ∈ s ∧
      ∃ x ∈ F, p ∈ x ∧ p ∈ t ∧ ∀ q, q ∈ x ↔ ∃ c ∈ s, Pair⟨q, a, c⟩
  · zintro p hp a b hpab
    zobtain ⟨hpt, x, hx, hpx⟩ := hg p hp
    zobtain ⟨a', ha', s, hs, hxc⟩ := hFe x hx
    zobtain ⟨b', hb', hpb'⟩ := hxc p hpx
    zobtain ⟨ea, eb⟩ := pairInj a b a' b' p hpab hpb'
    zsplit
    · zrw ← ea using fml%[v] v ∈ d
      zexact ha'
    · zexists s; zsplit
      · zrw ← ea using fml%[v] {φ}⟨v, s⟩
        zexact hs
      · zsplit
        · zrw ← eb using fml%[v] v ∈ s
          zexact hb'
        · zexists x; zsplit
          · zexact hx
          · zsplit
            · zexact hpx
            · zsplit
              · zexact hpt
              · zrw ← ea using fml%[v] ∀ q, q ∈ x ↔ ∃ c ∈ s, Pair⟨q, v, c⟩
                zexact hxc
  zexists g; zsplit
  · zunfold Fn_def; zsplit
    · zintro p hp
      zobtain ⟨_, x, hx, hpx⟩ := hg p hp
      zobtain ⟨a, ha, s, _, hxc⟩ := hFe x hx
      zobtain ⟨b, _, hpb⟩ := hxc p hpx
      zexists a; zsplit
      · zexact ha
      · zexists b; zexact hpb
    · zintro a ha
      zobtain ⟨T, ⟨s, hs, hTc⟩, _⟩ := hψ a ha
      zhave hTF : fml% T ∈ F
      · zapply hF T
        zexists a; zsplit
        · zexact ha
        · zexists s; zsplit
          · zexact hs
          · zexact hTc
      zobtain ⟨z, hz⟩ := ht T hTF
      zhave hzz : fml% z ∈ T ∧ z ∈ t
      · zapply hz z; zrfl
      zobtain ⟨hzT, hzt⟩ := hzz
      zobtain ⟨b, hb, hzb⟩ := hTc z hzT
      zhave hzg : fml% z ∈ g
      · zapply hg z; zsplit
        · zexact hzt
        · zexists T; zsplit
          · zexact hTF
          · zexact hzT
      zexists b; zsplit
      · zunfold Ap_def
        zexists z; zsplit
        · zexact hzg
        · zexact hzb
      · zintro b' hb'
        zunfold Ap_def at hb'
        zobtain ⟨p, hpg, hpb'⟩ := hb'
        zobtain ⟨_, s', hs', hb's', _⟩ := hgp p hpg a b' hpb'
        zobtain ⟨s0, _, _, hsu⟩ := hd a ha
        zhave es := hsu s hs
        zhave es' := hsu s' hs'
        zhave hpT : fml% p ∈ T
        · zapply hTc p
          zexists b'; zsplit
          · zrw ← es using fml%[v] b' ∈ v
            zrw es' using fml%[v] b' ∈ v
            zexact hb's'
          · zexact hpb'
        zobtain ⟨hpt, _⟩ := hg p hpg
        zhave ep := hz p
        zhave epz : fml% p = z
        · zapply ep; zsplit
          · zexact hpT
          · zexact hpt
        zhave hzb' : fml% Pair⟨z, a, b'⟩
        · zrw epz using fml%[v] Pair⟨v, a, b'⟩
          zexact hpb'
        zobtain ⟨_, e2⟩ := pairInj a b' a b z hzb' hzb
        zexact e2
  · zintro a ha b hab
    zunfold Ap_def at hab
    zobtain ⟨p, hpg, hpab⟩ := hab
    zobtain ⟨_, s, hs, hbs, _⟩ := hgp p hpg a b hpab
    zexists s; zsplit
    · zexact hs
    · zexact hbs)

/-! ### The connectives -/

section
variable {X A B A' B' t s : Fml}

/-- `Id(t, s)` has an element iff `t` and `s` have a common value. -/
def eqSem : Thm [] (fml% ∀ u, ∀ c, {Inh (compF IdOp (pairF t s))}⟨c, u⟩ ↔
    ∃ v, {t}⟨c, v, u⟩ ∧ {s}⟨c, v, u⟩) := .lem "eq.sem" (by
  zintro u c
  zunfold Inh InT
  zsplit
  · zintro h
    zobtain ⟨e, S, ⟨p, hp, hS⟩, he⟩ := h
    zunfold pairF at hp
    zobtain ⟨x, hx, y, hy, hpxy⟩ := hp
    zobtain ⟨_, exy⟩ := idOp_mem u p x y hpxy S hS e he
    zexists x; zsplit
    · zexact hx
    · zrw ← exy using fml%[v] {s}⟨c, v, u⟩
      zexact hy
  · zintro h
    zobtain ⟨v, hv1, hv2⟩ := h
    zobtain ⟨p, hp⟩ := pairEx v v
    zobtain ⟨S, hS, _⟩ := IdOp_op u p
    zobtain ⟨e, he⟩ := empEx
    zexists e; zexists S; zsplit
    · zexists p; zsplit
      · zunfold pairF
        zexists v; zsplit
        · zexact hv1
        · zexists v; zsplit
          · zexact hv2
          · zexact hp
      · zexact hS
    · zapply idOp_mem u p v v hp S hS e; zsplit
      · zexact he
      · zrfl)

/-- `0` has no element. -/
def botSem : Thm [] (fml% ∀ u, ∀ c, {Inh EmpF}⟨c, u⟩ → ⊥) := .lem "bot.sem" (by
  zintro u c h
  zunfold Inh InT EmpF at h
  zobtain ⟨e, S, hS, he⟩ := h
  zunfold Emp_def at hS
  zexact hS e he)

/-- On `X.A`, a weakened type `B'` has at `⟨c, a⟩` the elements of `B` at `c`. -/
def inTWk (hX : Def X) (hA : Fun X A) (e : FEq (extF X A) B' (compF B pF)) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c, {In X}⟨c, u⟩ → ∀ a, {InT A}⟨c, a, u⟩ → ∀ q,
      Pair⟨q, c, a⟩ → ∀ b, {InT B'}⟨q, b, u⟩ ↔ {InT B}⟨c, b, u⟩) := .lem "inT.wk" (by
  zhave he := e
  zintro u hu c hc a ha q hq b
  zhave hq' := ext_pair hX hA u hu c hc a ha q hq
  zunfold InT
  zsplit
  · zintro k
    zobtain ⟨S, hS, hb⟩ := k
    zexists S; zsplit
    · zapply compP_at B u q c a hq S
      zapply he u hu q hq' S; zexact hS
    · zexact hb
  · zintro k
    zobtain ⟨S, hS, hb⟩ := k
    zexists S; zsplit
    · zapply he u hu q hq' S
      zapply compP_at B u q c a hq S; zexact hS
    · zexact hb)

/-- On `X.A`, a weakened type `B'` is inhabited at `⟨c, a⟩` iff `B` is at `c`. -/
def inhWk (hX : Def X) (hA : Fun X A) (e : FEq (extF X A) B' (compF B pF)) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c, {In X}⟨c, u⟩ → ∀ a, {InT A}⟨c, a, u⟩ → ∀ q,
      Pair⟨q, c, a⟩ → ({Inh B'}⟨q, u⟩ ↔ {Inh B}⟨c, u⟩)) := .lem "inh.wk" (by
  zintro u hu c hc a ha q hq
  zhave k := inTWk hX hA e u hu c hc a ha q hq
  zunfold Inh
  zsplit
  · zintro h
    zobtain ⟨b, hb⟩ := h
    zexists b; zapply k b; zexact hb
  · zintro h
    zobtain ⟨b, hb⟩ := h
    zexists b; zapply k b; zexact hb)

/-- `Σ A B` is inhabited at `c` iff `B` is inhabited at some `⟨c, a⟩` with `a ∈ A(c)`. -/
def sigSem (hX : Def X) (hA : Fun X A) (hB : Fun (extF X A) B) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c, {In X}⟨c, u⟩ → ({Inh (sigF A B)}⟨c, u⟩ ↔
      ∃ a, {InT A}⟨c, a, u⟩ ∧ ∃ q, Pair⟨q, c, a⟩ ∧ {Inh B}⟨q, u⟩)) := .lem "sig.sem" (by
  zintro u hu c hc
  zsplit
  · zintro h
    zunfold Inh at h
    zobtain ⟨p, hp⟩ := h
    zunfold InT at hp
    zobtain ⟨S, hS, hpS⟩ := hp
    zobtain ⟨a, ha, q, hq, b, hb, _⟩ := sig_mem A B u c S hS p hpS
    zexists a; zsplit
    · zexact ha
    · zexists q; zsplit
      · zexact hq
      · zunfold Inh; zexists b; zexact hb
  · zintro h
    zobtain ⟨a, ha, q, hq, hB'⟩ := h
    zunfold Inh at hB'
    zobtain ⟨b, hb⟩ := hB'
    zobtain ⟨S, hS, _⟩ := sig_fun hX hA hB u hu c hc
    zobtain ⟨p, hp⟩ := pairEx a b
    zunfold Inh InT
    zexists p; zexists S; zsplit
    · zexact hS
    · zapply sig_mem A B u c S hS p
      zexists a; zsplit
      · zexact ha
      · zexists q; zsplit
        · zexact hq
        · zexists b; zsplit
          · zexact hb
          · zexact hp)

/-- If `Π A B` is inhabited at `c`, then `B` is inhabited at `⟨c, a⟩` for every `a ∈ A(c)`. -/
def piElim (hA : Fun X A) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c, {In X}⟨c, u⟩ →
    {Inh (piF A B)}⟨c, u⟩ → ∀ a, {InT A}⟨c, a, u⟩ → ∃ q, Pair⟨q, c, a⟩ ∧ {Inh B}⟨q, u⟩) :=
  .lem "pi.elim" (by
  zintro u hu c hc h a ha
  zunfold Inh at h
  zobtain ⟨g, hg⟩ := h
  zobtain ⟨b, _, q, hq, hb⟩ := pi_mem B hA u hu c hc g hg a ha
  zexists q; zsplit
  · zexact hq
  · zunfold Inh; zexists b; zexact hb)

/-- **`Π A B` is inhabited at `c` if `B` is inhabited at every `⟨c, a⟩`.** This uses the axiom of
choice (`choiceFn`), to choose an element of `B(⟨c, a⟩)` for every `a ∈ A(c)`; the bridge uses it
only for `∀`. -/
def piIntro (hX : Def X) (hA : Fun X A) (hB : Fun (extF X A) B) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c, {In X}⟨c, u⟩ →
      (∀ a, {InT A}⟨c, a, u⟩ → ∀ q, Pair⟨q, c, a⟩ → {Inh B}⟨q, u⟩) → {Inh (piF A B)}⟨c, u⟩) :=
  .lem "pi.intro" (by
  zintro u hu c hc h
  zobtain ⟨S, hS, _⟩ := pi_fun hX hA hB u hu c hc
  zhave hS' := hS
  zunfold piF at hS'
  zobtain ⟨d, hd, hSc⟩ := hS'
  zhave hdm := val_mem hA u hu c hc d hd
  zhave hch : fml% ∀ a ∈ d, ∃ s, (∃ q, Pair⟨q, c, a⟩ ∧ {B}⟨q, s, u⟩) ∧ (∃ b, b ∈ s) ∧
      ∀ s', (∃ q, Pair⟨q, c, a⟩ ∧ {B}⟨q, s', u⟩) → s' = s
  · zintro a ha
    zhave ha' : fml% {InT A}⟨c, a, u⟩
    · zapply hdm a; zexact ha
    zobtain ⟨q, hq⟩ := pairEx c a
    zhave hq' := ext_pair hX hA u hu c hc a ha' q hq
    zhave hi := h a ha' q hq
    zunfold Inh InT at hi
    zobtain ⟨b, s, hs, hbs⟩ := hi
    zexists s; zsplit
    · zexists q; zsplit
      · zexact hq
      · zexact hs
    · zsplit
      · zexists b; zexact hbs
      · zintro s' hs'
        zobtain ⟨q', hq'', hs''⟩ := hs'
        zhave eq := pairUniq c a q' q hq'' hq
        zhave hs3 : fml% {B}⟨q, s', u⟩
        · zrw eq using fml%[v] {B}⟨v, s', u⟩
          zexact hs''
        zexact Fun.uniq hB u hu q hq' s hs s' hs3
  -- the axiom of choice
  zobtain ⟨g, hgf, hgv⟩ := choiceFn (fml%[a, s] ∃ q, Pair⟨q, c, a⟩ ∧ {B}⟨q, s, u⟩) d hch
  zunfold Inh InT
  zexists g; zexists S; zsplit
  · zexact hS
  · zapply hSc g; zsplit
    · zexact hgf
    · zintro z hz b hb
      zobtain ⟨s, ⟨q, hq, hs⟩, hbs⟩ := hgv z hz b hb
      zexists q; zsplit
      · zexact hq
      · zunfold InT
        zexists s; zsplit
        · zexact hs
        · zexact hbs)

/-- `A → B` is inhabited at `c` iff `A` is not, or `B` is. No choice: a constant function, or the
empty one. -/
def impIntro (hX : Def X) (hA : Fun X A) (hB : Fun X B) (e : FEq (extF X A) B' (compF B pF)) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c, {In X}⟨c, u⟩ →
      ({Inh A}⟨c, u⟩ → {Inh B}⟨c, u⟩) → {Inh (piF A B')}⟨c, u⟩) :=
  have hB' : Fun (extF X A) B' :=
    Fun.congr (FEq.symm e) (comp_fun (p_fun hX hA) (p_into hX hA) hB)
  .lem "imp.intro" (by
  zintro u hu c hc h
  zobtain ⟨S, hS, _⟩ := pi_fun hX hA hB' u hu c hc
  zhave hS' := hS
  zunfold piF at hS'
  zobtain ⟨d, hd, hSc⟩ := hS'
  zhave hdm := val_mem hA u hu c hc d hd
  zhave hwk := inTWk hX hA e u hu c hc
  zhave hg : fml% ∃ g, Fn⟨g, d⟩ ∧ ∀ z ∈ d, ∀ b, Ap⟨g, z, b⟩ → ∃ q, Pair⟨q, c, z⟩ ∧
      {InT B'}⟨q, b, u⟩
  · zcases em (fml% {Inh A}⟨c, u⟩) with k k
    · zhave hb0 := h k
      zunfold Inh at hb0
      zobtain ⟨b0, hb0'⟩ := hb0
      zhave hfun : fml% ∀ x ∈ d, ∃! y, y = b0
      · zintro x _
        zexists b0; zsplit
        · zrfl
        · zintro y' hy'; zexact hy'
      zobtain ⟨g, hg⟩ := graph (fml%[x, y] y = b0) d hfun
      zobtain ⟨hgf, hgap⟩ := graphFn (fml%[x, y] y = b0) d g hfun hg
      zexists g; zsplit
      · zexact hgf
      · zintro z hz b hb
        zobtain ⟨_, eb⟩ := hgap z b hb
        zobtain ⟨q, hq⟩ := pairEx c z
        zexists q; zsplit
        · zexact hq
        · zhave hz' : fml% {InT A}⟨c, z, u⟩
          · zapply hdm z; zexact hz
          zapply hwk z hz' q hq b
          zrw ← eb using fml%[v] {InT B}⟨c, v, u⟩
          zexact hb0'
    · zobtain ⟨g, hg⟩ := empEx
      zexists g; zsplit
      · zunfold Fn_def; zsplit
        · zintro p hp
          zunfold Emp_def at hg
          zexfalso; zexact hg p hp
        · zintro z hz
          zexfalso; zapply k
          zunfold Inh; zexists z; zapply hdm z; zexact hz
      · zintro z hz b _
        zexfalso; zapply k
        zunfold Inh; zexists z; zapply hdm z; zexact hz
  zobtain ⟨g, hgf, hgv⟩ := hg
  zunfold Inh InT
  zexists g; zexists S; zsplit
  · zexact hS
  · zapply hSc g; zsplit
    · zexact hgf
    · zexact hgv)

/-- If `A → B` is inhabited at `c`, and `A` is, then `B` is. -/
def impElim (hX : Def X) (hA : Fun X A) (e : FEq (extF X A) B' (compF B pF)) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c, {In X}⟨c, u⟩ → {Inh (piF A B')}⟨c, u⟩ → {Inh A}⟨c, u⟩ →
      {Inh B}⟨c, u⟩) := .lem "imp.elim" (by
  zintro u hu c hc h ha
  zunfold Inh at ha
  zobtain ⟨a, ha'⟩ := ha
  zobtain ⟨q, hq, hb⟩ := piElim (B := B') hA u hu c hc h a ha'
  zapply inhWk hX hA e u hu c hc a ha' q hq; zexact hb)

/-- `A × B` is inhabited at `c` iff `A` and `B` are. -/
def andSem (hX : Def X) (hA : Fun X A) (hB : Fun X B) (e : FEq (extF X A) B' (compF B pF)) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c, {In X}⟨c, u⟩ → ({Inh (sigF A B')}⟨c, u⟩ ↔
      {Inh A}⟨c, u⟩ ∧ {Inh B}⟨c, u⟩)) :=
  have hB' : Fun (extF X A) B' :=
    Fun.congr (FEq.symm e) (comp_fun (p_fun hX hA) (p_into hX hA) hB)
  .lem "and.sem" (by
  zintro u hu c hc
  zhave hs := sigSem hX hA hB' u hu c hc
  zhave hw := inhWk hX hA e u hu c hc
  zsplit
  · zintro h
    zobtain ⟨a, ha, q, hq, hb⟩ := hs h
    zsplit
    · zunfold Inh; zexists a; zexact ha
    · zapply hw a ha q hq; zexact hb
  · zintro h
    zobtain ⟨ha, hb⟩ := h
    zunfold Inh at ha
    zobtain ⟨a, ha'⟩ := ha
    zobtain ⟨q, hq⟩ := pairEx c a
    zapply hs
    zexists a; zsplit
    · zexact ha'
    · zexists q; zsplit
      · zexact hq
      · zapply hw a ha' q hq; zexact hb)

/-- `Σ b : 2. ite b A B` is inhabited at `c` iff `A` or `B` is. -/
def orSem (hX : Def X) (hA : Fun X A) (hB : Fun X B) (eA : FEq (extF X BoolF) A' (compF A pF))
    (eB : FEq (extF X BoolF) B' (compF B pF)) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c, {In X}⟨c, u⟩ →
      ({Inh (sigF BoolF (IteF qF A' B'))}⟨c, u⟩ ↔ {Inh A}⟨c, u⟩ ∨ {Inh B}⟨c, u⟩)) :=
  have h2 : Fun X BoolF := Bool_fun _
  have hA' : Fun (extF X BoolF) A' :=
    Fun.congr (FEq.symm eA) (comp_fun (p_fun hX h2) (p_into hX h2) hA)
  have hB' : Fun (extF X BoolF) B' :=
    Fun.congr (FEq.symm eB) (comp_fun (p_fun hX h2) (p_into hX h2) hB)
  have hI : Fun (extF X BoolF) (IteF qF A' B') := ite_fun (q_fun hX h2) hA' hB'
  .lem "or.sem" (by
  zintro u hu c hc
  zhave hs := sigSem hX h2 hI u hu c hc
  zhave wA := inhWk hX h2 eA u hu c hc
  zhave wB := inhWk hX h2 eB u hu c hc
  zobtain ⟨s2, hs2, _⟩ := h2 u hu c hc
  zhave hm := val_mem h2 u hu c hc s2 hs2
  zhave hs2' := hs2
  zunfold BoolF at hs2'
  zunfold Two_def at hs2'
  zsplit
  · zintro h
    zobtain ⟨a, ha, q, hq, hi⟩ := hs h
    zunfold Inh InT at hi
    zobtain ⟨e, s, hs', he⟩ := hi
    zunfold IteF at hs'
    zobtain ⟨v, _, k⟩ := hs'
    zcases k with k k
    · zobtain ⟨_, hAs⟩ := k
      zleft
      zapply wA a ha q hq
      zunfold Inh InT
      zexists e; zexists s; zsplit
      · zexact hAs
      · zexact he
    · zobtain ⟨_, hBs⟩ := k
      zright
      zapply wB a ha q hq
      zunfold Inh InT
      zexists e; zexists s; zsplit
      · zexact hBs
      · zexact he
  · zintro h
    zcases h with k k
    · zobtain ⟨b, hb⟩ := oneEx
      zhave hbm : fml% {InT BoolF}⟨c, b, u⟩
      · zapply hm b; zapply hs2' b; zright; zexact hb
      zobtain ⟨q, hq⟩ := pairEx c b
      zhave k' : fml% {Inh A'}⟨q, u⟩
      · zapply wA b hbm q hq; zexact k
      zunfold Inh InT at k'
      zobtain ⟨e, s, hs', he⟩ := k'
      zapply hs
      zexists b; zsplit
      · zexact hbm
      · zexists q; zsplit
        · zexact hq
        · zunfold Inh InT
          zexists e; zexists s; zsplit
          · zunfold IteF
            zexists b; zsplit
            · zapply sndPair q c b hq b; zrfl
            · zleft; zsplit
              · zexact hb
              · zexact hs'
          · zexact he
    · zobtain ⟨b, hb⟩ := empEx
      zhave hbm : fml% {InT BoolF}⟨c, b, u⟩
      · zapply hm b; zapply hs2' b; zleft; zexact hb
      zobtain ⟨q, hq⟩ := pairEx c b
      zhave k' : fml% {Inh B'}⟨q, u⟩
      · zapply wB b hbm q hq; zexact k
      zunfold Inh InT at k'
      zobtain ⟨e, s, hs', he⟩ := k'
      zapply hs
      zexists b; zsplit
      · zexact hbm
      · zexists q; zsplit
        · zexact hq
        · zunfold Inh InT
          zexists e; zexists s; zsplit
          · zunfold IteF
            zexists b; zsplit
            · zapply sndPair q c b hq b; zrfl
            · zright; zsplit
              · zintro k2; zexact empNotOne b hb k2
              · zexact hs'
          · zexact he)
end

/-! ### The formulas -/

open Arithmetic in
/-- **The bridge**: at a point `c` of `⟦ℕ, …, ℕ⟧` whose variables are related to `ν`, the type
`⟦φ.ty⟧` has an element iff `φ.zfcB ν o` holds. -/
def bridge {n : Nat} : (φ : AFml n) → (ν : Fin n → Nat) → (u o c : Nat) →
    Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n ν c o u} →
      ({Inh (den φ.ty)}⟨c, u⟩ ↔ {φ.zfcB ν o}))
  | .eq t s, ν, u, o, c =>
    have hN : Fun (ctx (ctxN n)) NF := funOf (natG (cN n))
    have ht : Fun (ctx (ctxN n)) (den t.tm) := funTm t.der
    have hs : Fun (ctx (ctxN n)) (den s.tm) := funTm s.der
    have hint := valIn hN (tmInto (proof t.der))
    have he : Thm [] (fml% ∀ u, ∀ c, {Inh (compF IdOp (pairF (den t.tm) (den s.tm)))}⟨c, u⟩ ↔
        ∃ v, {den t.tm}⟨c, v, u⟩ ∧ {den s.tm}⟨c, v, u⟩) := eqSem
    show Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n ν c o u} →
      ({Inh (compF IdOp (pairF (den t.tm) (den s.tm)))}⟨c, u⟩ ↔
        ∃ x, {t.zfc (fun i => ν i + 1) 0} ∧ {s.zfc (fun i => ν i + 1) 0})) by
    zintro hu ho hc hE
    zobtain ⟨y, hy⟩ := ntEx
    zsplit
    · zintro h
      zobtain ⟨v, hv1, hv2⟩ := he u c h
      zobtain ⟨m, hm⟩ := rnSurj o ho y hy v (hint u hu c hc y hy v hv1)
      zexists m; zsplit
      · zhave ih := termBr t ν u o c y v m
        zapply ih hu ho hc hE hy hv1; zexact hm
      · zhave ih := termBr s ν u o c y v m
        zapply ih hu ho hc hE hy hv2; zexact hm
    · zintro h
      zobtain ⟨m, h1, h2⟩ := h
      zobtain ⟨v, hv, _⟩ := ht u hu c hc
      zobtain ⟨v', hv', _⟩ := hs u hu c hc
      zhave r1 : fml% {RN}⟨v, m, o⟩
      · zhave ih := termBr t ν u o c y v m
        zapply ih hu ho hc hE hy hv; zexact h1
      zhave r2 : fml% {RN}⟨v', m, o⟩
      · zhave ih := termBr s ν u o c y v' m
        zapply ih hu ho hc hE hy hv'; zexact h2
      zhave ev := rnUniq o ho v v' m r1 r2
      znorm
      zapply he u c
      zexists v; zsplit
      · zexact hv
      · zrw ev using fml%[w] {den s.tm}⟨c, w, u⟩
        zexact hv'
  | .bot, ν, u, o, c =>
    show Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n ν c o u} →
      ({Inh EmpF}⟨c, u⟩ ↔ ⊥)) by
    zintro _ _ _ _
    zsplit
    · zintro h; zexact botSem u c h
    · zintro h; zexfalso; zexact h
  | .and A B, ν, u, o, c =>
    have hX : Def (ctx (ctxN n)) := defOf (sg (natG (cN n))).1
    have hs := andSem hX (funOf A.tyD) (funOf B.tyD) (wkTy A.tyD B.tyD)
    have ihA := bridge A ν u o c
    have ihB := bridge B ν u o c
    show Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n ν c o u} →
      ({Inh (sigF (den A.ty) (den B.ty.wk))}⟨c, u⟩ ↔ {A.zfcB ν o} ∧ {B.zfcB ν o})) by
    zintro hu ho hc hE
    zhave k := hs u hu c hc
    zhave kA := ihA hu ho hc hE
    zhave kB := ihB hu ho hc hE
    zsplit
    · zintro h
      zobtain ⟨h1, h2⟩ := k h
      zsplit
      · zexact kA h1
      · zexact kB h2
    · zintro h
      zobtain ⟨h1, h2⟩ := h
      zapply k; zsplit
      · zapply kA; zexact h1
      · zapply kB; zexact h2
  | .or A B, ν, u, o, c =>
    have hX : Def (ctx (ctxN n)) := defOf (sg (natG (cN n))).1
    have eA0 : FEq (extF (ctx (ctxN n)) (den Raw.bool)) (den A.ty.wk) (compF (den A.ty) pF) :=
      wkTy (boolG (cN n)) A.tyD
    have eA : FEq (extF (ctx (ctxN n)) BoolF) (den A.ty.wk) (compF (den A.ty) pF) := eA0
    have eB0 : FEq (extF (ctx (ctxN n)) (den Raw.bool)) (den B.ty.wk) (compF (den B.ty) pF) :=
      wkTy (boolG (cN n)) B.tyD
    have eB : FEq (extF (ctx (ctxN n)) BoolF) (den B.ty.wk) (compF (den B.ty) pF) := eB0
    have hs := orSem (X := ctx (ctxN n)) (A := den A.ty) (B := den B.ty) hX (funOf A.tyD)
      (funOf B.tyD) eA eB
    have ihA := bridge A ν u o c
    have ihB := bridge B ν u o c
    show Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n ν c o u} →
      ({Inh (sigF BoolF (IteF qF (den A.ty.wk) (den B.ty.wk)))}⟨c, u⟩ ↔
        {A.zfcB ν o} ∨ {B.zfcB ν o})) by
    zintro hu ho hc hE
    zhave k := hs u hu c hc
    zhave kA := ihA hu ho hc hE
    zhave kB := ihB hu ho hc hE
    zsplit
    · zintro h
      zcases k h with h' h'
      · zleft; zexact kA h'
      · zright; zexact kB h'
    · zintro h
      znorm
      zapply k
      zcases h with h' h'
      · zleft; zapply kA; zexact h'
      · zright; zapply kB; zexact h'
  | .imp A B, ν, u, o, c =>
    have hX : Def (ctx (ctxN n)) := defOf (sg (natG (cN n))).1
    have hI := impIntro hX (funOf A.tyD) (funOf B.tyD) (wkTy A.tyD B.tyD)
    have hE' := impElim hX (funOf A.tyD) (wkTy A.tyD B.tyD)
    have ihA := bridge A ν u o c
    have ihB := bridge B ν u o c
    show Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n ν c o u} →
      ({Inh (piF (den A.ty) (den B.ty.wk))}⟨c, u⟩ ↔ ({A.zfcB ν o} → {B.zfcB ν o}))) by
    zintro hu ho hc hE
    zhave kA := ihA hu ho hc hE
    zhave kB := ihB hu ho hc hE
    zsplit
    · zintro h h1
      zapply kB
      zapply hE' u hu c hc h
      zapply kA; zexact h1
    · zintro h
      zapply hI u hu c hc
      zintro h1
      zapply kB; zapply h; zapply kA; zexact h1
  | .all A, ν, u, o, c =>
    have hX : Def (ctx (ctxN n)) := defOf (sg (natG (cN n))).1
    have hN : Fun (ctx (ctxN n)) NF := funOf (natG (cN n))
    have hA : Fun (extF (ctx (ctxN n)) NF) (den A.ty) := funOf A.tyD
    have hpt : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx (ctxN n))}⟨x, u⟩ → ∀ y, NT⟨y⟩ →
        ∀ a ∈ y, ∀ c, Pair⟨c, x, a⟩ → {In (ctx (ctxN (n + 1)))}⟨c, u⟩) := ptN hX hN
    show Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n ν c o u} →
      ({Inh (piF NF (den A.ty))}⟨c, u⟩ ↔
        ∀ m, m ∈ o → {A.zfcB (vcons 0 fun i => ν i + 1) (o + 1)})) by
    zintro hu ho hc hE
    zobtain ⟨y, hy⟩ := ntEx
    zsplit
    · zintro h m hm
      zobtain ⟨a, ha, hR⟩ := rnTot o ho y hy m hm
      zhave ham : fml% {InT NF}⟨c, a, u⟩
      · zapply natMem hN u hu c hc y hy a; zexact ha
      zobtain ⟨q, hq, hi⟩ := piElim (B := den A.ty) hN u hu c hc h a ham
      zhave hq' : fml% {In (ctx (ctxN (n + 1)))}⟨q, u⟩
      · zexact hpt u hu c hc y hy a ha q hq
      zhave hEq := envExt q c a m o u ν hq hR hE
      zhave k := bridge A (vcons m ν) u o q hu ho hq' hEq
      zapply k; zexact hi
    · zintro h
      -- the axiom of choice, in `piIntro`
      zapply piIntro hX hN hA u hu c hc
      zintro a ha q hq
      zhave hay : fml% a ∈ y
      · zapply natMem hN u hu c hc y hy a; zexact ha
      zobtain ⟨m, hR⟩ := rnSurj o ho y hy a hay
      zhave hm := rnOmega o a m hR
      zhave hq' : fml% {In (ctx (ctxN (n + 1)))}⟨q, u⟩
      · zexact hpt u hu c hc y hy a hay q hq
      zhave hEq := envExt q c a m o u ν hq hR hE
      zhave k := bridge A (vcons m ν) u o q hu ho hq' hEq
      zapply k
      zexact h m hm
  | .ex A, ν, u, o, c =>
    have hX : Def (ctx (ctxN n)) := defOf (sg (natG (cN n))).1
    have hN : Fun (ctx (ctxN n)) NF := funOf (natG (cN n))
    have hA : Fun (extF (ctx (ctxN n)) NF) (den A.ty) := funOf A.tyD
    have hpt : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In (ctx (ctxN n))}⟨x, u⟩ → ∀ y, NT⟨y⟩ →
        ∀ a ∈ y, ∀ c, Pair⟨c, x, a⟩ → {In (ctx (ctxN (n + 1)))}⟨c, u⟩) := ptN hX hN
    show Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n ν c o u} →
      ({Inh (sigF NF (den A.ty))}⟨c, u⟩ ↔
        ∃ m, m ∈ o ∧ {A.zfcB (vcons 0 fun i => ν i + 1) (o + 1)})) by
    zintro hu ho hc hE
    zobtain ⟨y, hy⟩ := ntEx
    zhave hs := sigSem hX hN hA u hu c hc
    zsplit
    · zintro h
      zobtain ⟨a, ha, q, hq, hi⟩ := hs h
      zhave hay : fml% a ∈ y
      · zapply natMem hN u hu c hc y hy a; zexact ha
      zobtain ⟨m, hR⟩ := rnSurj o ho y hy a hay
      zhave hm := rnOmega o a m hR
      zhave hq' : fml% {In (ctx (ctxN (n + 1)))}⟨q, u⟩
      · zexact hpt u hu c hc y hy a hay q hq
      zhave hEq := envExt q c a m o u ν hq hR hE
      zhave k := bridge A (vcons m ν) u o q hu ho hq' hEq
      zexists m; zsplit
      · zexact hm
      · zapply k; zexact hi
    · zintro h
      zobtain ⟨m, hm, hφ⟩ := h
      zobtain ⟨a, ha, hR⟩ := rnTot o ho y hy m hm
      zhave ham : fml% {InT NF}⟨c, a, u⟩
      · zapply natMem hN u hu c hc y hy a; zexact ha
      zobtain ⟨q, hq⟩ := pairEx c a
      zhave hq' : fml% {In (ctx (ctxN (n + 1)))}⟨q, u⟩
      · zexact hpt u hu c hc y hy a ha q hq
      zhave hEq := envExt q c a m o u ν hq hR hE
      zhave k := bridge A (vcons m ν) u o q hu ho hq' hEq
      zapply hs
      zexists a; zsplit
      · zexact ham
      · zexists q; zsplit
        · zexact hq
        · zapply k; zexact hφ

end TTinZFC.Bridge
