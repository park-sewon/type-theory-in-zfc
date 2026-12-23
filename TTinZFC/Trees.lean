import TTinZFC.Lib
/-!
# Well-founded trees, in ZFC

A path is a set of pairs `⟨n, y⟩`. A tree is a set of paths: `sup a f` (`Sup`) has the path
`{⟨1, a⟩}` (`Lab`), and for each path `p` of `f(b)` the path `b :: p`, which is
`{⟨0, b⟩} ∪ {⟨n+1, y⟩ | ⟨n, y⟩ ∈ p}` (`Cons`). For a family `K` of sets (the branchings `K(a)` of
the labels `a`), the trees (`Wt`) are the elements of every set closed under `sup` (`Closed`). If
`N` is inductive and `M` contains the labels and the branches, `𝒫𝒫(N × M)` is closed under
`sup` (`closedPP`); so the trees form a set (`wEx`) without ordinals, also for large `K`.

The lemmas: the set of trees exists (`wEx`), it is closed under `sup` (`wClosed`, `supEx`), `sup`
is injective (`supInj`), induction (`wInd`), and the function defined by recursion is unique
(`recUniq`) and exists (`recStep`, `recEx`). A value of the recursion (`ValT`) is given by an
attempt (`AttT`): a set of pairs `⟨w, v⟩`, each computed by the step from pairs in the same set.
The recursion depends only on the values of the step (`valCongr`).
-/

namespace TTinZFC.Lib
open Fml Tac

variable {Γ : List Fml}

/-! ### Definitions -/

/-- `p` is a set of pairs. -/
def Rel : F 1 := ⟨fml%[p] ∀ z ∈ p, ∃ n, ∃ y, Pair⟨z, n, y⟩, by fbd⟩
/-- `q = {⟨1, a⟩}`. -/
def Lab : F 2 := ⟨fml%[q, a] ∀ z, z ∈ q ↔ ∃ o, One⟨o⟩ ∧ Pair⟨z, o, a⟩, by fbd⟩
/-- `c = {⟨0, b⟩} ∪ {⟨n+1, y⟩ | ⟨n, y⟩ ∈ p}`. -/
def Cons : F 3 := ⟨fml%[c, b, p] ∀ z, z ∈ c ↔ (∃ e, Emp⟨e⟩ ∧ Pair⟨z, e, b⟩) ∨
  ∃ r ∈ p, ∃ n, ∃ y, Pair⟨r, n, y⟩ ∧ ∃ m, Suc⟨m, n⟩ ∧ Pair⟨z, m, y⟩, by fbd⟩
/-- `q` is a path of `sup a f`. -/
def SupP : F 3 := ⟨fml%[q, a, f] Lab⟨q, a⟩ ∨ ∃ b, ∃ t, Ap⟨f, b, t⟩ ∧ ∃ p ∈ t, Cons⟨q, b, p⟩, by fbd⟩
/-- `s = sup a f`. -/
def Sup : F 3 := ⟨fml%[s, a, f] ∀ q, q ∈ s ↔ SupP⟨q, a, f⟩, by fbd⟩
/-- `f` is a function from `d` to `y`. -/
def FnTo : F 3 := ⟨fml%[f, d, y] Fn⟨f, d⟩ ∧ ∀ b, ∀ t, Ap⟨f, b, t⟩ → t ∈ y, by fbd⟩
/-- `X` is closed under `sup a f`, for `⟨a, d⟩ ∈ K` and `f : d → X`. -/
def Closed : F 2 := ⟨fml%[X, K] ∀ a, ∀ d, Ap⟨K, a, d⟩ → ∀ f, FnTo⟨f, d, X⟩ → ∀ s, Sup⟨s, a, f⟩ →
  s ∈ X, by fbd⟩
/-- `y` is the set of trees of `K`: the elements of every set closed under `sup`. -/
def Wt : F 2 := ⟨fml%[y, K] ∀ w, w ∈ y ↔ ∀ X, Closed⟨X, K⟩ → w ∈ X, by fbd⟩
/-- `M` contains the labels and the branches of `K`. -/
def BdF : F 2 := ⟨fml%[K, M] ∀ a, ∀ d, Ap⟨K, a, d⟩ → a ∈ M ∧ ∀ b ∈ d, b ∈ M, by fbd⟩
/-- `z ∈ N × M`. -/
def InProd : F 3 := ⟨fml%[z, N, M] ∃ n ∈ N, ∃ m ∈ M, Pair⟨z, n, m⟩, by fbd⟩
/-- `Q = 𝒫(N × M)`. -/
def P1 : F 3 := ⟨fml%[Q, N, M] ∀ p, p ∈ Q ↔ ∀ z ∈ p, InProd⟨z, N, M⟩, by fbd⟩
/-- `X = 𝒫𝒫(N × M)`. -/
def PP : F 3 := ⟨fml%[X, N, M] ∀ w, w ∈ X ↔ ∀ p ∈ w, ∀ z ∈ p, InProd⟨z, N, M⟩, by fbd⟩

theorem Rel_def (p : Nat) : Rel.ap [p] = fml% ∀ z ∈ p, ∃ n, ∃ y, Pair⟨z, n, y⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Rel, zsimp]
theorem Lab_def (q a : Nat) : Lab.ap [q, a] = fml% ∀ z, z ∈ q ↔ ∃ o, One⟨o⟩ ∧ Pair⟨z, o, a⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Lab, zsimp]
theorem Cons_def (c b p : Nat) : Cons.ap [c, b, p] = fml% ∀ z, z ∈ c ↔
    (∃ e, Emp⟨e⟩ ∧ Pair⟨z, e, b⟩) ∨ ∃ r ∈ p, ∃ n, ∃ y, Pair⟨r, n, y⟩ ∧ ∃ m, Suc⟨m, n⟩ ∧
      Pair⟨z, m, y⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Cons, zsimp]
theorem SupP_def (q a f : Nat) : SupP.ap [q, a, f] =
    fml% Lab⟨q, a⟩ ∨ ∃ b, ∃ t, Ap⟨f, b, t⟩ ∧ ∃ p ∈ t, Cons⟨q, b, p⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [SupP, zsimp]
theorem Sup_def (s a f : Nat) : Sup.ap [s, a, f] = fml% ∀ q, q ∈ s ↔ SupP⟨q, a, f⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Sup, zsimp]
theorem FnTo_def (f d y : Nat) :
    FnTo.ap [f, d, y] = fml% Fn⟨f, d⟩ ∧ ∀ b, ∀ t, Ap⟨f, b, t⟩ → t ∈ y := by
  rw [F.ap_def _ _ (by simp)]; simp only [FnTo, zsimp]
theorem Closed_def (X K : Nat) : Closed.ap [X, K] = fml% ∀ a, ∀ d, Ap⟨K, a, d⟩ → ∀ f,
    FnTo⟨f, d, X⟩ → ∀ s, Sup⟨s, a, f⟩ → s ∈ X := by
  rw [F.ap_def _ _ (by simp)]; simp only [Closed, zsimp]
theorem Wt_def (y K : Nat) : Wt.ap [y, K] = fml% ∀ w, w ∈ y ↔ ∀ X, Closed⟨X, K⟩ → w ∈ X := by
  rw [F.ap_def _ _ (by simp)]; simp only [Wt, zsimp]
theorem BdF_def (K M : Nat) :
    BdF.ap [K, M] = fml% ∀ a, ∀ d, Ap⟨K, a, d⟩ → a ∈ M ∧ ∀ b ∈ d, b ∈ M := by
  rw [F.ap_def _ _ (by simp)]; simp only [BdF, zsimp]
theorem InProd_def (z N M : Nat) :
    InProd.ap [z, N, M] = fml% ∃ n ∈ N, ∃ m ∈ M, Pair⟨z, n, m⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [InProd, zsimp]
theorem P1_def (Q N M : Nat) :
    P1.ap [Q, N, M] = fml% ∀ p, p ∈ Q ↔ ∀ z ∈ p, InProd⟨z, N, M⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [P1, zsimp]
theorem PP_def (X N M : Nat) :
    PP.ap [X, N, M] = fml% ∀ w, w ∈ X ↔ ∀ p ∈ w, ∀ z ∈ p, InProd⟨z, N, M⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [PP, zsimp]

/-! ### Functions -/

def apDom : Thm Γ (fml% ∀ f, ∀ d, ∀ b, ∀ t, Fn⟨f, d⟩ → Ap⟨f, b, t⟩ → b ∈ d) := .lem "ap.dom" (by
  zintro f d b t hf ht
  zunfold Ap_def at ht
  zobtain ⟨r, hr, hp⟩ := ht
  zunfold Fn_def at hf
  zobtain ⟨h1, _⟩ := hf
  zobtain ⟨x, hx, y, hxy⟩ := h1 r hr
  zobtain ⟨e, _⟩ := pairInj b t x y r hp hxy
  zrw ← e using fml%[v] v ∈ d
  zexact hx)

def apUniq : Thm Γ (fml% ∀ f, ∀ d, ∀ b, ∀ t, ∀ t', Fn⟨f, d⟩ → Ap⟨f, b, t⟩ → Ap⟨f, b, t'⟩ →
    t' = t) := .lem "ap.uniq" (by
  zintro f d b t t' hf ht ht'
  zhave hb := apDom f d b t hf ht
  zunfold Fn_def at hf
  zobtain ⟨_, h2⟩ := hf
  zobtain ⟨y, _, hyu⟩ := h2 b hb
  zhave e1 := hyu t ht
  zhave e2 := hyu t' ht'
  ztrans y
  · zexact e2
  · zsymm; zexact e1)

/-- Two functions on `d` with the same values are equal. -/
def fnExt : Thm Γ (fml% ∀ h, ∀ h', ∀ d, Fn⟨h, d⟩ → Fn⟨h', d⟩ →
    (∀ b, ∀ v, Ap⟨h, b, v⟩ → Ap⟨h', b, v⟩) → h = h') := .lem "fn.ext" (by
  zintro h h' d hh hh' hsub
  zhave hh2 := hh
  zunfold Fn_def at hh2
  zobtain ⟨h1, _⟩ := hh2
  zhave hh2' := hh'
  zunfold Fn_def at hh2'
  zobtain ⟨h1', h2'⟩ := hh2'
  zapply setUniq (fml%[r] r ∈ h') h h'
  · zintro r; zsplit
    · zintro hr
      zobtain ⟨b, _, v, hrbv⟩ := h1 r hr
      zhave hap : fml% Ap⟨h, b, v⟩
      · zunfold Ap_def; zexists r; zsplit
        · zexact hr
        · zexact hrbv
      zhave hap' := hsub b v hap
      zunfold Ap_def at hap'
      zobtain ⟨r', hr', hr'p⟩ := hap'
      zhave e := pairUniq b v r r' hrbv hr'p
      zrw ← e using fml%[w] w ∈ h'
      zexact hr'
    · zintro hr
      zobtain ⟨b, hb, v, hrbv⟩ := h1' r hr
      zhave hhd := hh
      zunfold Fn_def at hhd
      zobtain ⟨_, h2⟩ := hhd
      zobtain ⟨v0, hv0, _⟩ := h2 b hb
      zhave hap' : fml% Ap⟨h', b, v⟩
      · zunfold Ap_def; zexists r; zsplit
        · zexact hr
        · zexact hrbv
      zhave e := apUniq h' d b v v0 hh' hap' (hsub b v0 hv0)
      zunfold Ap_def at hv0
      zobtain ⟨r0, hr0, hr0p⟩ := hv0
      zhave hr0p' : fml% Pair⟨r0, b, v⟩
      · zrw e using fml%[w] Pair⟨r0, b, w⟩
        zexact hr0p
      zhave e' := pairUniq b v r r0 hrbv hr0p'
      zrw ← e' using fml%[w] w ∈ h
      zexact hr0
  · zintro r; zsplit
    · zintro k; zexact k
    · zintro k; zexact k)

/-- The graph of `φ` on `a` is a function on `a`, with values given by `φ`. -/
def graphFn (φ : Fml) : Thm Γ (fml% ∀ a, ∀ g, (∀ x ∈ a, ∃! y, {φ}⟨x, y⟩) →
    (∀ p, p ∈ g ↔ ∃ x ∈ a, ∃ y, {φ}⟨x, y⟩ ∧ Pair⟨p, x, y⟩) →
    Fn⟨g, a⟩ ∧ ∀ x, ∀ y, Ap⟨g, x, y⟩ ↔ x ∈ a ∧ {φ}⟨x, y⟩) := .lem "graph.fn" (by
  zintro a g hfun hg
  zhave hap : fml% ∀ x, ∀ y, Ap⟨g, x, y⟩ ↔ x ∈ a ∧ {φ}⟨x, y⟩
  · zintro x y; zsplit
    · zintro k
      zunfold Ap_def at k
      zobtain ⟨p, hp, hpxy⟩ := k
      zobtain ⟨x', hx', y', hy', hp'⟩ := hg p hp
      zobtain ⟨e1, e2⟩ := pairInj x y x' y' p hpxy hp'
      zsplit
      · zrw ← e1 using fml%[v] v ∈ a
        zexact hx'
      · zrw ← e1 using fml%[v] {φ}⟨v, y⟩
        zrw ← e2 using fml%[v] {φ}⟨x', v⟩
        zexact hy'
    · zintro k
      zobtain ⟨hx, hy⟩ := k
      zobtain ⟨p, hp⟩ := pairEx x y
      zunfold Ap_def
      zexists p; zsplit
      · zapply hg p
        zexists x; zsplit
        · zexact hx
        · zexists y; zsplit
          · zexact hy
          · zexact hp
      · zexact hp
  zsplit
  · zunfold Fn_def; zsplit
    · zintro p hp
      zobtain ⟨x, hx, y, _, hp'⟩ := hg p hp
      zexists x; zsplit
      · zexact hx
      · zexists y; zexact hp'
    · zintro x hx
      zobtain ⟨y, hy, hyu⟩ := hfun x hx
      zexists y; zsplit
      · zapply hap x y; zsplit
        · zexact hx
        · zexact hy
      · zintro y' k
        zobtain ⟨_, k'⟩ := hap x y' k
        zexact hyu y' k'
  · zexact hap)

/-! ### Successor -/

def sucEx : Thm Γ (fml% ∀ n, ∃ m, Suc⟨m, n⟩) := .lem "suc.ex" (by
  zintro n
  zobtain ⟨s, hs⟩ := upEx n n
  zobtain ⟨m, hm⟩ := un2Ex n s
  zexists m
  zunfold Suc_def
  zunfold Un2_def at hm
  zintro z; zsplit
  · zintro hz
    zcases hm z hz with k k
    · zleft; zexact k
    · zright; zcases upCases n n s z hs k with e e <;> zexact e
  · zintro k
    zapply hm z
    zcases k with k k
    · zleft; zexact k
    · zright
      zrw ← k using fml%[v] v ∈ s
      zexact upMemL n n s hs)

def sucUniq : Thm Γ (fml% ∀ m, ∀ m', ∀ n, Suc⟨m, n⟩ → Suc⟨m', n⟩ → m = m') := .lem "suc.uniq" (by
  zintro m m' n h h'
  zunfold Suc_def at h
  zunfold Suc_def at h'
  zexact setUniq (fml%[z] z ∈ n ∨ z = n) m m' h h')

/-- `n + 1 = n' + 1` implies `n = n'`, by Foundation on `{n, n'}`. -/
def sucInj : Thm Γ (fml% ∀ m, ∀ n, ∀ n', Suc⟨m, n⟩ → Suc⟨m, n'⟩ → n = n') := .lem "suc.inj" (by
  zintro m n n' h h'
  zunfold Suc_def at h
  zunfold Suc_def at h'
  zbycontra ne
  zhave hnm : fml% n ∈ m
  · zapply h n; zright; zrfl
  zhave hn'm : fml% n' ∈ m
  · zapply h' n'; zright; zrfl
  zhave hnn' : fml% n ∈ n'
  · zcases h' n hnm with k k
    · zexact k
    · zexfalso; zexact ne k
  zhave hn'n : fml% n' ∈ n
  · zcases h n' hn'm with k k
    · zexact k
    · zexfalso; zapply ne; zsymm; zexact k
  zobtain ⟨p, hp⟩ := upEx n n'
  zhave hne : fml% ∃ z, z ∈ p
  · zexists n; zexact upMemL n n' p hp
  zhave fd := Thm.ax .found [p]
  zobtain ⟨x, hxp, hx⟩ := fd hne
  zcases upCases n n' p x hp hxp with e e
  · zapply hx n'
    · zrw ← e using fml%[v] n' ∈ v
      zexact hn'n
    · zexact upMemR n n' p hp
  · zapply hx n
    · zrw ← e using fml%[v] n ∈ v
      zexact hnn'
    · zexact upMemL n n' p hp)

def sucNotEmp : Thm Γ (fml% ∀ m, ∀ n, Suc⟨m, n⟩ → Emp⟨m⟩ → ⊥) := .lem "suc.notEmp" (by
  zintro m n h he
  zunfold Suc_def at h
  zunfold Emp_def at he
  zapply he n
  zapply h n; zright; zrfl)

def oneSuc : Thm Γ (fml% ∀ e, ∀ o, Emp⟨e⟩ → Suc⟨o, e⟩ → One⟨o⟩) := .lem "one.suc" (by
  zintro e o he ho
  zunfold Suc_def at ho
  zunfold One_def
  zintro z; zsplit
  · zintro hz
    zcases ho z hz with k k
    · zexfalso
      zunfold Emp_def at he
      zexact he z k
    · zrw ← k using fml%[v] Emp⟨v⟩
      zexact he
  · zintro hz
    zapply ho z; zright
    zexact empUniq z e hz he)

/-! ### Labels and paths -/

def labEx : Thm Γ (fml% ∀ a, ∃ q, Lab⟨q, a⟩) := .lem "lab.ex" (by
  zintro a
  zobtain ⟨o, ho⟩ := oneEx
  zobtain ⟨r, hr⟩ := pairEx o a
  zobtain ⟨q, hq⟩ := upEx r r
  zexists q
  zunfold Lab_def
  zintro z; zsplit
  · zintro hz
    zexists o; zsplit
    · zexact ho
    · zcases upCases r r q z hq hz with e e <;> (zrw ← e using fml%[v] Pair⟨v, o, a⟩; zexact hr)
  · zintro k
    zobtain ⟨o', ho', hz⟩ := k
    zhave e1 := oneUniq o' o ho' ho
    zhave hz' : fml% Pair⟨z, o, a⟩
    · zrw e1 using fml%[v] Pair⟨z, v, a⟩
      zexact hz
    zhave e2 := pairUniq o a z r hz' hr
    zrw ← e2 using fml%[v] v ∈ q
    zexact upMemL r r q hq)

def labInj : Thm Γ (fml% ∀ q, ∀ a, ∀ a', Lab⟨q, a⟩ → Lab⟨q, a'⟩ → a = a') := .lem "lab.inj" (by
  zintro q a a' h h'
  zobtain ⟨o, ho⟩ := oneEx
  zobtain ⟨r, hr⟩ := pairEx o a
  zunfold Lab_def at h
  zunfold Lab_def at h'
  zhave hrq : fml% r ∈ q
  · zapply h r; zexists o; zsplit
    · zexact ho
    · zexact hr
  zobtain ⟨o', _, hr'⟩ := h' r hrq
  zobtain ⟨_, e⟩ := pairInj o a o' a' r hr hr'
  zexact e)

/-- A label is not a path `b :: p`: `⟨0, b⟩ ≠ ⟨1, a⟩`. -/
def labCons : Thm Γ (fml% ∀ q, ∀ a, ∀ b, ∀ p, Lab⟨q, a⟩ → Cons⟨q, b, p⟩ → ⊥) := .lem "lab.cons" (by
  zintro q a b p h h'
  zobtain ⟨e, he⟩ := empEx
  zobtain ⟨r, hr⟩ := pairEx e b
  zunfold Cons_def at h'
  zunfold Lab_def at h
  zhave hrq : fml% r ∈ q
  · zapply h' r; zleft; zexists e; zsplit
    · zexact he
    · zexact hr
  zobtain ⟨o, ho, hr'⟩ := h r hrq
  zobtain ⟨e1, _⟩ := pairInj e b o a r hr hr'
  zapply empNotOne o
  · zrw e1 using fml%[v] Emp⟨v⟩
    zexact he
  · zexact ho)

/-- `b :: p` exists for a set of pairs `p`, by Replacement. -/
def consEx : Thm Γ (fml% ∀ b, ∀ p, Rel⟨p⟩ → ∃ c, Cons⟨c, b, p⟩) := .lem "cons.ex" (by
  zintro b p hp
  zunfold Rel_def at hp
  zhave hfun : fml% ∀ r ∈ p, ∃! z, ∃ n, ∃ y, Pair⟨r, n, y⟩ ∧ ∃ m, Suc⟨m, n⟩ ∧ Pair⟨z, m, y⟩
  · zintro r hr
    zobtain ⟨n, y, hny⟩ := hp r hr
    zobtain ⟨m, hm⟩ := sucEx n
    zobtain ⟨z, hz⟩ := pairEx m y
    zexists z; zsplit
    · zexists n; zexists y; zsplit
      · zexact hny
      · zexists m; zsplit
        · zexact hm
        · zexact hz
    · zintro z' k
      zobtain ⟨n', y', hny', m', hm', hz'⟩ := k
      zobtain ⟨e1, e2⟩ := pairInj n y n' y' r hny hny'
      zhave hm'' : fml% Suc⟨m', n⟩
      · zrw ← e1 using fml%[v] Suc⟨m', v⟩
        zexact hm'
      zhave e3 := sucUniq m' m n hm'' hm
      zapply pairUniq m y z' z
      · zrw e3 using fml%[v] Pair⟨z', v, y⟩
        zrw ← e2 using fml%[v] Pair⟨z', m', v⟩
        zexact hz'
      · zexact hz
  zobtain ⟨i, hi⟩ :=
    image (fml%[r, z] ∃ n, ∃ y, Pair⟨r, n, y⟩ ∧ ∃ m, Suc⟨m, n⟩ ∧ Pair⟨z, m, y⟩) p hfun
  zobtain ⟨e, he⟩ := empEx
  zobtain ⟨r0, hr0⟩ := pairEx e b
  zobtain ⟨s, hs⟩ := upEx r0 r0
  zobtain ⟨c, hc⟩ := un2Ex s i
  zexists c
  zunfold Cons_def
  zunfold Un2_def at hc
  zintro z; zsplit
  · zintro hz
    zcases hc z hz with k k
    · zleft; zexists e; zsplit
      · zexact he
      · zcases upCases r0 r0 s z hs k with q q <;> (zrw ← q using fml%[v] Pair⟨v, e, b⟩; zexact hr0)
    · zright; zexact hi z k
  · zintro k
    zapply hc z
    zcases k with k k
    · zleft
      zobtain ⟨e', he', hz⟩ := k
      zhave q1 := empUniq e' e he' he
      zhave hz' : fml% Pair⟨z, e, b⟩
      · zrw q1 using fml%[v] Pair⟨z, v, b⟩
        zexact hz
      zhave q2 := pairUniq e b z r0 hz' hr0
      zrw ← q2 using fml%[v] v ∈ s
      zexact upMemL r0 r0 s hs
    · zright; zapply hi z; zexact k)

def consHalf : Thm Γ (fml% ∀ c, ∀ b, ∀ p, ∀ b', ∀ p', Cons⟨c, b, p⟩ → Cons⟨c, b', p'⟩ → Rel⟨p⟩ →
    ∀ z ∈ p, z ∈ p') := .lem "cons.half" (by
  zintro c b p b' p' h h' hp z hz
  zunfold Rel_def at hp
  zobtain ⟨n, y, hzny⟩ := hp z hz
  zobtain ⟨m, hm⟩ := sucEx n
  zobtain ⟨w, hw⟩ := pairEx m y
  zunfold Cons_def at h
  zunfold Cons_def at h'
  zhave hwc : fml% w ∈ c
  · zapply h w; zright; zexists z; zsplit
    · zexact hz
    · zexists n; zexists y; zsplit
      · zexact hzny
      · zexists m; zsplit
        · zexact hm
        · zexact hw
  zcases h' w hwc with k k
  · zobtain ⟨e, he, hwe⟩ := k
    zobtain ⟨e1, _⟩ := pairInj m y e b' w hw hwe
    zexfalso
    zapply sucNotEmp m n hm
    zrw ← e1 using fml%[v] Emp⟨v⟩
    zexact he
  · zobtain ⟨r, hr, n', y', hr', m', hm', hw'⟩ := k
    zobtain ⟨e1, e2⟩ := pairInj m y m' y' w hw hw'
    zhave hmn' : fml% Suc⟨m, n'⟩
    · zrw ← e1 using fml%[v] Suc⟨v, n'⟩
      zexact hm'
    zhave e3 := sucInj m n n' hm hmn'
    zhave e4 : fml% z = r
    · zapply pairUniq n y z r
      · zexact hzny
      · zrw ← e3 using fml%[v] Pair⟨r, v, y⟩
        zrw ← e2 using fml%[v] Pair⟨r, n', v⟩
        zexact hr'
    zrw ← e4 using fml%[v] v ∈ p'
    zexact hr)

/-- `b :: p = b' :: p'` implies `b = b'` and `p = p'`, for sets of pairs `p`, `p'`. -/
def consInj : Thm Γ (fml% ∀ c, ∀ b, ∀ p, ∀ b', ∀ p', Cons⟨c, b, p⟩ → Cons⟨c, b', p'⟩ → Rel⟨p⟩ →
    Rel⟨p'⟩ → b = b' ∧ p = p') := .lem "cons.inj" (by
  zintro c b p b' p' h h' hp hp'
  zsplit
  · zobtain ⟨e, he⟩ := empEx
    zobtain ⟨w, hw⟩ := pairEx e b
    zhave h1 := h
    zhave h2 := h'
    zunfold Cons_def at h1
    zunfold Cons_def at h2
    zhave hwc : fml% w ∈ c
    · zapply h1 w; zleft; zexists e; zsplit
      · zexact he
      · zexact hw
    zcases h2 w hwc with k k
    · zobtain ⟨e', _, hwe'⟩ := k
      zobtain ⟨_, q⟩ := pairInj e b e' b' w hw hwe'
      zexact q
    · zobtain ⟨r, _, n', y', _, m', hm', hw'⟩ := k
      zobtain ⟨q, _⟩ := pairInj e b m' y' w hw hw'
      zexfalso
      zapply sucNotEmp m' n' hm'
      zrw q using fml%[v] Emp⟨v⟩
      zexact he
  · zapply setUniq (fml%[z] z ∈ p') p p'
    · zintro z; zsplit
      · zintro k; zexact consHalf c b p b' p' h h' hp z k
      · zintro k; zexact consHalf c b' p' b p h' h hp' z k
    · zintro z; zsplit
      · zintro k; zexact k
      · zintro k; zexact k)

/-! ### A set closed under `sup` -/

/-- There is an inductive set. -/
def indEx : Thm Γ (fml% ∃ w, Ind⟨w⟩) := .lem "ind.ex" (by
  zhave ax := Thm.ax .inf []
  zunfold fEmp fSuc at ax
  zunfold Ind_def Emp_def Suc_def
  zexact ax)

def oneIn : Thm Γ (fml% ∀ N, Ind⟨N⟩ → ∃ o ∈ N, One⟨o⟩) := .lem "one.in" (by
  zintro N hN
  zunfold Ind_def at hN
  zobtain ⟨⟨e, heN, he⟩, hs⟩ := hN
  zobtain ⟨o, hoN, ho⟩ := hs e heN
  zexists o; zsplit
  · zexact hoN
  · zexact oneSuc e o he ho)

/-- A bound for the labels and the branches: `⋃⋃K ∪ ⋃⋃⋃K`. -/
def bdEx : Thm Γ (fml% ∀ K, ∃ M, BdF⟨K, M⟩) := .lem "bd.ex" (by
  zintro K
  zobtain ⟨d1, hd1⟩ := Thm.ax .union [K]
  zobtain ⟨d2, hd2⟩ := Thm.ax .union [d1]
  zobtain ⟨d3, hd3⟩ := Thm.ax .union [d2]
  zobtain ⟨M, hM⟩ := un2Ex d2 d3
  zexists M
  zunfold BdF_def
  zunfold Un2_def at hM
  zintro a d had
  zunfold Ap_def at had
  zobtain ⟨q, hqK, hq⟩ := had
  zobtain ⟨t, ht⟩ := upEx a d
  zhave htq : fml% t ∈ q
  · zunfold Pair_def at hq
    zapply hq t; zright; zexact ht
  zhave htd1 : fml% t ∈ d1
  · zapply hd1 t; zexists q; zsplit
    · zexact hqK
    · zexact htq
  zhave hdd2 : fml% d ∈ d2
  · zapply hd2 d; zexists t; zsplit
    · zexact htd1
    · zexact upMemR a d t ht
  zsplit
  · zapply hM a; zleft
    zapply hd2 a; zexists t; zsplit
    · zexact htd1
    · zexact upMemL a d t ht
  · zintro b hb
    zapply hM b; zright
    zapply hd3 b; zexists d; zsplit
    · zexact hdd2
    · zexact hb)

def p1Of : Thm Γ (fml% ∀ N, ∀ M, ∀ c, ∀ Q, Prod⟨c, N, M⟩ → Pow⟨Q, c⟩ → P1⟨Q, N, M⟩) :=
  .lem "p1.of" (by
  zintro N M c Q hc hQ
  zunfold P1_def
  zunfold Pow_def at hQ
  zunfold Prod_def at hc
  zintro p; zsplit
  · zintro hp z hz
    zhave k := hQ p hp
    zunfold Sub_def at k
    zunfold InProd_def
    zexact hc z (k z hz)
  · zintro hp
    zapply hQ p
    zunfold Sub_def
    zintro z hz
    zapply hc z
    zhave k := hp z hz
    zunfold InProd_def at k
    zexact k)

def ppOf : Thm Γ (fml% ∀ N, ∀ M, ∀ c, ∀ Q, ∀ X, Prod⟨c, N, M⟩ → Pow⟨Q, c⟩ → Pow⟨X, Q⟩ →
    PP⟨X, N, M⟩) := .lem "pp.of" (by
  zintro N M c Q X hc hQ hX
  zhave hq := p1Of N M c Q hc hQ
  zunfold P1_def at hq
  zunfold PP_def
  zunfold Pow_def at hX
  zintro w; zsplit
  · zintro hw p hp
    zhave k := hX w hw
    zunfold Sub_def at k
    zexact hq p (k p hp)
  · zintro hw
    zapply hX w
    zunfold Sub_def
    zintro p hp
    zapply hq p
    zexact hw p hp)

def p1Ex : Thm Γ (fml% ∀ N, ∀ M, ∃ Q, P1⟨Q, N, M⟩) := .lem "p1.ex" (by
  zintro N M
  zobtain ⟨c, hc⟩ := prodEx N M
  zobtain ⟨Q, hQ⟩ := powEx c
  zexists Q; zexact p1Of N M c Q hc hQ)

def ppEx : Thm Γ (fml% ∀ N, ∀ M, ∃ X, PP⟨X, N, M⟩) := .lem "pp.ex" (by
  zintro N M
  zobtain ⟨c, hc⟩ := prodEx N M
  zobtain ⟨Q, hQ⟩ := powEx c
  zobtain ⟨X, hX⟩ := powEx Q
  zexists X; zexact ppOf N M c Q X hc hQ hX)

/-- `𝒫𝒫(N × M) ∈ u` for `N, M ∈ u`. -/
def ppU : Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∀ N ∈ u, ∀ M ∈ u, ∃ X ∈ u, PP⟨X, N, M⟩) := .lem "pp.U" (by
  zintro u hu N hN M hM
  zobtain ⟨c, hc⟩ := prodEx N M
  zhave hcu := guProd u hu N hN M hM c hc
  zobtain ⟨Q, hQu, hQ⟩ := guPow u hu c hcu
  zobtain ⟨X, hXu, hX⟩ := guPow u hu Q hQu
  zexists X; zsplit
  · zexact hXu
  · zexact ppOf N M c Q X hc hQ hX)

/-- The paths of `sup a f` are subsets of `N × M`, if those of the values of `f` are. -/
def supPaths : Thm Γ (fml% ∀ N, ∀ M, ∀ K, Ind⟨N⟩ → BdF⟨K, M⟩ → ∀ a, ∀ d, Ap⟨K, a, d⟩ → ∀ f,
    Fn⟨f, d⟩ → (∀ b, ∀ t, Ap⟨f, b, t⟩ → ∀ p ∈ t, ∀ z ∈ p, InProd⟨z, N, M⟩) → ∀ q,
    SupP⟨q, a, f⟩ → ∀ z ∈ q, InProd⟨z, N, M⟩) := .lem "sup.paths" (by
  zintro N M K hN hM a d had f hf hv q hq z hz
  zunfold BdF_def at hM
  zobtain ⟨haM, hdM⟩ := hM a d had
  zunfold SupP_def at hq
  zunfold InProd_def
  zcases hq with k k
  · zunfold Lab_def at k
    zobtain ⟨o, ho, hz'⟩ := k z hz
    zobtain ⟨o', ho'N, ho'⟩ := oneIn N hN
    zhave e := oneUniq o o' ho ho'
    zexists o; zsplit
    · zrw ← e using fml%[v] v ∈ N
      zexact ho'N
    · zexists a; zsplit
      · zexact haM
      · zexact hz'
  · zobtain ⟨b, t, hbt, p, hpt, hc⟩ := k
    zunfold Cons_def at hc
    zcases hc z hz with k' k'
    · zobtain ⟨e, he, hze⟩ := k'
      zunfold Ind_def at hN
      zobtain ⟨⟨e', he'N, he'⟩, _⟩ := hN
      zhave q1 := empUniq e e' he he'
      zexists e; zsplit
      · zrw ← q1 using fml%[v] v ∈ N
        zexact he'N
      · zexists b; zsplit
        · zapply hdM b; zexact apDom f d b t hf hbt
        · zexact hze
    · zobtain ⟨r, hr, n, y, hrny, m, hm, hzmy⟩ := k'
      zhave k2 := hv b t hbt p hpt r hr
      zunfold InProd_def at k2
      zobtain ⟨n', hn'N, y', hy'M, hr'⟩ := k2
      zobtain ⟨q1, q2⟩ := pairInj n y n' y' r hrny hr'
      zunfold Ind_def at hN
      zobtain ⟨_, hsN⟩ := hN
      zobtain ⟨m', hm'N, hm'⟩ := hsN n' hn'N
      zhave hmn' : fml% Suc⟨m, n'⟩
      · zrw q1 using fml%[v] Suc⟨m, v⟩
        zexact hm
      zhave q3 := sucUniq m m' n' hmn' hm'
      zexists m; zsplit
      · zrw ← q3 using fml%[v] v ∈ N
        zexact hm'N
      · zexists y; zsplit
        · zrw ← q2 using fml%[v] v ∈ M
          zexact hy'M
        · zexact hzmy)

/-- `𝒫𝒫(N × M)` is closed under `sup`. -/
def closedPP : Thm Γ (fml% ∀ N, ∀ M, ∀ K, ∀ X, Ind⟨N⟩ → BdF⟨K, M⟩ → PP⟨X, N, M⟩ →
    Closed⟨X, K⟩) := .lem "closed.pp" (by
  zintro N M K X hN hM hX
  zunfold Closed_def
  zintro a d had f hf s hs
  zunfold FnTo_def at hf
  zobtain ⟨hfn, hfX⟩ := hf
  zunfold PP_def at hX
  zhave hv : fml% ∀ b, ∀ t, Ap⟨f, b, t⟩ → ∀ p ∈ t, ∀ z ∈ p, InProd⟨z, N, M⟩
  · zintro b t hbt
    zexact hX t (hfX b t hbt)
  zapply hX s
  zintro q hq
  zunfold Sup_def at hs
  zexact supPaths N M K hN hM a d had f hfn hv q (hs q hq))

/-! ### The set of trees -/

/-- **The set of trees exists**: a subset of `𝒫𝒫(N × M)`, by Separation. -/
def wEx : Thm Γ (fml% ∀ K, ∃ y, Wt⟨y, K⟩) := .lem "w.ex" (by
  zintro K
  zobtain ⟨N, hN⟩ := indEx
  zobtain ⟨M, hM⟩ := bdEx K
  zobtain ⟨X, hX⟩ := ppEx N M
  zhave hXc := closedPP N M K X hN hM hX
  zobtain ⟨y, hy⟩ := Thm.ax (.sep (fml%[w] ∀ Z, Closed⟨Z, K⟩ → w ∈ Z)) [X]
  zexists y
  zunfold Wt_def
  zintro w; zsplit
  · zintro hw
    zobtain ⟨_, k⟩ := hy w hw
    zexact k
  · zintro k
    zapply hy w; zsplit
    · zexact k X hXc
    · zexact k)

def wUniq : Thm Γ (fml% ∀ K, ∀ y, ∀ y', Wt⟨y, K⟩ → Wt⟨y', K⟩ → y' = y) := .lem "w.uniq" (by
  zintro K y y' h h'
  zunfold Wt_def at h
  zunfold Wt_def at h'
  zexact setUniq (fml%[w] ∀ Z, Closed⟨Z, K⟩ → w ∈ Z) y' y h' h)

/-- The trees are in every closed set. -/
def wSub : Thm Γ (fml% ∀ K, ∀ y, ∀ Z, Wt⟨y, K⟩ → Closed⟨Z, K⟩ → ∀ w ∈ y, w ∈ Z) :=
  .lem "w.sub" (by
  zintro K y Z hy hZ w hw
  zunfold Wt_def at hy
  zexact hy w hw Z hZ)

/-- **Closure under `sup`.** -/
def wClosed : Thm Γ (fml% ∀ K, ∀ y, Wt⟨y, K⟩ → Closed⟨y, K⟩) := .lem "w.closed" (by
  zintro K y hy
  zunfold Closed_def
  zintro a d had f hf s hs
  zhave hy2 := hy
  zunfold Wt_def at hy2
  zapply hy2 s
  zintro Z hZ
  zhave hZ2 := hZ
  zunfold Closed_def at hZ2
  zhave hfZ : fml% FnTo⟨f, d, Z⟩
  · zunfold FnTo_def
    zunfold FnTo_def at hf
    zobtain ⟨hfn, hfy⟩ := hf
    zsplit
    · zexact hfn
    · zintro b t hbt
      zexact wSub K y Z hy hZ t (hfy b t hbt)
  zexact hZ2 a d had f hfZ s hs)

/-- **Induction** on trees, for a formula `φ`. -/
def wInd (φ : Fml) : Thm Γ (fml% ∀ K, ∀ y, Wt⟨y, K⟩ → (∀ a, ∀ d, Ap⟨K, a, d⟩ → ∀ f,
    FnTo⟨f, d, y⟩ → (∀ b, ∀ t, Ap⟨f, b, t⟩ → {φ}⟨t⟩) → ∀ s, Sup⟨s, a, f⟩ → {φ}⟨s⟩) →
    ∀ w ∈ y, {φ}⟨w⟩) := .lem "w.ind" (by
  zintro K y hy hstep w hw
  zobtain ⟨Z, hZ⟩ := Thm.ax (.sep (fml%[v] {φ}⟨v⟩)) [y]
  zhave hZc : fml% Closed⟨Z, K⟩
  · zunfold Closed_def
    zintro a d had f hf s hs
    zunfold FnTo_def at hf
    zobtain ⟨hfn, hfZ⟩ := hf
    zhave hfy : fml% FnTo⟨f, d, y⟩
    · zunfold FnTo_def; zsplit
      · zexact hfn
      · zintro b t hbt
        zobtain ⟨k, _⟩ := hZ t (hfZ b t hbt)
        zexact k
    zhave hrec : fml% ∀ b, ∀ t, Ap⟨f, b, t⟩ → {φ}⟨t⟩
    · zintro b t hbt
      zobtain ⟨_, k⟩ := hZ t (hfZ b t hbt)
      zexact k
    zapply hZ s; zsplit
    · zhave hyc := wClosed K y hy
      zunfold Closed_def at hyc
      zexact hyc a d had f hfy s hs
    · zexact hstep a d had f hfy hrec s hs
  zhave k := wSub K y Z hy hZc w hw
  zobtain ⟨_, k'⟩ := hZ w k
  zexact k')

/-- A tree is a nonempty set of sets of pairs. -/
def wRel : Thm Γ (fml% ∀ K, ∀ y, Wt⟨y, K⟩ → ∀ w ∈ y, (∃ q, q ∈ w) ∧ ∀ q ∈ w, Rel⟨q⟩) :=
  .lem "w.rel" (by
  zintro K y hy
  zapply wInd (fml%[w] (∃ q, q ∈ w) ∧ ∀ q ∈ w, Rel⟨q⟩) K y hy
  zintro a d had f hf hih s hs
  zunfold Sup_def at hs
  zsplit
  · zobtain ⟨q, hq⟩ := labEx a
    zexists q
    zapply hs q; zunfold SupP_def; zleft; zexact hq
  · zintro q hq
    zhave k := hs q hq
    zunfold SupP_def at k
    zunfold Rel_def
    zintro z hz
    zcases k with k k
    · zunfold Lab_def at k
      zobtain ⟨o, _, hz'⟩ := k z hz
      zexists o; zexists a; zexact hz'
    · zobtain ⟨b, t, hbt, p, hpt, hc⟩ := k
      zunfold Cons_def at hc
      zcases hc z hz with k' k'
      · zobtain ⟨e, _, hze⟩ := k'
        zexists e; zexists b; zexact hze
      · zobtain ⟨r, _, n, y', _, m, _, hzm⟩ := k'
        zexists m; zexists y'; zexact hzm)

/-- `sup a f` exists for `f : K(a) → W`: a subset of `𝒫(N × M)`. -/
def supEx : Thm Γ (fml% ∀ K, ∀ y, Wt⟨y, K⟩ → ∀ a, ∀ d, Ap⟨K, a, d⟩ → ∀ f, FnTo⟨f, d, y⟩ →
    ∃ s, Sup⟨s, a, f⟩) := .lem "sup.ex" (by
  zintro K y hy a d had f hf
  zobtain ⟨N, hN⟩ := indEx
  zobtain ⟨M, hM⟩ := bdEx K
  zobtain ⟨X, hX⟩ := ppEx N M
  zhave hXc := closedPP N M K X hN hM hX
  zobtain ⟨Q, hQ⟩ := p1Ex N M
  zunfold P1_def at hQ
  zunfold FnTo_def at hf
  zobtain ⟨hfn, hfy⟩ := hf
  zhave hv : fml% ∀ b, ∀ t, Ap⟨f, b, t⟩ → ∀ p ∈ t, ∀ z ∈ p, InProd⟨z, N, M⟩
  · zintro b t hbt
    zhave htX := wSub K y X hy hXc t (hfy b t hbt)
    zunfold PP_def at hX
    zexact hX t htX
  zobtain ⟨s, hs⟩ := Thm.ax (.sep (fml%[q] SupP⟨q, a, f⟩)) [Q]
  zexists s
  zunfold Sup_def
  zintro q; zsplit
  · zintro hq
    zobtain ⟨_, k⟩ := hs q hq
    zexact k
  · zintro hq
    zapply hs q; zsplit
    · zapply hQ q
      zexact supPaths N M K hN hM a d had f hfn hv q hq
    · zexact hq)

def supUniq : Thm Γ (fml% ∀ s, ∀ s', ∀ a, ∀ f, Sup⟨s, a, f⟩ → Sup⟨s', a, f⟩ → s' = s) :=
  .lem "sup.uniq" (by
  zintro s s' a f h h'
  zunfold Sup_def at h
  zunfold Sup_def at h'
  zexact setUniq (fml%[q] SupP⟨q, a, f⟩) s' s h' h)

/-! ### `sup` is injective -/

/-- A path `p` of `f(b)` gives the path `b :: p` of `sup a f = sup a' f'`, so `p` is a path of
`f'(b)`. -/
def pathMove : Thm Γ (fml% ∀ K, ∀ y, Wt⟨y, K⟩ → ∀ s, ∀ a, ∀ d, ∀ f, ∀ a', ∀ d', ∀ f',
    FnTo⟨f, d, y⟩ → Sup⟨s, a, f⟩ → FnTo⟨f', d', y⟩ → Sup⟨s, a', f'⟩ →
    ∀ b, ∀ t, Ap⟨f, b, t⟩ → ∀ p ∈ t, ∃ t', Ap⟨f', b, t'⟩ ∧ p ∈ t') := .lem "path.move" (by
  zintro K y hy s a d f a' d' f' hf hs hf' hs' b t hbt p hpt
  zhave hf2 := hf
  zunfold FnTo_def at hf2
  zobtain ⟨_, hfy⟩ := hf2
  zhave hf2' := hf'
  zunfold FnTo_def at hf2'
  zobtain ⟨_, hfy'⟩ := hf2'
  zobtain ⟨_, hrel⟩ := wRel K y hy t (hfy b t hbt)
  zobtain ⟨c, hc⟩ := consEx b p (hrel p hpt)
  zunfold Sup_def at hs
  zunfold Sup_def at hs'
  zhave hcs : fml% c ∈ s
  · zapply hs c; zunfold SupP_def; zright
    zexists b; zexists t; zsplit
    · zexact hbt
    · zexists p; zsplit
      · zexact hpt
      · zexact hc
  zhave k := hs' c hcs
  zunfold SupP_def at k
  zcases k with k k
  · zexfalso; zexact labCons c a' b p k hc
  · zobtain ⟨b', t', hbt', p', hpt', hc'⟩ := k
    zobtain ⟨_, hrel'⟩ := wRel K y hy t' (hfy' b' t' hbt')
    zobtain ⟨e1, e2⟩ := consInj c b p b' p' hc hc' (hrel p hpt) (hrel' p' hpt')
    zexists t'; zsplit
    · zrw ← e1 using fml%[v] Ap⟨f', v, t'⟩
      zexact hbt'
    · zrw ← e2 using fml%[v] v ∈ t'
      zexact hpt')

def supSub : Thm Γ (fml% ∀ K, ∀ y, Wt⟨y, K⟩ → ∀ s, ∀ a, ∀ d, ∀ f, ∀ a', ∀ d', ∀ f',
    FnTo⟨f, d, y⟩ → Sup⟨s, a, f⟩ → FnTo⟨f', d', y⟩ → Sup⟨s, a', f'⟩ → ∀ r ∈ f, r ∈ f') :=
  .lem "sup.sub" (by
  zintro K y hy s a d f a' d' f' hf hs hf' hs' r hr
  zhave hf2 := hf
  zunfold FnTo_def at hf2
  zobtain ⟨hfn, hfy⟩ := hf2
  zhave hfn2 := hfn
  zunfold Fn_def at hfn2
  zobtain ⟨h1, _⟩ := hfn2
  zobtain ⟨b, _, t, hr'⟩ := h1 r hr
  zhave hbt : fml% Ap⟨f, b, t⟩
  · zunfold Ap_def; zexists r; zsplit
    · zexact hr
    · zexact hr'
  zobtain ⟨hne, _⟩ := wRel K y hy t (hfy b t hbt)
  zobtain ⟨p0, hp0⟩ := hne
  zobtain ⟨t', hbt', _⟩ := pathMove K y hy s a d f a' d' f' hf hs hf' hs' b t hbt p0 hp0
  zhave hf2' := hf'
  zunfold FnTo_def at hf2'
  zobtain ⟨hfn', _⟩ := hf2'
  zhave e : fml% t = t'
  · zapply setUniq (fml%[z] z ∈ t') t t'
    · zintro p; zsplit
      · zintro hp
        zobtain ⟨t'', h2, hp2⟩ := pathMove K y hy s a d f a' d' f' hf hs hf' hs' b t hbt p hp
        zhave e' := apUniq f' d' b t' t'' hfn' hbt' h2
        zrw e' using fml%[v] p ∈ v
        zexact hp2
      · zintro hp
        zobtain ⟨t3, h3, hp3⟩ := pathMove K y hy s a' d' f' a d f hf' hs' hf hs b t' hbt' p hp
        zhave e' := apUniq f d b t t3 hfn hbt h3
        zrw e' using fml%[v] p ∈ v
        zexact hp3
    · zintro z; zsplit
      · zintro k; zexact k
      · zintro k; zexact k
  zunfold Ap_def at hbt'
  zobtain ⟨r', hr'f, hr'p⟩ := hbt'
  zhave hr'p' : fml% Pair⟨r', b, t⟩
  · zrw ← e using fml%[v] Pair⟨r', b, v⟩
    zexact hr'p
  zhave e2 := pairUniq b t r r' hr' hr'p'
  zrw ← e2 using fml%[v] v ∈ f'
  zexact hr'f)

/-- **`sup` is injective** on trees. -/
def supInj : Thm Γ (fml% ∀ K, ∀ y, Wt⟨y, K⟩ → ∀ s, ∀ a, ∀ d, ∀ f, ∀ a', ∀ d', ∀ f',
    FnTo⟨f, d, y⟩ → Sup⟨s, a, f⟩ → FnTo⟨f', d', y⟩ → Sup⟨s, a', f'⟩ → a = a' ∧ f = f') :=
  .lem "sup.inj" (by
  zintro K y hy s a d f a' d' f' hf hs hf' hs'
  zsplit
  · zobtain ⟨q, hq⟩ := labEx a
    zhave hs2 := hs
    zunfold Sup_def at hs2
    zhave hs2' := hs'
    zunfold Sup_def at hs2'
    zhave hqs : fml% q ∈ s
    · zapply hs2 q; zunfold SupP_def; zleft; zexact hq
    zhave k := hs2' q hqs
    zunfold SupP_def at k
    zcases k with k k
    · zexact labInj q a a' hq k
    · zobtain ⟨b, t, _, p, _, hc⟩ := k
      zexfalso; zexact labCons q a b p hq hc
  · zapply setUniq (fml%[r] r ∈ f') f f'
    · zintro r; zsplit
      · zintro hr; zexact supSub K y hy s a d f a' d' f' hf hs hf' hs' r hr
      · zintro hr; zexact supSub K y hy s a' d' f' a d f hf' hs' hf hs r hr
    · zintro r; zsplit
      · zintro k; zexact k
      · zintro k; zexact k)

/-! ### Recursion

The step is a formula `D⟨a, f, h, v, x, u⟩`: the value `v` at `sup a f`, from the values `h(b)` at
the subtrees `f(b)`; `x` and `u` are parameters. An attempt is a set of pairs `⟨sup a f, v⟩`, each
with `v` the only value of the step on values `h(b)` that are pairs of the same set. The values of
the recursion are unique (`recUniq`); so the union of all attempts is a set, by Replacement, and
the step gives a value (`recStep`). With a typing `T⟨w, v⟩` of the values, under which the step has
exactly one value, every tree has a typed value (`recEx`). -/

/-- `g` is an attempt: each of its pairs `⟨sup a f, v⟩` is computed by the step from pairs of `g`. -/
def AttT (D : Fml) : Fml := fml%[g, K, y, x, u] ∀ r ∈ g, ∃ w, ∃ v, Pair⟨r, w, v⟩ ∧
  ∃ a, ∃ d, Ap⟨K, a, d⟩ ∧ ∃ f, FnTo⟨f, d, y⟩ ∧ Sup⟨w, a, f⟩ ∧ ∃ h, Fn⟨h, d⟩ ∧
  (∀ b, ∀ v', Ap⟨h, b, v'⟩ → ∃ t, Ap⟨f, b, t⟩ ∧ ∃ r' ∈ g, Pair⟨r', t, v'⟩) ∧
  {D}⟨a, f, h, v, x, u⟩ ∧ ∀ v', {D}⟨a, f, h, v', x, u⟩ → v' = v

/-- `v` is a value of the recursion at `w`: `⟨w, v⟩` is in an attempt. -/
def ValT (D : Fml) : Fml :=
  fml%[w, v, K, y, x, u] ∃ g, {AttT D}⟨g, K, y, x, u⟩ ∧ ∃ r ∈ g, Pair⟨r, w, v⟩

/-- `K` is a function: each label has one branching. -/
def FunK : F 1 := ⟨fml%[K] ∀ a, ∀ d, ∀ d', Ap⟨K, a, d⟩ → Ap⟨K, a, d'⟩ → d' = d, by fbd⟩
theorem FunK_def (K : Nat) :
    FunK.ap [K] = fml% ∀ a, ∀ d, ∀ d', Ap⟨K, a, d⟩ → Ap⟨K, a, d'⟩ → d' = d := by
  rw [F.ap_def _ _ (by simp)]; simp only [FunK, zsimp]

/-- **Uniqueness**: the recursion has at most one value at each tree. -/
def recUniq (D : Fml) : Thm Γ (fml% ∀ K, ∀ y, ∀ x, ∀ u, Wt⟨y, K⟩ → FunK⟨K⟩ → ∀ w ∈ y, ∀ v,
    ∀ v', {ValT D}⟨w, v, K, y, x, u⟩ → {ValT D}⟨w, v', K, y, x, u⟩ → v' = v) := .lem "rec.uniq" (by
  zintro K y x u hy hK
  zapply wInd (fml%[w] ∀ v, ∀ v', {ValT D}⟨w, v, K, y, x, u⟩ → {ValT D}⟨w, v', K, y, x, u⟩ →
    v' = v) K y hy
  zintro a d had f hf hih s hs v v' hv hv'
  zunfold ValT at hv
  zobtain ⟨g, hg, r, hrg, hr⟩ := hv
  zhave hg2 := hg
  zunfold AttT at hg2
  zobtain ⟨w1, v1, hr1, a1, d1, had1, f1, hf1, hs1, h1, hh1, hwit1, hD1, hDu1⟩ := hg2 r hrg
  zunfold ValT at hv'
  zobtain ⟨g', hg', r', hrg', hr'⟩ := hv'
  zhave hg2' := hg'
  zunfold AttT at hg2'
  zobtain ⟨w2, v2, hr2, a2, d2, had2, f2, hf2, hs2, h2, hh2, hwit2, hD2, _⟩ := hg2' r' hrg'
  zobtain ⟨e1, e1'⟩ := pairInj s v w1 v1 r hr hr1
  zobtain ⟨e2, e2'⟩ := pairInj s v' w2 v2 r' hr' hr2
  zhave hs1' : fml% Sup⟨s, a1, f1⟩
  · zrw ← e1 using fml%[z] Sup⟨z, a1, f1⟩
    zexact hs1
  zhave hs2' : fml% Sup⟨s, a2, f2⟩
  · zrw ← e2 using fml%[z] Sup⟨z, a2, f2⟩
    zexact hs2
  zobtain ⟨ea1, ef1⟩ := supInj K y hy s a d f a1 d1 f1 hf hs hf1 hs1'
  zobtain ⟨ea2, ef2⟩ := supInj K y hy s a d f a2 d2 f2 hf hs hf2 hs2'
  zunfold FunK_def at hK
  zhave had1' : fml% Ap⟨K, a, d1⟩
  · zrw ← ea1 using fml%[z] Ap⟨K, z, d1⟩
    zexact had1
  zhave had2' : fml% Ap⟨K, a, d2⟩
  · zrw ← ea2 using fml%[z] Ap⟨K, z, d2⟩
    zexact had2
  zhave ed1 := hK a d d1 had had1'
  zhave ed2 := hK a d d2 had had2'
  zhave hh1' : fml% Fn⟨h1, d⟩
  · zrw ed1 using fml%[z] Fn⟨h1, z⟩
    zexact hh1
  zhave hh2' : fml% Fn⟨h2, d⟩
  · zrw ed2 using fml%[z] Fn⟨h2, z⟩
    zexact hh2
  zhave hf' := hf
  zunfold FnTo_def at hf'
  zobtain ⟨hfn, _⟩ := hf'
  -- the values `h1(b)` and `h2(b)` are values at `f(b)`
  zhave hw1 : fml% ∀ b, ∀ v3, Ap⟨h1, b, v3⟩ → ∃ t, Ap⟨f, b, t⟩ ∧ {ValT D}⟨t, v3, K, y, x, u⟩
  · zintro b v3 hb
    zobtain ⟨t, hbt, q, hqg, hq⟩ := hwit1 b v3 hb
    zexists t; zsplit
    · zrw ← ef1 using fml%[z] Ap⟨z, b, t⟩
      zexact hbt
    · zunfold ValT
      zexists g; zsplit
      · zexact hg
      · zexists q; zsplit
        · zexact hqg
        · zexact hq
  zhave hw2 : fml% ∀ b, ∀ v3, Ap⟨h2, b, v3⟩ → ∃ t, Ap⟨f, b, t⟩ ∧ {ValT D}⟨t, v3, K, y, x, u⟩
  · zintro b v3 hb
    zobtain ⟨t, hbt, q, hqg, hq⟩ := hwit2 b v3 hb
    zexists t; zsplit
    · zrw ← ef2 using fml%[z] Ap⟨z, b, t⟩
      zexact hbt
    · zunfold ValT
      zexists g'; zsplit
      · zexact hg'
      · zexists q; zsplit
        · zexact hqg
        · zexact hq
  zhave hsub : fml% ∀ b, ∀ v3, Ap⟨h2, b, v3⟩ → Ap⟨h1, b, v3⟩
  · zintro b v3 hb
    zobtain ⟨t, hbt, hval⟩ := hw2 b v3 hb
    zhave hbd := apDom h2 d b v3 hh2' hb
    zhave hh1d := hh1'
    zunfold Fn_def at hh1d
    zobtain ⟨_, hh1v⟩ := hh1d
    zobtain ⟨v4, hb4, _⟩ := hh1v b hbd
    zobtain ⟨t', hbt', hval'⟩ := hw1 b v4 hb4
    zhave et := apUniq f d b t t' hfn hbt hbt'
    zhave hval'' : fml% {ValT D}⟨t, v4, K, y, x, u⟩
    · zrw et using fml%[z] {ValT D}⟨z, v4, K, y, x, u⟩
      zexact hval'
    zhave ev := hih b t hbt v4 v3 hval'' hval
    zrw ← ev using fml%[z] Ap⟨h1, b, z⟩
    zexact hb4
  zhave eh := fnExt h2 h1 d hh2' hh1' hsub
  -- the step has one value
  zhave hD2' : fml% {D}⟨a1, f1, h1, v2, x, u⟩
  · zrw ea1 using fml%[z] {D}⟨z, f1, h1, v2, x, u⟩
    zrw ef1 using fml%[z] {D}⟨a, z, h1, v2, x, u⟩
    zrw eh using fml%[z] {D}⟨a, f, z, v2, x, u⟩
    zrw ← ea2 using fml%[z] {D}⟨z, f, h2, v2, x, u⟩
    zrw ← ef2 using fml%[z] {D}⟨a2, z, h2, v2, x, u⟩
    zexact hD2
  zhave ev := hDu1 v2 hD2'
  zrw ← e2' using fml%[z] z = v
  zrw ← e1' using fml%[z] v2 = z
  zexact ev)

/-- **The recursion step**: the step at `sup a f`, on values `h(b)` at the subtrees, is a value. The
witnesses are in the attempt `G ∪ {⟨sup a f, v⟩}`, where `G` is the union of all attempts, the
graph of the values. -/
def recStep (D : Fml) : Thm Γ (fml% ∀ K, ∀ y, ∀ x, ∀ u, Wt⟨y, K⟩ → FunK⟨K⟩ → ∀ a, ∀ d,
    Ap⟨K, a, d⟩ → ∀ f, FnTo⟨f, d, y⟩ → ∀ s, Sup⟨s, a, f⟩ → ∀ h, Fn⟨h, d⟩ →
    (∀ b, ∀ t, ∀ v, Ap⟨f, b, t⟩ → Ap⟨h, b, v⟩ → {ValT D}⟨t, v, K, y, x, u⟩) →
    ∀ v, {D}⟨a, f, h, v, x, u⟩ → (∀ v', {D}⟨a, f, h, v', x, u⟩ → v' = v) →
    {ValT D}⟨s, v, K, y, x, u⟩) := .lem "rec.step" (by
  zintro K y x u hy hK a d had f hf s hs h hh hhv v hD hDu
  zobtain ⟨Dm, hDm⟩ := Thm.ax (.sep (fml%[w] ∃ v, {ValT D}⟨w, v, K, y, x, u⟩)) [y]
  zhave hfun : fml% ∀ w ∈ Dm, ∃! v, {ValT D}⟨w, v, K, y, x, u⟩
  · zintro w hw
    zobtain ⟨hwy, v0, hv0⟩ := hDm w hw
    zexists v0; zsplit
    · zexact hv0
    · zintro v' hv'
      zexact recUniq D K y x u hy hK w hwy v0 v' hv0 hv'
  zobtain ⟨G, hG⟩ := graph (fml%[w, v] {ValT D}⟨w, v, K, y, x, u⟩) Dm hfun
  zobtain ⟨r0, hr0⟩ := pairEx s v
  zobtain ⟨o, ho⟩ := upEx r0 r0
  zobtain ⟨g', hg'⟩ := un2Ex G o
  zunfold Un2_def at hg'
  zhave hyc := wClosed K y hy
  zunfold Closed_def at hyc
  -- a value is in `g'`
  zhave hin : fml% ∀ w, ∀ v1, {ValT D}⟨w, v1, K, y, x, u⟩ → ∀ r, Pair⟨r, w, v1⟩ → r ∈ g'
  · zintro w v1 hval r hr
    zhave hval2 := hval
    zunfold ValT at hval2
    zobtain ⟨g0, hg0, r1, hr1g, hr1⟩ := hval2
    zhave e := pairUniq w v1 r r1 hr hr1
    zunfold AttT at hg0
    zobtain ⟨w2, v2, hr2, a2, d2, had2, f2, hf2, hs2, _⟩ := hg0 r1 hr1g
    zobtain ⟨ew, _⟩ := pairInj w v1 w2 v2 r1 hr1 hr2
    zhave hwy : fml% w ∈ y
    · zrw ← ew using fml%[z] z ∈ y
      zexact hyc a2 d2 had2 f2 hf2 w2 hs2
    zapply hg' r; zleft
    zapply hG r
    zexists w; zsplit
    · zapply hDm w; zsplit
      · zexact hwy
      · zexists v1; zexact hval
    · zexists v1; zsplit
      · zexact hval
      · zexact hr
  zhave hatt : fml% {AttT D}⟨g', K, y, x, u⟩
  · zunfold AttT
    zintro r hr
    zcases hg' r hr with k k
    · zobtain ⟨w, _, v1, hval, hrw⟩ := hG r k
      zhave hval2 := hval
      zunfold ValT at hval2
      zobtain ⟨g0, hg0, r1, hr1g, hr1⟩ := hval2
      zhave hg02 := hg0
      zunfold AttT at hg02
      zobtain ⟨w2, v2, hr2, a2, d2, had2, f2, hf2, hs2, h2, hh2, hwit, hD2, hDu2⟩ :=
        hg02 r1 hr1g
      zhave e := pairUniq w v1 r r1 hrw hr1
      zexists w2; zexists v2; zsplit
      · zrw ← e using fml%[z] Pair⟨z, w2, v2⟩
        zexact hr2
      zexists a2; zexists d2; zsplit
      · zexact had2
      zexists f2; zsplit
      · zexact hf2
      zsplit
      · zexact hs2
      zexists h2; zsplit
      · zexact hh2
      zsplit
      · zintro b v' hbv
        zobtain ⟨t, hbt, q, hqg, hq⟩ := hwit b v' hbv
        zexists t; zsplit
        · zexact hbt
        · zexists q; zsplit
          · zhave hval' : fml% {ValT D}⟨t, v', K, y, x, u⟩
            · zunfold ValT
              zexists g0; zsplit
              · zexact hg0
              · zexists q; zsplit
                · zexact hqg
                · zexact hq
            zexact hin t v' hval' q hq
          · zexact hq
      zsplit
      · zexact hD2
      · zexact hDu2
    · zhave er : fml% r = r0
      · zcases upCases r0 r0 o r ho k with q q <;> zexact q
      zexists s; zexists v; zsplit
      · zrw ← er using fml%[z] Pair⟨z, s, v⟩
        zexact hr0
      zexists a; zexists d; zsplit
      · zexact had
      zexists f; zsplit
      · zexact hf
      zsplit
      · zexact hs
      zexists h; zsplit
      · zexact hh
      zsplit
      · zintro b v' hbv
        zhave hb := apDom h d b v' hh hbv
        zhave hf2 := hf
        zunfold FnTo_def at hf2
        zobtain ⟨hfn, _⟩ := hf2
        zunfold Fn_def at hfn
        zobtain ⟨_, hfv⟩ := hfn
        zobtain ⟨t, hbt, _⟩ := hfv b hb
        zobtain ⟨q, hq⟩ := pairEx t v'
        zexists t; zsplit
        · zexact hbt
        · zexists q; zsplit
          · zexact hin t v' (hhv b t v' hbt hbv) q hq
          · zexact hq
      zsplit
      · zexact hD
      · zexact hDu
  zunfold ValT
  zexists g'; zsplit
  · zexact hatt
  · zexists r0; zsplit
    · zapply hg' r0; zright; zexact upMemL r0 r0 o ho
    · zexact hr0)

/-- **Recursion**: if the steps `D` and `D'` have exactly one value, the same and typed, on typed
values at the subtrees, then the recursions of `D` and of `D'` have the same typed value at each
tree. With `D' = D`, the recursion has a typed value at each tree. -/
def recEx (D D' T : Fml) : Thm Γ (fml% ∀ K, ∀ y, ∀ x, ∀ u, Wt⟨y, K⟩ → FunK⟨K⟩ →
    (∀ a, ∀ d, Ap⟨K, a, d⟩ → ∀ f, FnTo⟨f, d, y⟩ → ∀ s, Sup⟨s, a, f⟩ → ∀ h, Fn⟨h, d⟩ →
      (∀ b, ∀ t, ∀ v, Ap⟨f, b, t⟩ → Ap⟨h, b, v⟩ → {T}⟨t, v⟩) →
      ∃ v, ({D}⟨a, f, h, v, x, u⟩ ∧ ∀ v', {D}⟨a, f, h, v', x, u⟩ → v' = v) ∧
        ({D'}⟨a, f, h, v, x, u⟩ ∧ ∀ v', {D'}⟨a, f, h, v', x, u⟩ → v' = v) ∧ {T}⟨s, v⟩) →
    ∀ w ∈ y, ∃ v, {ValT D}⟨w, v, K, y, x, u⟩ ∧ {ValT D'}⟨w, v, K, y, x, u⟩ ∧ {T}⟨w, v⟩) :=
  .lem "rec.ex" (by
  zintro K y x u hy hK hstep
  zapply wInd (fml%[w] ∃ v, {ValT D}⟨w, v, K, y, x, u⟩ ∧ {ValT D'}⟨w, v, K, y, x, u⟩ ∧
    {T}⟨w, v⟩) K y hy
  zintro a d had f hf hih s hs
  zhave hf2 := hf
  zunfold FnTo_def at hf2
  zobtain ⟨hfn, hfy⟩ := hf2
  -- the values at the subtrees, as a function `h` on `d`
  zhave hψ : fml% ∀ b ∈ d, ∃! v, ∃ t, Ap⟨f, b, t⟩ ∧ {ValT D}⟨t, v, K, y, x, u⟩
  · zintro b hb
    zhave hfn2 := hfn
    zunfold Fn_def at hfn2
    zobtain ⟨_, h2⟩ := hfn2
    zobtain ⟨t, hbt, _⟩ := h2 b hb
    zobtain ⟨v, hval, _⟩ := hih b t hbt
    zexists v; zsplit
    · zexists t; zsplit
      · zexact hbt
      · zexact hval
    · zintro v' k
      zobtain ⟨t', hbt', hval'⟩ := k
      zhave e := apUniq f d b t t' hfn hbt hbt'
      zhave hval'' : fml% {ValT D}⟨t, v', K, y, x, u⟩
      · zrw e using fml%[z] {ValT D}⟨z, v', K, y, x, u⟩
        zexact hval'
      zexact recUniq D K y x u hy hK t (hfy b t hbt) v v' hval hval''
  zobtain ⟨h, hh⟩ := graph (fml%[b, v] ∃ t, Ap⟨f, b, t⟩ ∧ {ValT D}⟨t, v, K, y, x, u⟩) d hψ
  zobtain ⟨hhfn, hhap⟩ :=
    graphFn (fml%[b, v] ∃ t, Ap⟨f, b, t⟩ ∧ {ValT D}⟨t, v, K, y, x, u⟩) d h hψ hh
  zhave hhv : fml% ∀ b, ∀ t, ∀ v, Ap⟨f, b, t⟩ → Ap⟨h, b, v⟩ → {ValT D}⟨t, v, K, y, x, u⟩
  · zintro b t v hbt hbv
    zobtain ⟨_, t', hbt', hval⟩ := hhap b v hbv
    zhave e := apUniq f d b t t' hfn hbt hbt'
    zrw e using fml%[z] {ValT D}⟨z, v, K, y, x, u⟩
    zexact hval
  -- the values of `h` are the common values given by the induction hypothesis
  zhave hcom : fml% ∀ b, ∀ t, ∀ v, Ap⟨f, b, t⟩ → Ap⟨h, b, v⟩ →
      {ValT D'}⟨t, v, K, y, x, u⟩ ∧ {T}⟨t, v⟩
  · zintro b t v hbt hbv
    zhave hval := hhv b t v hbt hbv
    zobtain ⟨v0, hval0, hval0', hT0⟩ := hih b t hbt
    zhave e := recUniq D K y x u hy hK t (hfy b t hbt) v0 v hval0 hval
    zsplit
    · zrw ← e using fml%[z] {ValT D'}⟨t, z, K, y, x, u⟩
      zexact hval0'
    · zrw ← e using fml%[z] {T}⟨t, z⟩
      zexact hT0
  zhave hhT : fml% ∀ b, ∀ t, ∀ v, Ap⟨f, b, t⟩ → Ap⟨h, b, v⟩ → {T}⟨t, v⟩
  · zintro b t v hbt hbv
    zobtain ⟨_, k⟩ := hcom b t v hbt hbv
    zexact k
  zhave hhv' : fml% ∀ b, ∀ t, ∀ v, Ap⟨f, b, t⟩ → Ap⟨h, b, v⟩ → {ValT D'}⟨t, v, K, y, x, u⟩
  · zintro b t v hbt hbv
    zobtain ⟨k, _⟩ := hcom b t v hbt hbv
    zexact k
  zobtain ⟨v, ⟨hD, hDu⟩, ⟨hD', hDu'⟩, hTs⟩ := hstep a d had f hf s hs h hhfn hhT
  zexists v; zsplit
  · zexact recStep D K y x u hy hK a d had f hf s hs h hhfn hhv v hD hDu
  zsplit
  · zexact recStep D' K y x u hy hK a d had f hf s hs h hhfn hhv' v hD' hDu'
  · zexact hTs)

/-- A tree with a value of the recursion is a tree. -/
def valIn (D : Fml) : Thm Γ (fml% ∀ K, ∀ y, ∀ x, ∀ u, Wt⟨y, K⟩ → ∀ w, ∀ v,
    {ValT D}⟨w, v, K, y, x, u⟩ → w ∈ y) := .lem "val.in" (by
  zintro K y x u hy w v hv
  zunfold ValT at hv
  zobtain ⟨g, hg, r, hrg, hr⟩ := hv
  zunfold AttT at hg
  zobtain ⟨w1, v1, hr1, a, d, had, f, hf, hs, _⟩ := hg r hrg
  zobtain ⟨ew, _⟩ := pairInj w v w1 v1 r hr hr1
  zhave hyc := wClosed K y hy
  zunfold Closed_def at hyc
  zrw ← ew using fml%[z] z ∈ y
  zexact hyc a d had f hf w1 hs)

/-- **Congruence** of the recursion: steps with the same values, at the parameters `x` and `x'`,
have the same values of the recursion. -/
def valCongr (D D' : Fml) : Thm Γ (fml% ∀ x, ∀ x', ∀ u,
    (∀ a, ∀ f, ∀ h, ∀ v, {D}⟨a, f, h, v, x, u⟩ ↔ {D'}⟨a, f, h, v, x', u⟩) →
    ∀ w, ∀ v, ∀ K, ∀ y, {ValT D}⟨w, v, K, y, x, u⟩ → {ValT D'}⟨w, v, K, y, x', u⟩) :=
  .lem "val.congr" (by
  zintro x x' u hD w v K y hv
  zunfold ValT at hv
  zobtain ⟨g, hg, r, hrg, hr⟩ := hv
  zunfold ValT
  zexists g; zsplit
  · zunfold AttT at hg
    zunfold AttT
    zintro r' hr'
    zobtain ⟨w1, v1, hr1, a, d, had, f, hf, hs, h, hh, hwit, hD1, hDu⟩ := hg r' hr'
    zexists w1; zexists v1; zsplit
    · zexact hr1
    zexists a; zexists d; zsplit
    · zexact had
    zexists f; zsplit
    · zexact hf
    zsplit
    · zexact hs
    zexists h; zsplit
    · zexact hh
    zsplit
    · zexact hwit
    zsplit
    · zapply hD a f h v1; zexact hD1
    · zintro v' k
      zapply hDu v'
      zapply hD a f h v'; zexact k
  · zexists r; zsplit
    · zexact hrg
    · zexact hr)

end TTinZFC.Lib
