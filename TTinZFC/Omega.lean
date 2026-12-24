import TTinZFC.Trees
import TTinZFC.Arithmetic
/-!
# Arithmetic in ZFC: ω, `+` and `×`

The reading of arithmetic in ZFC. The numbers are the elements of `ω` (`Omega⟨o⟩`, in `Lib.lean`),
`0` is `∅` and `succ n` is `n ∪ {n}` (`Suc`).

* `omegaInd`: **induction** on `ω`, and the facts on `ω` that the recursion needs.
* `Iter G⟨c, a, b, p⟩`: **recursion on ω**. There is a function `f` on `b + 1 = b ∪ {b}` with
  `f(∅) = a`, `f(k + 1)` a `G`-image of `f(k)` for `k ∈ b`, and `f(b) = c`; `p` is a parameter of
  `G`. It is unique if `G` is functional (`iterUniq`) and exists if `G` is total on a set that
  contains `a` (`iterEx`). Its equations are `iterZero` and `iterSucc`.
* `Add⟨c, a, b⟩` (`c = a + b`) and `Mul⟨c, a, b⟩` (`c = a × b`), by recursion on `b`:
  `a + 0 = a`, `a + (k + 1) = (a + k) + 1`, `a × 0 = 0`, `a × (k + 1) = a × k + a`. They are total
  functions on `ω` (`addTot`, `addUniq`, `mulTot`, `mulUniq`), with these equations (`addZero`,
  `addSucc`, `mulZero`, `mulSucc`).
* `t.zfc` and `φ.zfc`: the formulas of arithmetic in ZFC. The quantifiers range over `ω`, and `+`
  and `×` are `Add` and `Mul`. `φ.zfc` does not mention universes or trees.
-/

namespace TTinZFC.Lib
open Fml Tac

variable {Γ : List Fml}

/-! ### ω -/

/-- `ω` is unique. -/
def omegaUniq : Thm Γ (fml% ∀ o, ∀ o', Omega⟨o⟩ → Omega⟨o'⟩ → o = o') := .lem "omega.uniq" (by
  zintro o o' h h'
  zunfold Omega_def at h
  zunfold Omega_def at h'
  zexact setUniq (fml%[z] ∀ w, Ind⟨w⟩ → z ∈ w) o o' h h')

/-- `∅ ∈ ω`. -/
def omegaEmp : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ e, Emp⟨e⟩ → e ∈ o) := .lem "omega.emp" (by
  zintro o ho e he
  zunfold Omega_def at ho
  zapply ho e
  zintro w hw
  zunfold Ind_def at hw
  zobtain ⟨h0, _⟩ := hw
  zobtain ⟨e', he'w, he'⟩ := h0
  zhave eq := empUniq e e' he he'
  zrw ← eq using fml%[v] v ∈ w
  zexact he'w)

/-- `n ∈ ω → n + 1 ∈ ω`. -/
def omegaSuc : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ n ∈ o, ∀ m, Suc⟨m, n⟩ → m ∈ o) :=
  .lem "omega.suc" (by
  zintro o ho n hn m hm
  zhave ho' := ho
  zunfold Omega_def at ho'
  zapply ho' m
  zintro w hw
  zhave hnw := ho' n hn w hw
  zunfold Ind_def at hw
  zobtain ⟨_, hs⟩ := hw
  zobtain ⟨y, hyw, hy⟩ := hs n hnw
  zhave eq := sucUniq m y n hm hy
  zrw ← eq using fml%[v] v ∈ w
  zexact hyw)

/-- **Induction on ω**, for a formula `φ`. -/
def omegaInd (φ : Fml) : Thm Γ (fml% ∀ o, Omega⟨o⟩ → (∀ e, Emp⟨e⟩ → {φ}⟨e⟩) →
    (∀ n ∈ o, {φ}⟨n⟩ → ∀ m, Suc⟨m, n⟩ → {φ}⟨m⟩) → ∀ n ∈ o, {φ}⟨n⟩) := .lem "omega.ind" (by
  zintro o ho h0 hs n hn
  zobtain ⟨w, hw⟩ := Thm.ax (.sep (fml%[v] {φ}⟨v⟩)) [o]
  zhave hInd : fml% Ind⟨w⟩
  · zunfold Ind_def; zsplit
    · zobtain ⟨e, he⟩ := empEx
      zexists e; zsplit
      · zapply hw e; zsplit
        · zexact omegaEmp o ho e he
        · zexact h0 e he
      · zexact he
    · zintro x hx
      zobtain ⟨hxo, hxφ⟩ := hw x hx
      zobtain ⟨y, hy⟩ := sucEx x
      zexists y; zsplit
      · zapply hw y; zsplit
        · zexact omegaSuc o ho x hxo y hy
        · zexact hs x hxo hxφ y hy
      · zexact hy
  zhave ho' := ho
  zunfold Omega_def at ho'
  zobtain ⟨_, k⟩ := hw n (ho' n hn w hInd)
  zexact k)

/-- The elements of `ω` are in `ω`. -/
def omegaTrans : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ n ∈ o, ∀ k ∈ n, k ∈ o) := .lem "omega.trans" (by
  zintro o ho
  zapply omegaInd (fml%[n] ∀ k ∈ n, k ∈ o) o ho
  · zintro e he k hk
    zexfalso; zunfold Emp_def at he; zexact he k hk
  · zintro n hn ih m hm k hk
    zunfold Suc_def at hm
    zcases hm k hk with k1 k1
    · zexact ih k k1
    · zrw ← k1 using fml%[v] v ∈ o
      zexact hn)

/-- The elements of `ω` are transitive sets. -/
def natTrans : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ n ∈ o, ∀ k ∈ n, ∀ j ∈ k, j ∈ n) :=
  .lem "nat.trans" (by
  zintro o ho
  zapply omegaInd (fml%[n] ∀ k ∈ n, ∀ j ∈ k, j ∈ n) o ho
  · zintro e he k hk
    zexfalso; zunfold Emp_def at he; zexact he k hk
  · zintro n _ ih m hm k hk j hj
    zunfold Suc_def at hm
    zapply hm j; zleft
    zcases hm k hk with k1 k1
    · zexact ih k k1 j hj
    · zrw k1 using fml%[v] j ∈ v
      zexact hj)

/-- No element of `ω` is an element of itself. -/
def natIrrefl : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ n ∈ o, n ∈ n → ⊥) := .lem "nat.irrefl" (by
  zintro o ho
  zapply omegaInd (fml%[n] n ∈ n → ⊥) o ho
  · zintro e he h
    zunfold Emp_def at he; zexact he e h
  · zintro n hn ih m hm h
    zunfold Suc_def at hm
    zhave hnm : fml% n ∈ m
    · zapply hm n; zright; zrfl
    zcases hm m h with k k
    · zapply ih
      zexact natTrans o ho n hn m k n hnm
    · zapply ih
      zrw k using fml%[v] v ∈ v
      zexact h)

/-! ### Functions given by their values -/

/-- The values of `{⟨x₀, y₀⟩}`. -/
def apSingle : Thm Γ (fml% ∀ q, ∀ x₀, ∀ y₀, ∀ g, Pair⟨q, x₀, y₀⟩ → Up⟨g, q, q⟩ →
    ∀ x, ∀ y, Ap⟨g, x, y⟩ ↔ x = x₀ ∧ y = y₀) := .lem "ap.single" (by
  zintro q x₀ y₀ g hq hg x y; zsplit
  · zintro h
    zunfold Ap_def at h
    zobtain ⟨r, hr, hrp⟩ := h
    zhave e1 : fml% r = q
    · zcases upCases q q g r hg hr with k k <;> zexact k
    zhave hqp : fml% Pair⟨q, x, y⟩
    · zrw e1 using fml%[v] Pair⟨v, x, y⟩
      zexact hrp
    zexact pairInj x y x₀ y₀ q hqp hq
  · zintro h
    zobtain ⟨e1, e2⟩ := h
    zunfold Ap_def
    zexists q; zsplit
    · zexact upMemL q q g hg
    · zrw ← e1 using fml%[v] Pair⟨q, v, y⟩
      zrw ← e2 using fml%[v] Pair⟨q, x₀, v⟩
      zexact hq)

/-- The values of `f ∪ g`. -/
def apUn : Thm Γ (fml% ∀ f, ∀ g, ∀ h, Un2⟨h, f, g⟩ →
    ∀ x, ∀ y, Ap⟨h, x, y⟩ ↔ Ap⟨f, x, y⟩ ∨ Ap⟨g, x, y⟩) := .lem "ap.un" (by
  zintro f g h hh x y
  zunfold Un2_def at hh
  zsplit
  · zintro k
    zunfold Ap_def at k
    zobtain ⟨r, hr, hrp⟩ := k
    zcases hh r hr with k1 k1
    · zleft; zunfold Ap_def; zexists r; zsplit
      · zexact k1
      · zexact hrp
    · zright; zunfold Ap_def; zexists r; zsplit
      · zexact k1
      · zexact hrp
  · zintro k
    zunfold Ap_def
    zcases k with k1 k1
    · zunfold Ap_def at k1
      zobtain ⟨r, hr, hrp⟩ := k1
      zexists r; zsplit
      · zapply hh r; zleft; zexact hr
      · zexact hrp
    · zunfold Ap_def at k1
      zobtain ⟨r, hr, hrp⟩ := k1
      zexists r; zsplit
      · zapply hh r; zright; zexact hr
      · zexact hrp)

/-! ### Recursion on ω -/

/-- `Iter G⟨c, a, b, p⟩`: `c = f(b)` for the function `f` on `b + 1` with `f(∅) = a` and
`f(k + 1)` a `G`-image of `f(k)`: `G⟨f(k), f(k + 1), p⟩`. -/
def Iter (G : Fml) : Fml := fml%[c, a, b, p] ∃ s, Suc⟨s, b⟩ ∧ ∃ f, Fn⟨f, s⟩ ∧
  (∀ e, Emp⟨e⟩ → Ap⟨f, e, a⟩) ∧
  (∀ k ∈ b, ∀ v, Ap⟨f, k, v⟩ → ∀ k', Suc⟨k', k⟩ → ∃ v', {G}⟨v, v', p⟩ ∧ Ap⟨f, k', v'⟩) ∧
  Ap⟨f, b, c⟩

/-- `Iter G⟨a, a, ∅, p⟩`: the function `{⟨∅, a⟩}`. -/
def iterZero (G : Fml) : Thm Γ (fml% ∀ e, ∀ a, ∀ p, Emp⟨e⟩ → {Iter G}⟨a, a, e, p⟩) :=
  .lem "iter.zero" (by
  zintro e a p he
  zobtain ⟨s, hs⟩ := sucEx e
  zobtain ⟨q, hq⟩ := pairEx e a
  zobtain ⟨f, hf⟩ := upEx q q
  zhave hap := apSingle q e a f hq hf
  zhave hse : fml% ∀ x ∈ s, x = e
  · zintro x hx
    zunfold Suc_def at hs
    zcases hs x hx with k k
    · zexfalso; zunfold Emp_def at he; zexact he x k
    · zexact k
  zhave hfe : fml% Ap⟨f, e, a⟩
  · zapply hap e a; zsplit
    · zrfl
    · zrfl
  zunfold Iter
  zexists s; zsplit
  · zexact hs
  · zexists f; zsplit
    · zunfold Fn_def; zsplit
      · zintro r hr
        zhave e1 : fml% r = q
        · zcases upCases q q f r hf hr with k k <;> zexact k
        zexists e; zsplit
        · zunfold Suc_def at hs
          zapply hs e; zright; zrfl
        · zexists a
          zrw ← e1 using fml%[v] Pair⟨v, e, a⟩
          zexact hq
      · zintro x hx
        zhave ex := hse x hx
        zexists a; zsplit
        · zrw ← ex using fml%[v] Ap⟨f, v, a⟩
          zexact hfe
        · zintro y' hy'
          zobtain ⟨_, k⟩ := hap x y' hy'
          zexact k
    · zsplit
      · zintro e' he'
        zhave ee := empUniq e' e he' he
        zrw ← ee using fml%[v] Ap⟨f, v, a⟩
        zexact hfe
      · zsplit
        · zintro k hk
          zexfalso; zunfold Emp_def at he; zexact he k hk
        · zexact hfe)

/-- `Iter G⟨c, a, b, p⟩ → G⟨c, c', p⟩ → Iter G⟨c', a, b + 1, p⟩`, for `b ∈ ω`: the function
`f ∪ {⟨b + 1, c'⟩}`. -/
def iterSucc (G : Fml) : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ b ∈ o, ∀ a, ∀ p, ∀ c, ∀ c', ∀ b',
    {Iter G}⟨c, a, b, p⟩ → {G}⟨c, c', p⟩ → Suc⟨b', b⟩ → {Iter G}⟨c', a, b', p⟩) :=
  .lem "iter.succ" (by
  zintro o ho b hb a p c c' b' hI hG hb'
  zunfold Iter at hI
  zobtain ⟨s, hs, f, hf, h0, hstep, hfb⟩ := hI
  zhave es := sucUniq s b' b hs hb'
  zhave hb'o := omegaSuc o ho b hb b' hb'
  zhave irr := natIrrefl o ho b' hb'o
  zhave hsb' : fml% ∀ x, x ∈ s ↔ x ∈ b'
  · zintro x; zsplit
    · zintro k; zrw es using fml%[v] x ∈ v; zexact k
    · zintro k; zrw ← es using fml%[v] x ∈ v; zexact k
  zhave hsuc := hb'
  zunfold Suc_def at hsuc
  zobtain ⟨q, hq⟩ := pairEx b' c'
  zobtain ⟨g, hg⟩ := upEx q q
  zobtain ⟨f', hf'⟩ := un2Ex f g
  zobtain ⟨s', hs'⟩ := sucEx b'
  zhave hsuc' := hs'
  zunfold Suc_def at hsuc'
  zhave hap : fml% ∀ x, ∀ y, Ap⟨f', x, y⟩ ↔ Ap⟨f, x, y⟩ ∨ (x = b' ∧ y = c')
  · zintro x y; zsplit
    · zintro k
      zcases apUn f g f' hf' x y k with k1 k1
      · zleft; zexact k1
      · zright; zexact apSingle q b' c' g hq hg x y k1
    · zintro k
      zapply apUn f g f' hf' x y
      zcases k with k1 k1
      · zleft; zexact k1
      · zright; zapply apSingle q b' c' g hq hg x y; zexact k1
  -- `f` has no value at `b + 1`, and `f ∪ {⟨b + 1, c'⟩}` is `f` below `b + 1`
  zhave nob' : fml% ∀ y, Ap⟨f, b', y⟩ → ⊥
  · zintro y k
    zapply irr
    zapply hsb' b'
    zexact apDom f s b' y hf k
  zhave old : fml% ∀ x, ∀ y, Ap⟨f', x, y⟩ → x ∈ b' → Ap⟨f, x, y⟩
  · zintro x y k hx
    zcases hap x y k with k1 k1
    · zexact k1
    · zobtain ⟨e1, _⟩ := k1
      zexfalso; zapply irr
      zrw e1 using fml%[v] v ∈ b'
      zexact hx
  zunfold Iter
  zexists s'; zsplit
  · zexact hs'
  · zexists f'; zsplit
    · zunfold Fn_def; zsplit
      · zintro r hr
        zhave hf'2 := hf'
        zunfold Un2_def at hf'2
        zcases hf'2 r hr with k k
        · zhave hf2 := hf
          zunfold Fn_def at hf2
          zobtain ⟨h1, _⟩ := hf2
          zobtain ⟨x, hx, y, hxy⟩ := h1 r k
          zexists x; zsplit
          · zapply hsuc' x; zleft; zapply hsb' x; zexact hx
          · zexists y; zexact hxy
        · zhave e1 : fml% r = q
          · zcases upCases q q g r hg k with k1 k1 <;> zexact k1
          zexists b'; zsplit
          · zapply hsuc' b'; zright; zrfl
          · zexists c'
            zrw ← e1 using fml%[v] Pair⟨v, b', c'⟩
            zexact hq
      · zintro x hx
        zcases hsuc' x hx with k k
        · zhave hxs : fml% x ∈ s
          · zapply hsb' x; zexact k
          zhave hf2 := hf
          zunfold Fn_def at hf2
          zobtain ⟨_, h2⟩ := hf2
          zobtain ⟨y, hy, hyu⟩ := h2 x hxs
          zexists y; zsplit
          · zapply hap x y; zleft; zexact hy
          · zintro y' hy'
            zexact hyu y' (old x y' hy' k)
        · zexists c'; zsplit
          · zapply hap x c'; zright; zsplit
            · zexact k
            · zrfl
          · zintro y' hy'
            zcases hap x y' hy' with k1 k1
            · zexfalso; zapply nob' y'
              zrw k using fml%[v] Ap⟨f, v, y'⟩
              zexact k1
            · zobtain ⟨_, k2⟩ := k1
              zexact k2
    · zsplit
      · zintro e he
        zapply hap e a; zleft; zexact h0 e he
      · zsplit
        · zintro k hk v hv k'' hk''
          zcases hsuc k hk with k1 k1
          · zhave hkb' : fml% k ∈ b'
            · zapply hsuc k; zleft; zexact k1
            zobtain ⟨v', hv'G, hv'f⟩ := hstep k k1 v (old k v hv hkb') k'' hk''
            zexists v'; zsplit
            · zexact hv'G
            · zapply hap k'' v'; zleft; zexact hv'f
          · zhave hkb' : fml% k ∈ b'
            · zapply hsuc k; zright; zexact k1
            zhave hvf := old k v hv hkb'
            zhave hfb' : fml% Ap⟨f, k, c⟩
            · zrw ← k1 using fml%[w] Ap⟨f, w, c⟩
              zexact hfb
            zhave ev := apUniq f s k c v hf hfb' hvf
            zhave hb'k : fml% Suc⟨b', k⟩
            · zrw ← k1 using fml%[w] Suc⟨b', w⟩
              zexact hb'
            zhave ek := sucUniq k'' b' k hk'' hb'k
            zexists c'; zsplit
            · zrw ← ev using fml%[w] {G}⟨w, c', p⟩
              zexact hG
            · zapply hap k'' c'; zright; zsplit
              · zexact ek
              · zrfl
        · zapply hap b' c'; zright; zsplit
          · zrfl
          · zrfl)

/-- **Uniqueness** of the recursion on `ω`, for a functional `G`. -/
def iterUniq (G : Fml) : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ p,
    (∀ v, ∀ v', ∀ v'', {G}⟨v, v', p⟩ → {G}⟨v, v'', p⟩ → v'' = v') →
    ∀ b ∈ o, ∀ a, ∀ c, ∀ c', {Iter G}⟨c, a, b, p⟩ → {Iter G}⟨c', a, b, p⟩ → c' = c) :=
  .lem "iter.uniq" (by
  zintro o ho p hG b hb a c c' h h'
  zunfold Iter at h
  zunfold Iter at h'
  zobtain ⟨s, hs, f, hf, h0, hst, hfb⟩ := h
  zobtain ⟨s', hs', f', hf', h0', hst', hfb'⟩ := h'
  zhave es := sucUniq s s' b hs hs'
  zhave hsuc := hs
  zunfold Suc_def at hsuc
  zhave hss' : fml% ∀ x ∈ s, x ∈ s'
  · zintro x hx; zrw es using fml%[v] x ∈ v; zexact hx
  zhave hf2 := hf
  zunfold Fn_def at hf2
  zobtain ⟨_, hfv⟩ := hf2
  zhave hf2' := hf'
  zunfold Fn_def at hf2'
  zobtain ⟨_, hfv'⟩ := hf2'
  zhave claim : fml% ∀ k ∈ o, k ∈ s → ∀ v, ∀ v', Ap⟨f, k, v⟩ → Ap⟨f', k, v'⟩ → v' = v
  · zapply omegaInd (fml%[k] k ∈ s → ∀ v, ∀ v', Ap⟨f, k, v⟩ → Ap⟨f', k, v'⟩ → v' = v) o ho
    · zintro e he _ v v' hv hv'
      zhave e1 := apUniq f s e a v hf (h0 e he) hv
      zhave e2 := apUniq f' s' e a v' hf' (h0' e he) hv'
      ztrans a
      · zexact e2
      · zsymm; zexact e1
    · zintro k _ ih k' hk' hk's v v' hv hv'
      zhave hkk' : fml% k ∈ k'
      · zunfold Suc_def at hk'
        zapply hk' k; zright; zrfl
      zhave hkb : fml% k ∈ b
      · zcases hsuc k' hk's with k1 k1
        · zexact natTrans o ho b hb k' k1 k hkk'
        · zrw k1 using fml%[w] k ∈ w
          zexact hkk'
      zhave hks : fml% k ∈ s
      · zapply hsuc k; zleft; zexact hkb
      zobtain ⟨w, hw, _⟩ := hfv k hks
      zobtain ⟨w', hw', _⟩ := hfv' k (hss' k hks)
      zhave eww := ih hks w w' hw hw'
      zobtain ⟨u, huG, huf⟩ := hst k hkb w hw k' hk'
      zobtain ⟨u', hu'G, hu'f⟩ := hst' k hkb w' hw' k' hk'
      zhave hu'G2 : fml% {G}⟨w, u', p⟩
      · zrw eww using fml%[x] {G}⟨x, u', p⟩
        zexact hu'G
      zhave e1 := apUniq f s k' u v hf huf hv
      zhave e2 := apUniq f' s' k' u' v' hf' hu'f hv'
      zhave e3 := hG w u u' huG hu'G2
      ztrans u'
      · zexact e2
      · ztrans u
        · zexact e3
        · zsymm; zexact e1
  zhave hbs : fml% b ∈ s
  · zapply hsuc b; zright; zrfl
  zexact claim b hb hbs c c' hfb hfb')

/-- **Existence** of the recursion on `ω`, for `G` total on a set `W` that contains `a`. -/
def iterEx (G : Fml) : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ p, ∀ W, (∀ v ∈ W, ∃ v' ∈ W, {G}⟨v, v', p⟩) →
    ∀ a ∈ W, ∀ b ∈ o, ∃ c ∈ W, {Iter G}⟨c, a, b, p⟩) := .lem "iter.ex" (by
  zintro o ho p W hW a ha
  zapply omegaInd (fml%[b] ∃ c ∈ W, {Iter G}⟨c, a, b, p⟩) o ho
  · zintro e he
    zexists a; zsplit
    · zexact ha
    · zexact iterZero G e a p he
  · zintro n hn ih m hm
    zobtain ⟨c, hc, hI⟩ := ih
    zobtain ⟨c', hc', hG⟩ := hW c hc
    zexists c'; zsplit
    · zexact hc'
    · zexact iterSucc G o ho n hn a p c c' m hI hG hm)

/-! ### Addition and multiplication on ω -/

/-- The step of addition: `v' = v + 1`. -/
def SucG : Fml := fml%[v, v', p] Suc⟨v', v⟩

/-- `c = a + b`: `c = f(b)` for a function `f` on `b + 1 = b ∪ {b}` with `f(∅) = a` and
`f(k ∪ {k}) = f(k) ∪ {f(k)}` for `k ∈ b`. -/
def Add : F 3 := ⟨fml%[c, a, b] ∃ s, Suc⟨s, b⟩ ∧ ∃ f, Fn⟨f, s⟩ ∧ (∀ e, Emp⟨e⟩ → Ap⟨f, e, a⟩) ∧
  (∀ k ∈ b, ∀ v, Ap⟨f, k, v⟩ → ∀ k', Suc⟨k', k⟩ → ∃ v', Suc⟨v', v⟩ ∧ Ap⟨f, k', v'⟩) ∧
  Ap⟨f, b, c⟩, by fbd⟩

/-- `Add` is the recursion with the step `SucG`. -/
theorem Add_def (c a b : Nat) : Add.ap [c, a, b] = fml% {Iter SucG}⟨c, a, b, a⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Add, Iter, SucG, zsimp]

/-- The step of multiplication: `v' = v + p`. -/
def AddG : Fml := fml%[v, v', p] Add⟨v', v, p⟩

/-- `c = a × b`: `c = f(b)` for a function `f` on `b + 1 = b ∪ {b}` with `f(∅) = ∅` and
`f(k ∪ {k}) = f(k) + a` for `k ∈ b`. -/
def Mul : F 3 := ⟨fml%[c, a, b] ∃ s, Suc⟨s, b⟩ ∧ ∃ f, Fn⟨f, s⟩ ∧ (∀ e, Emp⟨e⟩ → Ap⟨f, e, e⟩) ∧
  (∀ k ∈ b, ∀ v, Ap⟨f, k, v⟩ → ∀ k', Suc⟨k', k⟩ → ∃ v', Add⟨v', v, a⟩ ∧ Ap⟨f, k', v'⟩) ∧
  Ap⟨f, b, c⟩, by fbd⟩

theorem Mul_def (c a b : Nat) : Mul.ap [c, a, b] = fml% ∃ s, Suc⟨s, b⟩ ∧ ∃ f, Fn⟨f, s⟩ ∧
    (∀ e, Emp⟨e⟩ → Ap⟨f, e, e⟩) ∧
    (∀ k ∈ b, ∀ v, Ap⟨f, k, v⟩ → ∀ k', Suc⟨k', k⟩ → ∃ v', Add⟨v', v, a⟩ ∧ Ap⟨f, k', v'⟩) ∧
    Ap⟨f, b, c⟩ := by
  rw [F.ap_def _ _ (by simp)]; simp only [Mul, zsimp]

/-- `Mul` is the recursion with the step `AddG`, from `∅`. -/
def mulIter : Thm Γ (fml% ∀ c, ∀ a, ∀ b, ∀ e, Emp⟨e⟩ → (Mul⟨c, a, b⟩ ↔ {Iter AddG}⟨c, e, b, a⟩)) :=
  .lem "mul.iter" (by
  zintro c a b e he
  zunfold Mul_def Iter AddG
  zsplit
  · zintro h
    zobtain ⟨s, hs, f, hf, h0, hst, hfb⟩ := h
    zexists s; zsplit
    · zexact hs
    · zexists f; zsplit
      · zexact hf
      · zsplit
        · zintro e' he'
          zhave ee := empUniq e e' he he'
          zrw ← ee using fml%[w] Ap⟨f, e', w⟩
          zexact h0 e' he'
        · zsplit
          · zexact hst
          · zexact hfb
  · zintro h
    zobtain ⟨s, hs, f, hf, h0, hst, hfb⟩ := h
    zexists s; zsplit
    · zexact hs
    · zexists f; zsplit
      · zexact hf
      · zsplit
        · zintro e' he'
          zhave ee := empUniq e e' he he'
          zrw ee using fml%[w] Ap⟨f, e', w⟩
          zexact h0 e' he'
        · zsplit
          · zexact hst
          · zexact hfb)

/-- `a + 0 = a`. -/
def addZero : Thm Γ (fml% ∀ a, ∀ e, Emp⟨e⟩ → Add⟨a, a, e⟩) := .lem "add.zero" (by
  zintro a e he
  zunfold Add_def
  zexact iterZero SucG e a a he)

/-- `a + (b + 1) = (a + b) + 1`. -/
def addSucc : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ b ∈ o, ∀ a, ∀ c, ∀ c', ∀ b', Add⟨c, a, b⟩ →
    Suc⟨c', c⟩ → Suc⟨b', b⟩ → Add⟨c', a, b'⟩) := .lem "add.succ" (by
  zintro o ho b hb a c c' b' h hc hb'
  zunfold Add_def at h
  zunfold Add_def
  zhave hG : fml% {SucG}⟨c, c', a⟩
  · zunfold SucG; zexact hc
  zexact iterSucc SucG o ho b hb a a c c' b' h hG hb')

/-- `+` is total on `ω`, with values in `ω`. -/
def addTot : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ a ∈ o, ∀ b ∈ o, ∃ c ∈ o, Add⟨c, a, b⟩) :=
  .lem "add.tot" (by
  zintro o ho a ha b hb
  zhave hW : fml% ∀ v ∈ o, ∃ v' ∈ o, {SucG}⟨v, v', a⟩
  · zintro v hv
    zobtain ⟨v', hv'⟩ := sucEx v
    zexists v'; zsplit
    · zexact omegaSuc o ho v hv v' hv'
    · zunfold SucG; zexact hv'
  zobtain ⟨c, hc, h⟩ := iterEx SucG o ho a o hW a ha b hb
  zexists c; zsplit
  · zexact hc
  · zunfold Add_def; zexact h)

/-- `+` is a function. -/
def addUniq : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ b ∈ o, ∀ a, ∀ c, ∀ c', Add⟨c, a, b⟩ →
    Add⟨c', a, b⟩ → c' = c) := .lem "add.uniq" (by
  zintro o ho b hb a c c' h h'
  zunfold Add_def at h
  zunfold Add_def at h'
  zhave hG : fml% ∀ v, ∀ v', ∀ v'', {SucG}⟨v, v', a⟩ → {SucG}⟨v, v'', a⟩ → v'' = v'
  · zintro v v' v'' k k'
    zunfold SucG at k
    zunfold SucG at k'
    zexact sucUniq v'' v' v k' k
  zexact iterUniq SucG o ho a hG b hb a c c' h h')

/-- `a × 0 = 0`. -/
def mulZero : Thm Γ (fml% ∀ a, ∀ e, Emp⟨e⟩ → Mul⟨e, a, e⟩) := .lem "mul.zero" (by
  zintro a e he
  zapply mulIter e a e e he
  zexact iterZero AddG e e a he)

/-- `a × (b + 1) = a × b + a`. -/
def mulSucc : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ b ∈ o, ∀ a, ∀ c, ∀ c', ∀ b', Mul⟨c, a, b⟩ →
    Add⟨c', c, a⟩ → Suc⟨b', b⟩ → Mul⟨c', a, b'⟩) := .lem "mul.succ" (by
  zintro o ho b hb a c c' b' h hc hb'
  zobtain ⟨e, he⟩ := empEx
  zhave h1 := mulIter c a b e he h
  zhave hG : fml% {AddG}⟨c, c', a⟩
  · zunfold AddG; zexact hc
  zapply mulIter c' a b' e he
  zexact iterSucc AddG o ho b hb e a c c' b' h1 hG hb')

/-- `×` is total on `ω`, with values in `ω`. -/
def mulTot : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ a ∈ o, ∀ b ∈ o, ∃ c ∈ o, Mul⟨c, a, b⟩) :=
  .lem "mul.tot" (by
  zintro o ho a ha b hb
  zhave hW : fml% ∀ v ∈ o, ∃ v' ∈ o, {AddG}⟨v, v', a⟩
  · zintro v hv
    zobtain ⟨v', hv', h⟩ := addTot o ho v hv a ha
    zexists v'; zsplit
    · zexact hv'
    · zunfold AddG; zexact h
  zobtain ⟨e, he⟩ := empEx
  zobtain ⟨c, hc, h⟩ := iterEx AddG o ho a o hW e (omegaEmp o ho e he) b hb
  zexists c; zsplit
  · zexact hc
  · zapply mulIter c a b e he
    zexact h)

/-- `×` is a function. -/
def mulUniq : Thm Γ (fml% ∀ o, Omega⟨o⟩ → ∀ a ∈ o, ∀ b ∈ o, ∀ c, ∀ c', Mul⟨c, a, b⟩ →
    Mul⟨c', a, b⟩ → c' = c) := .lem "mul.uniq" (by
  zintro o ho a ha b hb c c' h h'
  zobtain ⟨e, he⟩ := empEx
  zhave h1 := mulIter c a b e he h
  zhave h2 := mulIter c' a b e he h'
  zhave hG : fml% ∀ v, ∀ v', ∀ v'', {AddG}⟨v, v', a⟩ → {AddG}⟨v, v'', a⟩ → v'' = v'
  · zintro v v' v'' k k'
    zunfold AddG at k
    zunfold AddG at k'
    zexact addUniq o ho a ha v v' v'' k k'
  zexact iterUniq AddG o ho a hG b hb e c c' h1 h2)

end TTinZFC.Lib

/-! ## The formulas of arithmetic in ZFC -/

namespace TTinZFC
open Fml Lib

/-- The names `a, ν 0, ν 1, …`. -/
def vcons {n : Nat} (a : Nat) (ν : Fin n → Nat) : Fin (n + 1) → Nat
  | ⟨0, _⟩ => a
  | ⟨k + 1, h⟩ => ν ⟨k, Nat.lt_of_succ_lt_succ h⟩

theorem vcons_up {n : Nat} (ν : Fin n → Nat) (r : Nat → Nat) :
    (fun i => up r (vcons 0 (fun j => ν j + 1) i)) = vcons 0 (fun j => r (ν j) + 1) := by
  funext i; rcases i with ⟨_ | k, h⟩ <;> rfl

/-- `t.zfc ν x`: `x` is the value of the term `t`, whose variable `i` is the set `ν i`. -/
def ATm.zfc {n : Nat} : ATm n → (Fin n → Nat) → Nat → Fml
  | .var i, ν, x => .eq x (ν i)
  | .zero, _, x => fml% Emp⟨x⟩
  | .succ t, ν, x => fml% ∃ y, {t.zfc (fun i => ν i + 1) 0} ∧ Suc⟨x, y⟩
  | .add t s, ν, x => fml% ∃ y, ∃ z, {t.zfc (fun i => ν i + 2) 1} ∧
      {s.zfc (fun i => ν i + 2) 0} ∧ Add⟨x, y, z⟩
  | .mul t s, ν, x => fml% ∃ y, ∃ z, {t.zfc (fun i => ν i + 2) 1} ∧
      {s.zfc (fun i => ν i + 2) 0} ∧ Mul⟨x, y, z⟩

/-- `φ.zfcB ν o`: the formula `φ` about `ω = o`, whose variable `i` is the set `ν i`. The
quantifiers range over `o`. -/
def AFml.zfcB {n : Nat} : AFml n → (Fin n → Nat) → Nat → Fml
  | .eq t s, ν, _ => fml% ∃ x, {t.zfc (fun i => ν i + 1) 0} ∧ {s.zfc (fun i => ν i + 1) 0}
  | .bot, _, _ => .bot
  | .and A B, ν, o => .and (A.zfcB ν o) (B.zfcB ν o)
  | .or A B, ν, o => .or (A.zfcB ν o) (B.zfcB ν o)
  | .imp A B, ν, o => .imp (A.zfcB ν o) (B.zfcB ν o)
  | .all A, ν, o => fml% ∀ m, m ∈ o → {A.zfcB (vcons 0 fun i => ν i + 1) (o + 1)}
  | .ex A, ν, o => fml% ∃ m, m ∈ o ∧ {A.zfcB (vcons 0 fun i => ν i + 1) (o + 1)}

/-- **The formula of arithmetic `φ` in ZFC**: `∀o. Omega(o) → φ`, with the quantifiers of `φ` over
`o`. -/
def AFml.zfc (φ : AFml 0) : Fml := fml% ∀ o, Omega⟨o⟩ → {φ.zfcB Fin.elim0 0}

theorem ATm.zfc_ren {n : Nat} (t : ATm n) : ∀ (ν : Fin n → Nat) (x : Nat) (r : Nat → Nat),
    (t.zfc ν x).ren r = t.zfc (fun i => r (ν i)) (r x) := by
  induction t with
  | var i => intro ν x r; rfl
  | zero => intro ν x r; simp only [ATm.zfc, zsimp]
  | succ t ih => intro ν x r; simp only [ATm.zfc, zsimp, ih]
  | add t s iht ihs => intro ν x r; simp only [ATm.zfc, zsimp, iht, ihs]
  | mul t s iht ihs => intro ν x r; simp only [ATm.zfc, zsimp, iht, ihs]

theorem AFml.zfcB_ren {n : Nat} (φ : AFml n) : ∀ (ν : Fin n → Nat) (o : Nat) (r : Nat → Nat),
    (φ.zfcB ν o).ren r = φ.zfcB (fun i => r (ν i)) (r o) := by
  induction φ with
  | eq t s => intro ν o r; simp only [AFml.zfcB, zsimp, ATm.zfc_ren]
  | bot => intro ν o r; rfl
  | and A B ihA ihB => intro ν o r; simp only [AFml.zfcB, zsimp, ihA, ihB]
  | or A B ihA ihB => intro ν o r; simp only [AFml.zfcB, zsimp, ihA, ihB]
  | imp A B ihA ihB => intro ν o r; simp only [AFml.zfcB, Fml.ren, ihA, ihB]
  | all A ih => intro ν o r; simp only [AFml.zfcB, zsimp, ih, vcons_up]
  | ex A ih => intro ν o r; simp only [AFml.zfcB, zsimp, ih, vcons_up]

end TTinZFC
