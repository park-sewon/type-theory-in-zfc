import TTinZFC.CwF
/-!
# `Π` in the category with families

* `Π(γ)` (`piF`): `a = A(γ)` has exactly one value, `B(⟨γ, x⟩)` has exactly one value for each
  `x ∈ a`, and `Π(γ)` is the set of functions `f` on `a` with `f(x) ∈ B(⟨γ, x⟩)`. So a type
  `Π A B` determines its domain `A` (`pi_dom`) and its codomain `B` (`pi_cod`).
* `λ(γ)` (`lamF`, in `CwF.lean`): the graph `{⟨x, t(⟨γ, x⟩)⟩ | x ∈ A(γ)}`.
* `app(γ)` (`appF`): the `y` with `⟨a(γ), y⟩ ∈ f(γ)`.

With `Π(γ)` a set (`pi_fun`, by `funSet`), `λ` a term of `Π` (`lam_fun`, `lam_into`), and `app`
a term of `B[a]` (`app_fun`, `app_into`), the β- and η-rules (`pi_beta`, `pi_eta`), congruence
(`pi_congr`, `lam_congr`) and stability under reindexing (`pi_sub`, `lam_sub`, `app_sub`). The
reindexing laws are over a class, so that the substitution lemma goes under binders.
-/

namespace TTinZFC.CwF
open Fml Tac Lib Cat

/-- `Π(x) = y`: `a = A(x)`, `B` is defined on `a`, and `y` is the set of functions on `a` into
`B`. -/
def piF (A B : Fml) : Fml := fml%[x, y, u] ∃ a, ({A}⟨x, a, u⟩ ∧ ∀ a', {A}⟨x, a', u⟩ → a' = a) ∧
  (∀ z ∈ a, ∃ c, Pair⟨c, x, z⟩ ∧ ∃ s, {B}⟨c, s, u⟩ ∧ ∀ s', {B}⟨c, s', u⟩ → s' = s) ∧
  ∀ g, g ∈ y ↔ Fn⟨g, a⟩ ∧ ∀ z ∈ a, ∀ b, Ap⟨g, z, b⟩ → ∃ c, Pair⟨c, x, z⟩ ∧ {InT B}⟨c, b, u⟩

/-- `app(x) = y`: `⟨a(x), y⟩ ∈ f(x)`. -/
def appF (f a : Fml) : Fml := fml%[x, y, u] ∃ g, {f}⟨x, g, u⟩ ∧ ∃ z, {a}⟨x, z, u⟩ ∧ Ap⟨g, z, y⟩

variable {X P σ A A' B B' t t' f f' a a' : Fml}

/-! ### `Π` determines its domain and codomain -/

def pi_dom (hP : FunC P (piF A B)) : FunC P A := .lem "pi.dom" (by
  zintro u hu x hx
  zobtain ⟨y, hy, _⟩ := hP u hu x hx
  zunfold piF at hy
  zobtain ⟨a, ⟨ha, hau⟩, _⟩ := hy
  zexists a; zsplit
  · zexact ha
  · zexact hau)

def pi_cod (hX : Def X) (hA : Fun X A) (hP : Fun X (piF A B)) : Fun (extF X A) B :=
  .lem "pi.cod" (by
  zintro u hu c hc
  zobtain ⟨x, hx, z, hz, hc'⟩ := ext_mem hX hA u hu c hc
  zobtain ⟨y, hy, _⟩ := hP u hu x hx
  zunfold piF at hy
  zobtain ⟨a, ⟨_, hau⟩, hdom, _⟩ := hy
  zunfold InT at hz
  zobtain ⟨s, hs, hzs⟩ := hz
  zhave e := hau s hs
  zhave hza : fml% z ∈ a
  · zrw e using fml%[v] z ∈ v
    zexact hzs
  zobtain ⟨c', hc'', b, hb, hbu⟩ := hdom z hza
  zhave e2 := pairUniq x z c' c hc'' hc'
  zexists b; zsplit
  · zrw e2 using fml%[v] {B}⟨v, b, u⟩
    zexact hb
  · zintro b' k
    zapply hbu b'
    zrw ← e2 using fml%[v] {B}⟨v, b', u⟩
    zexact k)

/-! ### `Π(γ)` is a set -/

def pi_fun (hX : Def X) (hA : Fun X A) (hB : Fun (extF X A) B) : Fun X (piF A B) :=
  .lem "pi.fun" (by
  zintro u hu x hx
  zobtain ⟨a, ha, hau⟩ := hA u hu x hx
  zhave hext : fml% ∀ z ∈ a, ∀ c, Pair⟨c, x, z⟩ → {In (extF X A)}⟨c, u⟩
  · zintro z hz c hc
    zapply ext_mem hX hA u hu c
    zexists x; zsplit
    · zexact hx
    · zexists z; zsplit
      · zunfold InT
        zexists a; zsplit
        · zexact ha
        · zexact hz
      · zexact hc
  zhave hdom : fml% ∀ z ∈ a, ∃ c, Pair⟨c, x, z⟩ ∧ ∃ s, {B}⟨c, s, u⟩ ∧ ∀ s', {B}⟨c, s', u⟩ → s' = s
  · zintro z hz
    zobtain ⟨c, hc⟩ := pairEx x z
    zexists c; zsplit
    · zexact hc
    · zexact hB u hu c (hext z hz c hc)
  zhave hfun : fml% ∀ z ∈ a, ∃! s, ∃ c, Pair⟨c, x, z⟩ ∧ {B}⟨c, s, u⟩
  · zintro z hz
    zobtain ⟨c, hc, s, hs, hsu⟩ := hdom z hz
    zexists s; zsplit
    · zexists c; zsplit
      · zexact hc
      · zexact hs
    · zintro s' k
      zobtain ⟨c', hc', hs'⟩ := k
      zhave e := pairUniq x z c' c hc' hc
      zapply hsu s'
      zrw e using fml%[v] {B}⟨v, s', u⟩
      zexact hs'
  -- `w = ⋃{B(⟨x, z⟩) | z ∈ a}` bounds the values
  zobtain ⟨bs, hbs⟩ := image (fml%[z, s] ∃ c, Pair⟨c, x, z⟩ ∧ {B}⟨c, s, u⟩) a hfun
  zobtain ⟨w, hw⟩ := Thm.ax .union [bs]
  zhave hbound : fml% ∀ z ∈ a, ∀ b, (∃ c, Pair⟨c, x, z⟩ ∧ {InT B}⟨c, b, u⟩) → b ∈ w
  · zintro z hz b k
    zobtain ⟨c, hc, hb⟩ := k
    zunfold InT at hb
    zobtain ⟨s, hs, hbs'⟩ := hb
    zapply hw b
    zexists s; zsplit
    · zapply hbs s
      zexists z; zsplit
      · zexact hz
      · zexists c; zsplit
        · zexact hc
        · zexact hs
    · zexact hbs'
  zobtain ⟨S, hS⟩ := funSet (fml%[z, b] ∃ c, Pair⟨c, x, z⟩ ∧ {InT B}⟨c, b, u⟩) a w hbound
  zhave hP : fml% {piF A B}⟨x, S, u⟩
  · zunfold piF
    zexists a; zsplit
    · zsplit
      · zexact ha
      · zexact hau
    · zsplit
      · zexact hdom
      · zexact hS
  zexists S; zsplit
  · zexact hP
  · zintro S' k
    zunfold piF at k
    zobtain ⟨a', ⟨ha', _⟩, _, hS'⟩ := k
    zhave e := hau a' ha'
    zhave hS'' : fml% ∀ g, g ∈ S' ↔ Fn⟨g, a⟩ ∧
        ∀ z ∈ a, ∀ b, Ap⟨g, z, b⟩ → ∃ c, Pair⟨c, x, z⟩ ∧ {InT B}⟨c, b, u⟩
    · zrw e using fml%[v] ∀ g, g ∈ S' ↔ Fn⟨g, v⟩ ∧
          ∀ z ∈ v, ∀ b, Ap⟨g, z, b⟩ → ∃ c, Pair⟨c, x, z⟩ ∧ {InT B}⟨c, b, u⟩
      zexact hS'
    zexact setUniq (fml%[g] Fn⟨g, a⟩ ∧
      ∀ z ∈ a, ∀ b, Ap⟨g, z, b⟩ → ∃ c, Pair⟨c, x, z⟩ ∧ {InT B}⟨c, b, u⟩) S' S hS'' hS)

/-! ### Comparing `Π` at two points -/

/-- If `A'(x) = A(g)` and `B'(⟨x, z⟩) = B(⟨g, z⟩)` for `z ∈ A'(x)`, then `Π'(x) = Π(g)`. -/
def pi_pt (A B A' B' : Fml) : Thm [] (fml% ∀ u, ∀ x, ∀ g, (∀ s, {A'}⟨x, s, u⟩ ↔ {A}⟨g, s, u⟩) →
    (∀ z, ∀ c, ∀ d, {InT A'}⟨x, z, u⟩ → Pair⟨c, x, z⟩ → Pair⟨d, g, z⟩ →
      ∀ s, {B'}⟨c, s, u⟩ ↔ {B}⟨d, s, u⟩) →
    ∀ y, {piF A' B'}⟨x, y, u⟩ → {piF A B}⟨g, y, u⟩) := .lem "pi.pt" (by
  zintro u x g hA hB y hy
  zunfold piF at hy
  zobtain ⟨a, ⟨ha, hau⟩, hdom, hmem⟩ := hy
  zhave hza : fml% ∀ z ∈ a, {InT A'}⟨x, z, u⟩
  · zintro z hz
    zunfold InT
    zexists a; zsplit
    · zexact ha
    · zexact hz
  zhave hval : fml% ∀ z ∈ a, ∀ b, (∃ c, Pair⟨c, x, z⟩ ∧ {InT B'}⟨c, b, u⟩) ↔
      (∃ d, Pair⟨d, g, z⟩ ∧ {InT B}⟨d, b, u⟩)
  · zintro z hz b; zsplit
    · zintro k
      zobtain ⟨c, hc, hb⟩ := k
      zobtain ⟨d, hd⟩ := pairEx g z
      zexists d; zsplit
      · zexact hd
      · zunfold InT at hb
        zunfold InT
        zobtain ⟨s, hs, hbs⟩ := hb
        zexists s; zsplit
        · zapply hB z c d (hza z hz) hc hd s; zexact hs
        · zexact hbs
    · zintro k
      zobtain ⟨d, hd, hb⟩ := k
      zobtain ⟨c, hc⟩ := pairEx x z
      zexists c; zsplit
      · zexact hc
      · zunfold InT at hb
        zunfold InT
        zobtain ⟨s, hs, hbs⟩ := hb
        zexists s; zsplit
        · zapply hB z c d (hza z hz) hc hd s; zexact hs
        · zexact hbs
  zunfold piF
  zexists a; zsplit
  · zsplit
    · zapply hA a; zexact ha
    · zintro a' k; zapply hau a'; zapply hA a'; zexact k
  · zsplit
    · zintro z hz
      zobtain ⟨c, hc, s, hs, hsu⟩ := hdom z hz
      zobtain ⟨d, hd⟩ := pairEx g z
      zexists d; zsplit
      · zexact hd
      · zexists s; zsplit
        · zapply hB z c d (hza z hz) hc hd s; zexact hs
        · zintro s' k; zapply hsu s'; zapply hB z c d (hza z hz) hc hd s'; zexact k
    · zintro h; zsplit
      · zintro hh
        zobtain ⟨hfn, hv⟩ := hmem h hh
        zsplit
        · zexact hfn
        · zintro z hz b hb
          zapply hval z hz b
          zexact hv z hz b hb
      · zintro k
        zobtain ⟨hfn, hv⟩ := k
        zapply hmem h; zsplit
        · zexact hfn
        · zintro z hz b hb
          zapply hval z hz b
          zexact hv z hz b hb)

/-- **Reindexing**: `(Π A B)[σ] = Π A[σ] B[σ↑]`, over a class. -/
def pi_sub (hσ : FunC P σ) (eA : FEqC P A' (compF A σ)) (eB : FEqC (upC P) B' (compF B (upS σ))) :
    FEqC P (piF A' B') (compF (piF A B) σ) := .lem "pi.sub" (by
  zhave hA := eA
  zhave hB := eB
  zintro u hu x hx y
  zobtain ⟨g, hg, hgu⟩ := hσ u hu x hx
  zhave hAA : fml% ∀ s, {A'}⟨x, s, u⟩ ↔ {A}⟨g, s, u⟩
  · zintro s; zsplit
    · zintro k
      zobtain ⟨g', hg', hs⟩ := hA u hu x hx s k
      zhave e := hgu g' hg'
      zrw e using fml%[v] {A}⟨v, s, u⟩
      zexact hs
    · zintro k
      zapply hA u hu x hx s
      zexists g; zsplit
      · zexact hg
      · zexact k
  zhave hBB : fml% ∀ z, ∀ c, ∀ d, {InT A'}⟨x, z, u⟩ → Pair⟨c, x, z⟩ → Pair⟨d, g, z⟩ →
      ∀ s, {B'}⟨c, s, u⟩ ↔ {B}⟨d, s, u⟩
  · zintro z c d _ hc hd s
    zhave hP : fml% {upC P}⟨c, u⟩
    · zunfold upC
      zexists x; zsplit
      · zexact hx
      · zexists z; zexact hc
    zhave hup : fml% ∀ d', {upS σ}⟨c, d', u⟩ ↔ d' = d
    · zintro d'; zsplit
      · zintro k
        zunfold upS pairF at k
        zobtain ⟨g2, ⟨x2, hx2, hg2⟩, z2, hz2, hd'⟩ := k
        zhave e1 := fstPair c x z hc x2 hx2
        zhave e2 := sndPair c x z hc z2 hz2
        zhave e3 : fml% g2 = g
        · zapply hgu g2
          zrw e1 using fml%[v] {σ}⟨v, g2, u⟩
          zexact hg2
        zapply pairUniq g z d' d
        · zrw e3 using fml%[v] Pair⟨d', v, z⟩
          zrw e2 using fml%[v] Pair⟨d', g2, v⟩
          zexact hd'
        · zexact hd
      · zintro e
        zrw ← e using fml%[v] {upS σ}⟨c, v, u⟩
        zunfold upS pairF
        zexists g; zsplit
        · zexists x; zsplit
          · zapply fstPair c x z hc x; zrfl
          · zexact hg
        · zexists z; zsplit
          · zapply sndPair c x z hc z; zrfl
          · zexact hd
    zsplit
    · zintro k
      zobtain ⟨d', hd', hs⟩ := hB u hu c hP s k
      zhave e := hup d' hd'
      zrw e using fml%[v] {B}⟨v, s, u⟩
      zexact hs
    · zintro k
      zapply hB u hu c hP s
      zexists d; zsplit
      · zapply hup d; zrfl
      · zexact k
  zhave hAA' : fml% ∀ s, {A}⟨g, s, u⟩ ↔ {A'}⟨x, s, u⟩
  · zintro s; zsplit
    · zintro k; zapply hAA s; zexact k
    · zintro k; zapply hAA s; zexact k
  zhave hBB' : fml% ∀ z, ∀ c, ∀ d, {InT A}⟨g, z, u⟩ → Pair⟨c, g, z⟩ → Pair⟨d, x, z⟩ →
      ∀ s, {B}⟨c, s, u⟩ ↔ {B'}⟨d, s, u⟩
  · zintro z c d hz hc hd s
    zhave hz' : fml% {InT A'}⟨x, z, u⟩
    · zunfold InT at hz
      zunfold InT
      zobtain ⟨s0, hs0, hzs0⟩ := hz
      zexists s0; zsplit
      · zapply hAA s0; zexact hs0
      · zexact hzs0
    zsplit
    · zintro k; zapply hBB z d c hz' hd hc s; zexact k
    · zintro k; zapply hBB z d c hz' hd hc s; zexact k
  zsplit
  · zintro k
    zexists g; zsplit
    · zexact hg
    · zexact pi_pt A B A' B' u x g hAA hBB y k
  · zintro k
    zobtain ⟨g', hg', k'⟩ := k
    zhave e := hgu g' hg'
    zhave k2 : fml% {piF A B}⟨g, y, u⟩
    · zrw e using fml%[v] {piF A B}⟨v, y, u⟩
      zexact k'
    zexact pi_pt A' B' A B u g x hAA' hBB' y k2)

/-- **Congruence**: `Π A B = Π A' B'` if `A = A'` and `B = B'` on `Γ.A`. -/
def pi_congr (hX : Def X) (hA : Fun X A) (eA : FEq X A A') (eB : FEq (extF X A) B B') :
    FEq X (piF A B) (piF A' B') := .lem "pi.congr" (by
  zhave hA1 := eA
  zhave hB1 := eB
  zintro u hu x hx y
  zhave hext : fml% ∀ z, ∀ c, {InT A}⟨x, z, u⟩ → Pair⟨c, x, z⟩ → {In (extF X A)}⟨c, u⟩
  · zintro z c hz hc
    zapply ext_mem hX hA u hu c
    zexists x; zsplit
    · zexact hx
    · zexists z; zsplit
      · zexact hz
      · zexact hc
  zhave hAA : fml% ∀ s, {A'}⟨x, s, u⟩ ↔ {A}⟨x, s, u⟩
  · zintro s; zsplit
    · zintro k; zapply hA1 u hu x hx s; zexact k
    · zintro k; zapply hA1 u hu x hx s; zexact k
  zhave hAA' : fml% ∀ s, {A}⟨x, s, u⟩ ↔ {A'}⟨x, s, u⟩
  · zintro s; zsplit
    · zintro k; zapply hA1 u hu x hx s; zexact k
    · zintro k; zapply hA1 u hu x hx s; zexact k
  zhave hBB : fml% ∀ z, ∀ c, ∀ d, {InT A'}⟨x, z, u⟩ → Pair⟨c, x, z⟩ → Pair⟨d, x, z⟩ →
      ∀ s, {B'}⟨c, s, u⟩ ↔ {B}⟨d, s, u⟩
  · zintro z c d hz hc hd s
    zhave e := pairUniq x z c d hc hd
    zhave hz' : fml% {InT A}⟨x, z, u⟩
    · zunfold InT at hz
      zunfold InT
      zobtain ⟨s0, hs0, hzs0⟩ := hz
      zexists s0; zsplit
      · zapply hAA s0; zexact hs0
      · zexact hzs0
    zrw e using fml%[v] {B'}⟨c, s, u⟩ ↔ {B}⟨v, s, u⟩
    zsplit
    · zintro k; zapply hB1 u hu c (hext z c hz' hc) s; zexact k
    · zintro k; zapply hB1 u hu c (hext z c hz' hc) s; zexact k
  zhave hBB' : fml% ∀ z, ∀ c, ∀ d, {InT A}⟨x, z, u⟩ → Pair⟨c, x, z⟩ → Pair⟨d, x, z⟩ →
      ∀ s, {B}⟨c, s, u⟩ ↔ {B'}⟨d, s, u⟩
  · zintro z c d hz hc hd s
    zhave e := pairUniq x z c d hc hd
    zrw e using fml%[v] {B}⟨c, s, u⟩ ↔ {B'}⟨v, s, u⟩
    zsplit
    · zintro k; zapply hB1 u hu c (hext z c hz hc) s; zexact k
    · zintro k; zapply hB1 u hu c (hext z c hz hc) s; zexact k
  zsplit
  · zintro k; zexact pi_pt A' B' A B u x x hAA' hBB' y k
  · zintro k; zexact pi_pt A B A' B' u x x hAA hBB y k)

/-! ### `λ` -/

/-- Application of the graph `λ(x)`: `⟨z, b⟩ ∈ λ(x)` iff `z ∈ A(x)` and `t(⟨x, z⟩) = b`. -/
def lam_ap (A t : Fml) : Thm [] (fml% ∀ u, ∀ x, ∀ y, {lamF A t}⟨x, y, u⟩ → ∀ z, ∀ b,
    Ap⟨y, z, b⟩ ↔ {InT A}⟨x, z, u⟩ ∧ ∃ c, Pair⟨c, x, z⟩ ∧ {t}⟨c, b, u⟩) := .lem "lam.ap" (by
  zintro u x y hy z b
  zunfold lamF at hy
  zunfold Ap_def
  zsplit
  · zintro k
    zobtain ⟨p, hp, hpz⟩ := k
    zobtain ⟨z', hz', c, hc, b', hb', hp'⟩ := hy p hp
    zobtain ⟨e1, e2⟩ := pairInj z b z' b' p hpz hp'
    zsplit
    · zrw ← e1 using fml%[v] {InT A}⟨x, v, u⟩
      zexact hz'
    · zexists c; zsplit
      · zrw ← e1 using fml%[v] Pair⟨c, x, v⟩
        zexact hc
      · zrw ← e2 using fml%[v] {t}⟨c, v, u⟩
        zexact hb'
  · zintro k
    zobtain ⟨hz, c, hc, hb⟩ := k
    zobtain ⟨p, hp⟩ := pairEx z b
    zexists p; zsplit
    · zapply hy p
      zexists z; zsplit
      · zexact hz
      · zexists c; zsplit
        · zexact hc
        · zexists b; zsplit
          · zexact hb
          · zexact hp
    · zexact hp)

/-- `λ(γ)` is a set: the graph of `x ↦ t(⟨γ, x⟩)` on `A(γ)`. -/
def lam_fun (hX : Def X) (hA : Fun X A) (ht : Fun (extF X A) t) : Fun X (lamF A t) :=
  .lem "lam.fun" (by
  zintro u hu x hx
  zobtain ⟨a, ha, hau⟩ := hA u hu x hx
  zhave hin : fml% ∀ z, {InT A}⟨x, z, u⟩ ↔ z ∈ a
  · zintro z; zsplit
    · zintro k
      zunfold InT at k
      zobtain ⟨s, hs, hzs⟩ := k
      zhave e := hau s hs
      zrw e using fml%[v] z ∈ v
      zexact hzs
    · zintro k
      zunfold InT
      zexists a; zsplit
      · zexact ha
      · zexact k
  zhave hfun : fml% ∀ z ∈ a, ∃! b, ∃ c, Pair⟨c, x, z⟩ ∧ {t}⟨c, b, u⟩
  · zintro z hz
    zobtain ⟨c, hc⟩ := pairEx x z
    zhave hce : fml% {In (extF X A)}⟨c, u⟩
    · zapply ext_mem hX hA u hu c
      zexists x; zsplit
      · zexact hx
      · zexists z; zsplit
        · zapply hin z; zexact hz
        · zexact hc
    zobtain ⟨b, hb, hbu⟩ := ht u hu c hce
    zexists b; zsplit
    · zexists c; zsplit
      · zexact hc
      · zexact hb
    · zintro b' k
      zobtain ⟨c', hc', hb'⟩ := k
      zhave e := pairUniq x z c' c hc' hc
      zapply hbu b'
      zrw e using fml%[v] {t}⟨v, b', u⟩
      zexact hb'
  zobtain ⟨g, hg⟩ := graph (fml%[z, b] ∃ c, Pair⟨c, x, z⟩ ∧ {t}⟨c, b, u⟩) a hfun
  zhave hE : fml% {lamF A t}⟨x, g, u⟩
  · zunfold lamF
    zintro p; zsplit
    · zintro k
      zobtain ⟨z, hz, b, ⟨c, hc, hb⟩, hp⟩ := hg p k
      zexists z; zsplit
      · zapply hin z; zexact hz
      · zexists c; zsplit
        · zexact hc
        · zexists b; zsplit
          · zexact hb
          · zexact hp
    · zintro k
      zobtain ⟨z, hz, c, hc, b, hb, hp⟩ := k
      zapply hg p
      zexists z; zsplit
      · zapply hin z; zexact hz
      · zexists b; zsplit
        · zexists c; zsplit
          · zexact hc
          · zexact hb
        · zexact hp
  zexists g; zsplit
  · zexact hE
  · zintro g' k
    zunfold lamF at k
    zunfold lamF at hE
    zexact setUniq (fml%[p] ∃ z, {InT A}⟨x, z, u⟩ ∧ ∃ c, Pair⟨c, x, z⟩ ∧ ∃ b, {t}⟨c, b, u⟩ ∧
      Pair⟨p, z, b⟩) g' g k hE)

/-- `λ(γ) ∈ Π(γ)`. -/
def lam_into (hX : Def X) (hA : Fun X A) (hB : Fun (extF X A) B) (ht : Fun (extF X A) t)
    (htm : IntoT (extF X A) t B) : IntoT X (lamF A t) (piF A B) := .lem "lam.into" (by
  zintro u hu x hx y hy
  zhave hap := lam_ap A t u x y hy
  zobtain ⟨S, hS, _⟩ := pi_fun hX hA hB u hu x hx
  zunfold InT
  zexists S; zsplit
  · zexact hS
  · zunfold piF at hS
    zobtain ⟨a, ⟨ha, hau⟩, _, hmem⟩ := hS
    zhave hin : fml% ∀ z, {InT A}⟨x, z, u⟩ ↔ z ∈ a
    · zintro z; zsplit
      · zintro k
        zunfold InT at k
        zobtain ⟨s, hs, hzs⟩ := k
        zhave e := hau s hs
        zrw e using fml%[v] z ∈ v
        zexact hzs
      · zintro k
        zunfold InT
        zexists a; zsplit
        · zexact ha
        · zexact k
    zhave hext : fml% ∀ z, ∀ c, z ∈ a → Pair⟨c, x, z⟩ → {In (extF X A)}⟨c, u⟩
    · zintro z c hz hc
      zapply ext_mem hX hA u hu c
      zexists x; zsplit
      · zexact hx
      · zexists z; zsplit
        · zapply hin z; zexact hz
        · zexact hc
    zapply hmem y; zsplit
    · zunfold Fn_def; zsplit
      · zintro p hp
        zunfold lamF at hy
        zobtain ⟨z, hz, c0, _, b, _, hpzb⟩ := hy p hp
        zexists z; zsplit
        · zapply hin z; zexact hz
        · zexists b; zexact hpzb
      · zintro z hz
        zobtain ⟨c, hc⟩ := pairEx x z
        zobtain ⟨b, hb, hbu⟩ := ht u hu c (hext z c hz hc)
        zexists b; zsplit
        · zapply hap z b; zsplit
          · zapply hin z; zexact hz
          · zexists c; zsplit
            · zexact hc
            · zexact hb
        · zintro b' k
          zobtain ⟨_, c', hc', hb'⟩ := hap z b' k
          zhave e := pairUniq x z c' c hc' hc
          zapply hbu b'
          zrw e using fml%[v] {t}⟨v, b', u⟩
          zexact hb'
    · zintro z hz b k
      zobtain ⟨_, c, hc, hb⟩ := hap z b k
      zexists c; zsplit
      · zexact hc
      · zexact htm u hu c (hext z c hz hc) b hb)

/-- **Congruence**: `λA. t = λA'. t'` if `A = A'` and `t = t'` on `Γ.A`. -/
def lam_congr (hX : Def X) (hA : Fun X A) (eA : FEq X A A') (et : FEq (extF X A) t t') :
    FEq X (lamF A t) (lamF A' t') := .lem "lam.congr" (by
  zhave hA1 := eA
  zhave ht1 := et
  zintro u hu x hx y
  zhave hin : fml% ∀ z, {InT A}⟨x, z, u⟩ ↔ {InT A'}⟨x, z, u⟩
  · zintro z; zunfold InT; zsplit
    · zintro k
      zobtain ⟨s, hs, hzs⟩ := k
      zexists s; zsplit
      · zapply hA1 u hu x hx s; zexact hs
      · zexact hzs
    · zintro k
      zobtain ⟨s, hs, hzs⟩ := k
      zexists s; zsplit
      · zapply hA1 u hu x hx s; zexact hs
      · zexact hzs
  zhave hbody : fml% ∀ p,
      (∃ z, {InT A}⟨x, z, u⟩ ∧ ∃ c, Pair⟨c, x, z⟩ ∧ ∃ b, {t}⟨c, b, u⟩ ∧ Pair⟨p, z, b⟩) ↔
      (∃ z, {InT A'}⟨x, z, u⟩ ∧ ∃ c, Pair⟨c, x, z⟩ ∧ ∃ b, {t'}⟨c, b, u⟩ ∧ Pair⟨p, z, b⟩)
  · zintro p; zsplit
    · zintro k
      zobtain ⟨z, hz, c, hc, b, hb, hp⟩ := k
      zhave hce : fml% {In (extF X A)}⟨c, u⟩
      · zapply ext_mem hX hA u hu c
        zexists x; zsplit
        · zexact hx
        · zexists z; zsplit
          · zexact hz
          · zexact hc
      zexists z; zsplit
      · zapply hin z; zexact hz
      · zexists c; zsplit
        · zexact hc
        · zexists b; zsplit
          · zapply ht1 u hu c hce b; zexact hb
          · zexact hp
    · zintro k
      zobtain ⟨z, hz, c, hc, b, hb, hp⟩ := k
      zhave hz' : fml% {InT A}⟨x, z, u⟩
      · zapply hin z; zexact hz
      zhave hce : fml% {In (extF X A)}⟨c, u⟩
      · zapply ext_mem hX hA u hu c
        zexists x; zsplit
        · zexact hx
        · zexists z; zsplit
          · zexact hz'
          · zexact hc
      zexists z; zsplit
      · zexact hz'
      · zexists c; zsplit
        · zexact hc
        · zexists b; zsplit
          · zapply ht1 u hu c hce b; zexact hb
          · zexact hp
  zunfold lamF
  zsplit
  · zintro k; zintro p; zsplit
    · zintro hp; zapply hbody p; zapply k p; zexact hp
    · zintro hp; zapply k p; zapply hbody p; zexact hp
  · zintro k; zintro p; zsplit
    · zintro hp; zapply hbody p; zapply k p; zexact hp
    · zintro hp; zapply k p; zapply hbody p; zexact hp)

/-! ### Application -/

/-- An element `g` of `Π(x)`, applied to `z ∈ A(x)`. -/
def pi_mem (A B : Fml) : Thm [] (fml% ∀ u, ∀ x, ∀ g, {InT (piF A B)}⟨x, g, u⟩ →
    ∀ z, {InT A}⟨x, z, u⟩ → ∃ b, (Ap⟨g, z, b⟩ ∧ ∀ b', Ap⟨g, z, b'⟩ → b' = b) ∧
      ∃ c, Pair⟨c, x, z⟩ ∧ {InT B}⟨c, b, u⟩) := .lem "pi.mem" (by
  zintro u x g hg z hz
  zunfold InT at hg
  zobtain ⟨y, hy, hgy⟩ := hg
  zunfold piF at hy
  zobtain ⟨a, ⟨_, hau⟩, _, hmem⟩ := hy
  zunfold InT at hz
  zobtain ⟨s, hs, hzs⟩ := hz
  zhave e := hau s hs
  zhave hza : fml% z ∈ a
  · zrw e using fml%[v] z ∈ v
    zexact hzs
  zobtain ⟨hfn, hval⟩ := hmem g hgy
  zunfold Fn_def at hfn
  zobtain ⟨_, hfn2⟩ := hfn
  zobtain ⟨b, hb, hbu⟩ := hfn2 z hza
  zexists b; zsplit
  · zsplit
    · zexact hb
    · zexact hbu
  · zexact hval z hza b hb)

def app_fun (hf : FunC P f) (hfm : IntoTC P f (piF A B)) (ha : FunC P a) (ham : IntoTC P a A) :
    FunC P (appF f a) := .lem "app.fun" (by
  zintro u hu x hx
  zobtain ⟨g, hg, hgu⟩ := hf u hu x hx
  zobtain ⟨z, hz, hzu⟩ := ha u hu x hx
  zobtain ⟨b, ⟨hb, hbu⟩, _⟩ :=
    pi_mem A B u x g (hfm u hu x hx g hg) z (ham u hu x hx z hz)
  zunfold appF
  zexists b; zsplit
  · zexists g; zsplit
    · zexact hg
    · zexists z; zsplit
      · zexact hz
      · zexact hb
  · zintro b' k
    zobtain ⟨g', hg', z', hz', hb'⟩ := k
    zhave e1 := hgu g' hg'
    zhave e2 := hzu z' hz'
    zapply hbu b'
    zrw e1 using fml%[v] Ap⟨v, z, b'⟩
    zrw e2 using fml%[v] Ap⟨g', v, b'⟩
    zexact hb')

/-- `app(f, a) ∈ B[⟨id, a⟩]`. -/
def app_into (hfm : IntoTC P f (piF A B)) (ham : IntoTC P a A) :
    IntoTC P (appF f a) (compF B (pairF idF a)) := .lem "app.into" (by
  zintro u hu x hx y hy
  zunfold appF at hy
  zobtain ⟨g, hg, z, hz, hy'⟩ := hy
  zobtain ⟨b, ⟨_, hbu⟩, c, hc, hcb⟩ :=
    pi_mem A B u x g (hfm u hu x hx g hg) z (ham u hu x hx z hz)
  zhave e := hbu y hy'
  zunfold InT at hcb
  zobtain ⟨s, hs, hbs⟩ := hcb
  zunfold InT
  zexists s; zsplit
  · zexists c; zsplit
    · zunfold pairF
      zexists x; zsplit
      · zrfl
      · zexists z; zsplit
        · zexact hz
        · zexact hc
    · zexact hs
  · zrw ← e using fml%[v] v ∈ s
    zexact hbs)

/-- **Reindexing**: `app(f, a)[σ] = app(f[σ], a[σ])`. -/
def app_sub (hσ : FunC P σ) (ef : FEqC P f' (compF f σ)) (ea : FEqC P a' (compF a σ)) :
    FEqC P (appF f' a') (compF (appF f a) σ) := .lem "app.sub" (by
  zhave hef := ef
  zhave hea := ea
  zintro u hu x hx y
  zobtain ⟨g0, _, hgu⟩ := hσ u hu x hx
  zunfold appF
  zsplit
  · zintro k
    zobtain ⟨h, hh, z, hz, hy⟩ := k
    zobtain ⟨g1, hg1, hh1⟩ := hef u hu x hx h hh
    zobtain ⟨g2, hg2, hz2⟩ := hea u hu x hx z hz
    zhave e1 := hgu g1 hg1
    zhave e2 := hgu g2 hg2
    zexists g1; zsplit
    · zexact hg1
    · zexists h; zsplit
      · zexact hh1
      · zexists z; zsplit
        · zrw ← e1 using fml%[v] {a}⟨v, z, u⟩
          zrw e2 using fml%[v] {a}⟨v, z, u⟩
          zexact hz2
        · zexact hy
  · zintro k
    zobtain ⟨g, hg, h, hh, z, hz, hy⟩ := k
    zexists h; zsplit
    · zapply hef u hu x hx h
      zexists g; zsplit
      · zexact hg
      · zexact hh
    · zexists z; zsplit
      · zapply hea u hu x hx z
        zexists g; zsplit
        · zexact hg
        · zexact hz
      · zexact hy)

/-! ### β and η -/

/-- **β**: `app(λA. t, a) = t[⟨id, a⟩]`. -/
def pi_beta (hl : FunC P (lamF A t)) (ham : IntoTC P a A) :
    FEqC P (appF (lamF A t) a) (compF t (pairF idF a)) := .lem "beta" (by
  zintro u hu x hx y
  zobtain ⟨L, hL, hLu⟩ := hl u hu x hx
  zhave hap := lam_ap A t u x L hL
  zunfold appF pairF
  zsplit
  · zintro k
    zobtain ⟨g, hg, z, hz, hy⟩ := k
    zhave e := hLu g hg
    zhave hy' : fml% Ap⟨L, z, y⟩
    · zrw e using fml%[v] Ap⟨v, z, y⟩
      zexact hy
    zobtain ⟨_, c, hc, hcy⟩ := hap z y hy'
    zexists c; zsplit
    · zexists x; zsplit
      · zrfl
      · zexists z; zsplit
        · zexact hz
        · zexact hc
    · zexact hcy
  · zintro k
    zobtain ⟨c, ⟨x1, e1, z, hz, hc⟩, hcy⟩ := k
    zexists L; zsplit
    · zexact hL
    · zexists z; zsplit
      · zexact hz
      · zapply hap z y; zsplit
        · zexact ham u hu x hx z hz
        · zexists c; zsplit
          · zrw e1 using fml%[v] Pair⟨c, v, z⟩
            zexact hc
          · zexact hcy)

/-- **η**: `λA. app(f[p], q) = f`, for `f ∈ Π A B`, where `f' = f[p]` on `Γ.A`. -/
def pi_eta (hX : Def X) (hA : Fun X A) (hf : Fun X f) (hfm : IntoT X f (piF A B))
    (ef : FEq (extF X A) f' (compF f pF)) : FEq X (lamF A (appF f' qF)) f := .lem "eta" (by
  zhave hef := ef
  zintro u hu x hx y
  zobtain ⟨g, hg, hgu⟩ := hf u hu x hx
  zhave hgP := hfm u hu x hx g hg
  zobtain ⟨a, ha, hau⟩ := hA u hu x hx
  zhave hFn : fml% Fn⟨g, a⟩
  · zunfold InT at hgP
    zobtain ⟨S, hS, hgS⟩ := hgP
    zunfold piF at hS
    zobtain ⟨a', ⟨ha', _⟩, _, hmem⟩ := hS
    zhave e := hau a' ha'
    zobtain ⟨k, _⟩ := hmem g hgS
    zrw e using fml%[v] Fn⟨g, v⟩
    zexact k
  zunfold Fn_def at hFn
  zobtain ⟨hFn1, _⟩ := hFn
  -- at `c = ⟨x, z⟩`: `app(f'(c), q(c)) = g(z)`
  zhave hc : fml% ∀ z, ∀ c, {InT A}⟨x, z, u⟩ → Pair⟨c, x, z⟩ → ∀ b,
      {appF f' qF}⟨c, b, u⟩ ↔ Ap⟨g, z, b⟩
  · zintro z c hz hcp b
    zhave hce : fml% {In (extF X A)}⟨c, u⟩
    · zapply ext_mem hX hA u hu c
      zexists x; zsplit
      · zexact hx
      · zexists z; zsplit
        · zexact hz
        · zexact hcp
    zunfold appF
    zsplit
    · zintro k
      zobtain ⟨h, hh, z', hz', hb⟩ := k
      zobtain ⟨x', hx', hh'⟩ := hef u hu c hce h hh
      zhave e1 := fstPair c x z hcp x' hx'
      zhave e2 := sndPair c x z hcp z' hz'
      zhave e3 : fml% h = g
      · zapply hgu h
        zrw e1 using fml%[v] {f}⟨v, h, u⟩
        zexact hh'
      zrw e3 using fml%[v] Ap⟨v, z, b⟩
      zrw e2 using fml%[v] Ap⟨h, v, b⟩
      zexact hb
    · zintro k
      zexists g; zsplit
      · zapply hef u hu c hce g
        zexists x; zsplit
        · zapply fstPair c x z hcp x; zrfl
        · zexact hg
      · zexists z; zsplit
        · zapply sndPair c x z hcp z; zrfl
        · zexact k
  zhave body : fml% ∀ p, p ∈ g ↔ ∃ z, {InT A}⟨x, z, u⟩ ∧ ∃ c, Pair⟨c, x, z⟩ ∧
      ∃ b, {appF f' qF}⟨c, b, u⟩ ∧ Pair⟨p, z, b⟩
  · zintro p; zsplit
    · zintro hp
      zobtain ⟨z, hz, b, hpb⟩ := hFn1 p hp
      zhave hzA : fml% {InT A}⟨x, z, u⟩
      · zunfold InT
        zexists a; zsplit
        · zexact ha
        · zexact hz
      zobtain ⟨c, hcp⟩ := pairEx x z
      zexists z; zsplit
      · zexact hzA
      · zexists c; zsplit
        · zexact hcp
        · zexists b; zsplit
          · zapply hc z c hzA hcp b
            zunfold Ap_def
            zexists p; zsplit
            · zexact hp
            · zexact hpb
          · zexact hpb
    · zintro k
      zobtain ⟨z, hz, c, hcp, b, hb, hpb⟩ := k
      zhave hap := hc z c hz hcp b hb
      zunfold Ap_def at hap
      zobtain ⟨p', hp', hp'b⟩ := hap
      zhave e := pairUniq z b p' p hp'b hpb
      zrw e using fml%[v] v ∈ g
      zexact hp'
  zunfold lamF
  zsplit
  · zintro k
    zhave e := setUniq (fml%[p] ∃ z, {InT A}⟨x, z, u⟩ ∧ ∃ c, Pair⟨c, x, z⟩ ∧
      ∃ b, {appF f' qF}⟨c, b, u⟩ ∧ Pair⟨p, z, b⟩) y g k body
    zrw ← e using fml%[v] {f}⟨x, v, u⟩
    zexact hg
  · zintro k
    zhave e := hgu y k
    zrw ← e using fml%[v] ∀ p, p ∈ v ↔ ∃ z, {InT A}⟨x, z, u⟩ ∧ ∃ c, Pair⟨c, x, z⟩ ∧
      ∃ b, {appF f' qF}⟨c, b, u⟩ ∧ Pair⟨p, z, b⟩
    zexact body)

/-! ### `Π`, `λ` and `app` in the CwF -/

section
variable {Γ Δ : Obj}

/-- `Π A B`. -/
def Pi (A : Ty Γ) (B : Ty (ext Γ A)) : Ty Γ := ⟨piF A.fml B.fml, pi_fun Γ.ex A.ex B.ex⟩
/-- `λ t : Π A B`, for `t : B` over `Γ.A`. -/
def lam {A : Ty Γ} {B : Ty (ext Γ A)} (t : Tm (ext Γ A) B) : Tm Γ (Pi A B) :=
  ⟨lamF A.fml t.fml, lam_fun Γ.ex A.ex t.ex, lam_into Γ.ex A.ex B.ex t.ex t.mem⟩
/-- `⟨id, a⟩ : Γ → Γ.A`. -/
def inst {A : Ty Γ} (a : Tm Γ A) : Hom Γ (ext Γ A) := pair (Cat.id Γ) (a.conv (FEq.symm A.sub_id))
/-- `app f a : B[⟨id, a⟩]`. -/
def app {A : Ty Γ} {B : Ty (ext Γ A)} (f : Tm Γ (Pi A B)) (a : Tm Γ A) : Tm Γ (B.sub (inst a)) :=
  ⟨appF f.fml a.fml, app_fun f.ex f.mem a.ex a.mem, app_into f.mem a.mem⟩

/-- `σ↑ : Δ.A[σ] → Γ.A`. Its formula is `upS σ`. -/
def upH (σ : Hom Δ Γ) (A : Ty Γ) : Hom (ext Δ (A.sub σ)) (ext Γ A) :=
  pair (comp σ (p (A.sub σ))) ((q (A.sub σ)).conv (FEq.symm (A.sub_comp σ (p _))))

/-- **β**: `app (λ t) a = t[⟨id, a⟩]`. -/
def Pi.beta {A : Ty Γ} {B : Ty (ext Γ A)} (t : Tm (ext Γ A) B) (a : Tm Γ A) :
    TmEq (app (lam t) a) (t.sub (inst a)) := pi_beta (lam t).ex a.mem

/-- **η**: `λ app(f[p], q) = f`. -/
def Pi.eta {A : Ty Γ} {B : Ty (ext Γ A)} (f : Tm Γ (Pi A B)) :
    FEq Γ.fml (lamF A.fml (appF (f.sub (p A)).fml qF)) f.fml :=
  pi_eta Γ.ex A.ex f.ex f.mem (FEq.refl _ _)

/-- **Congruence** of `Π` and `λ`: along `A = A'`, with `B = B'` and `t = t'` on `Γ.A`. -/
def Pi.congr {A A' : Ty Γ} (eA : TyEq A A') (B : Ty (ext Γ A)) (B' : Ty (ext Γ A'))
    (eB : FEq (ext Γ A).fml B.fml B'.fml) : TyEq (Pi A B) (Pi A' B') :=
  pi_congr Γ.ex A.ex eA eB
def lam.congr {A A' : Ty Γ} {B : Ty (ext Γ A)} {B' : Ty (ext Γ A')} (eA : TyEq A A')
    (t : Tm (ext Γ A) B) (t' : Tm (ext Γ A') B') (et : FEq (ext Γ A).fml t.fml t'.fml) :
    TmEq (lam t) (lam t') := lam_congr Γ.ex A.ex eA et

/-- **Stability under reindexing**: `(Π A B)[σ] = Π A[σ] B[σ↑]`, `(λ t)[σ] = λ t[σ↑]`, and
`(app f a)[σ] = app f[σ] a[σ]`. -/
def Pi.sub (A : Ty Γ) (B : Ty (ext Γ A)) (σ : Hom Δ Γ) :
    TyEq ((Pi A B).sub σ) (Pi (A.sub σ) (B.sub (upH σ A))) :=
  FEq.symm (pi_sub σ.ex (FEq.refl _ _) (FEq.refl _ _))
def lam.sub {A : Ty Γ} {B : Ty (ext Γ A)} (t : Tm (ext Γ A) B) (σ : Hom Δ Γ) :
    TmEq ((lam t).sub σ) (lam (t.sub (upH σ A))) :=
  FEq.symm (lam_sub σ.ex (FEq.refl _ _) (FEq.refl _ _))
def app.sub {A : Ty Γ} {B : Ty (ext Γ A)} (f : Tm Γ (Pi A B)) (a : Tm Γ A) (σ : Hom Δ Γ) :
    TmEq ((app f a).sub σ) (app ((f.sub σ).conv (Pi.sub A B σ)) (a.sub σ)) :=
  FEq.symm (app_sub σ.ex (FEq.refl _ _) (FEq.refl _ _))
end

end TTinZFC.CwF
