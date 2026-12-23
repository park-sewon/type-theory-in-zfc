import TTinZFC.Prop
import TTinZFC.Trees
/-!
# W-types in the category with families

* `W(γ)` (`wF`): the set of trees `Wt(K)` (`Trees.lean`) of the family
  `K = λ(γ) = {⟨a, B(⟨γ, a⟩)⟩ | a ∈ A(γ)}`. It is the operation `WOp` composed with `λ`, as `Σ` is.
* `sup a f` (`supF`): the tree `sup(a(γ), f(γ))`, the operation `SupOp` composed with the pair.
* `wrec A B d w` (`recF`): the value at `w(γ)` of the recursion on the trees of `λ(γ)` whose step is
  `d` at the point `⟨⟨⟨γ, a⟩, f⟩, h⟩` (`StepD`, `RecAt`).

W is a set (`W_fun`), in `U` if `A` and `B` are (`W_intoU`); `sup` is a tree (`sup_fun`,
`sup_into`). The step `d` is a term over the context `Γ, x : A, f : B → W, h : Π b : B. C(f b)`,
whose types are given by formulas equal to those of the CwF (`WF`, `WH`); its points are
`⟨⟨⟨γ, a⟩, f⟩, h⟩` with `f : B(⟨γ, a⟩) → W(γ)` (`fw_mem`) and `h(b) ∈ C(⟨γ, f(b)⟩)` (`fh_mem`). By
recursion on the trees (`recEx`) the recursion has exactly one value, in `C[⟨id, w⟩]` (`rec_core`,
`rec_val`, `rec_fun`, `rec_into`); congruence (`rec_eq`), the computation rule (`rec_beta`,
`rec_betaR`) and stability under reindexing (`rec_sub`), pointwise.
-/

namespace TTinZFC.CwF
open Fml Tac Lib Cat

/-- `y` is the set of trees of `K`. -/
def WOp : Fml := fml%[K, y, u] Wt⟨y, K⟩
/-- `W A B`: `WOp` composed with the family `λ A. B`. -/
def wF (A B : Fml) : Fml := compF WOp (lamF A B)
/-- `s = sup a f`, for `c = ⟨a, f⟩`. -/
def SupOp : Fml := fml%[c, s, u] ∃ a, ∃ f, Pair⟨c, a, f⟩ ∧ Sup⟨s, a, f⟩
/-- `sup a f`: `SupOp` composed with the pair `⟨a, f⟩`. -/
def supF (a f : Fml) : Fml := compF SupOp (pairF a f)

variable {X P σ A A' B B' C a f d d' w w' R : Fml}

/-- `WOp` is an operation (`wEx`, `wUniq`). -/
def WOp_op : Op WOp := .lem "W.op" (by
  zintro u K
  zobtain ⟨y, hy⟩ := wEx K
  zunfold WOp
  zexists y; zsplit
  · zexact hy
  · zintro y' k; zexact wUniq K y y' hy k)

/-- `(t ∘ p)(⟨x, z⟩) = t(x)`. -/
def compP_at (t : Fml) : Thm [] (fml% ∀ u, ∀ c, ∀ x, ∀ z, Pair⟨c, x, z⟩ → ∀ v,
    {compF t pF}⟨c, v, u⟩ ↔ {t}⟨x, v, u⟩) := .lem "compP.at" (by
  zintro u c x z hc v
  zsplit
  · zintro k
    zobtain ⟨x', hx', ht⟩ := k
    zhave e := fstPair c x z hc x' hx'
    zrw e using fml%[y] {t}⟨y, v, u⟩
    zexact ht
  · zintro k
    zexists x; zsplit
    · zapply fstPair c x z hc x; zrfl
    · zexact k)

/-- The family `λ(γ)` is a function: each label has one branching. -/
def lam_funK (hX : Def X) (hA : Fun X A) (hB : Fun (extF X A) B) : Thm [] (fml% ∀ u, GUf⟨u⟩ →
    ∀ x, {In X}⟨x, u⟩ → ∀ K, {lamF A B}⟨x, K, u⟩ → FunK⟨K⟩) := .lem "lam.funK" (by
  zintro u hu x hx K hK
  zobtain ⟨a, ha, _⟩ := hA u hu x hx
  zhave hfn := lam_fn hX hA hB u hu x hx K hK a ha
  zunfold FunK_def
  zintro b d d' h1 h2
  zexact apUniq K a b d d' hfn h1 h2)

/-- `W(γ)` is a set. -/
def W_fun (hX : Def X) (hA : Fun X A) (hB : Fun (extF X A) B) : Fun X (wF A B) :=
  op_fun WOp_op (lam_fun hX hA hB)

/-- **`W A B : Type`** for `A : Type` and `B : Type` over `Γ.A`: `W(γ)` is a subset of
`𝒫𝒫(ω × M) ∈ u`, for `M = A(γ) ∪ ⋃_{a ∈ A(γ)} B(⟨γ, a⟩) ∈ u` (`ppU`, `closedPP`). -/
def W_intoU (hX : Def X) (hA : Fun X A) (hAU : IntoT X A UF) (hB : Fun (extF X A) B)
    (hBU : IntoT (extF X A) B UF) : IntoT X (wF A B) UF := .lem "W.intoU" (by
  zintro u hu x hx y hy
  zunfold UF InT
  zexists u; zsplit
  · zrfl
  zunfold wF at hy
  zobtain ⟨K, hK, hyK⟩ := hy
  zunfold WOp at hyK
  zobtain ⟨a, ha, _⟩ := hA u hu x hx
  zobtain ⟨haU, w0, hw0u, hw0⟩ := body_union hX hA hAU hB hBU u hu x hx a ha
  zobtain ⟨M, hMu, hM⟩ := guUn2 u hu a haU w0 hw0u
  zunfold Un2_def at hM
  zobtain ⟨N, hNu, hN⟩ := guInd u hu
  zhave hbd : fml% BdF⟨K, M⟩
  · zunfold BdF_def
    zintro a' dd had
    zobtain ⟨ha', c, hc, hB'⟩ := lam_ap A B u x K hK a' dd had
    zhave ha'a : fml% a' ∈ a
    · zapply val_mem hA u hu x hx a ha a'; zexact ha'
    zsplit
    · zapply hM a'; zleft; zexact ha'a
    · zintro b hb
      zapply hM b; zright
      zapply hw0 a' ha'a c hc b
      zunfold InT
      zexists dd; zsplit
      · zexact hB'
      · zexact hb
  zobtain ⟨Z, hZu, hZ⟩ := ppU u hu N hNu M hMu
  zhave hcl := closedPP N M K Z hN hbd hZ
  zapply guSub u hu Z hZu y
  zunfold Sub_def
  zintro t ht
  zexact wSub K y Z hyK hcl t ht)

/-! ### `sup` -/

/-- For `a : A` and `f : B[a] → W`, at `γ`: `⟨a(γ), d⟩ ∈ λ(γ)` and `f(γ) : d → W(γ)`. -/
def sup_pt (hX : Def X) (hA : Fun X A) (hB : Fun (extF X A) B) (ha : Fun X a)
    (ham : IntoT X a A) (hfm : IntoT X f (piF (compF B (pairF idF a)) (compF (wF A B) pF))) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X}⟨x, u⟩ → ∀ a0, {a}⟨x, a0, u⟩ → ∀ g, {f}⟨x, g, u⟩ →
      ∀ K, {lamF A B}⟨x, K, u⟩ → ∀ y, Wt⟨y, K⟩ → ∃ dd, Ap⟨K, a0, dd⟩ ∧ FnTo⟨g, dd, y⟩) :=
  .lem "sup.pt" (by
  zintro u hu x hx a0 ha0 g hg K hK y hy
  zhave k := hfm u hu x hx g hg
  zunfold InT at k
  zobtain ⟨S, hS, hgS⟩ := k
  zunfold piF at hS
  zobtain ⟨dd, ⟨c, hc, hBc⟩, hmem⟩ := hS
  zunfold pairF at hc
  zobtain ⟨x', ex', a', ha', hc'⟩ := hc
  zhave ea := Fun.uniq ha u hu x hx a0 ha0 a' ha'
  zhave hc1 : fml% Pair⟨c, x, a0⟩
  · zrw ea using fml%[v] Pair⟨c, x, v⟩
    zrw ex' using fml%[v] Pair⟨c, v, a'⟩
    zexact hc'
  zobtain ⟨hfn, hval⟩ := hmem g hgS
  zexists dd; zsplit
  · zapply lam_ap A B u x K hK a0 dd; zsplit
    · zexact ham u hu x hx a0 ha0
    · zexists c; zsplit
      · zexact hc1
      · zexact hBc
  · zunfold FnTo_def; zsplit
    · zexact hfn
    · zintro b t hbt
      zhave hb := apDom g dd b t hfn hbt
      zobtain ⟨c2, hc2, ht⟩ := hval b hb t hbt
      zunfold InT at ht
      zobtain ⟨s, hs, hts⟩ := ht
      zhave hs' : fml% {wF A B}⟨x, s, u⟩
      · zapply compP_at (wF A B) u c2 x b hc2 s; zexact hs
      zunfold wF at hs'
      zobtain ⟨K', hK', hsK'⟩ := hs'
      zunfold WOp at hsK'
      zhave eK := Fun.uniq (lam_fun hX hA hB) u hu x hx K hK K' hK'
      zhave hsK : fml% Wt⟨s, K⟩
      · zrw eK using fml%[v] Wt⟨s, v⟩
        zexact hsK'
      zhave es := wUniq K y s hy hsK
      zrw es using fml%[v] t ∈ v
      zexact hts)

/-- `sup a f` has exactly one value (`supEx`, `supUniq`). -/
def sup_fun (hX : Def X) (hA : Fun X A) (hB : Fun (extF X A) B) (ha : Fun X a)
    (ham : IntoT X a A) (hf : Fun X f)
    (hfm : IntoT X f (piF (compF B (pairF idF a)) (compF (wF A B) pF))) : Fun X (supF a f) :=
  .lem "sup.fun" (by
  zintro u hu x hx
  zobtain ⟨a0, ha0, ha0u⟩ := ha u hu x hx
  zobtain ⟨g, hg, hgu⟩ := hf u hu x hx
  zobtain ⟨K, hK, _⟩ := lam_fun hX hA hB u hu x hx
  zobtain ⟨y, hy⟩ := wEx K
  zobtain ⟨dd, had, hfd⟩ := sup_pt hX hA hB ha ham hfm u hu x hx a0 ha0 g hg K hK y hy
  zobtain ⟨s, hs⟩ := supEx K y hy a0 dd had g hfd
  zobtain ⟨c, hc⟩ := pairEx a0 g
  zunfold supF
  zexists s; zsplit
  · zexists c; zsplit
    · zunfold pairF
      zexists a0; zsplit
      · zexact ha0
      · zexists g; zsplit
        · zexact hg
        · zexact hc
    · zunfold SupOp
      zexists a0; zexists g; zsplit
      · zexact hc
      · zexact hs
  · zintro s' k
    zobtain ⟨c', hc', hs'⟩ := k
    zunfold pairF at hc'
    zobtain ⟨a1, ha1, g1, hg1, hc1⟩ := hc'
    zunfold SupOp at hs'
    zobtain ⟨a2, g2, hc2, hs2⟩ := hs'
    zobtain ⟨e1, e2⟩ := pairInj a1 g1 a2 g2 c' hc1 hc2
    zhave e3 := ha0u a1 ha1
    zhave e4 := hgu g1 hg1
    zhave hs3 : fml% Sup⟨s', a0, g⟩
    · zrw e3 using fml%[v] Sup⟨s', v, g⟩
      zrw e4 using fml%[v] Sup⟨s', a1, v⟩
      zrw ← e1 using fml%[v] Sup⟨s', v, g1⟩
      zrw ← e2 using fml%[v] Sup⟨s', a2, v⟩
      zexact hs2
    zexact supUniq s s' a0 g hs hs3)

/-- **`sup a f : W A B`**: `W(γ)` is closed under `sup` (`wClosed`). -/
def sup_into (hX : Def X) (hA : Fun X A) (hB : Fun (extF X A) B) (ha : Fun X a)
    (ham : IntoT X a A) (hfm : IntoT X f (piF (compF B (pairF idF a)) (compF (wF A B) pF))) :
    IntoT X (supF a f) (wF A B) := .lem "sup.into" (by
  zintro u hu x hx s hs
  zunfold supF at hs
  zobtain ⟨c, hc, hs'⟩ := hs
  zunfold pairF at hc
  zobtain ⟨a0, ha0, g, hg, hc'⟩ := hc
  zunfold SupOp at hs'
  zobtain ⟨a1, g1, hc1, hs1⟩ := hs'
  zobtain ⟨e1, e2⟩ := pairInj a0 g a1 g1 c hc' hc1
  zobtain ⟨K, hK, _⟩ := lam_fun hX hA hB u hu x hx
  zobtain ⟨y, hy⟩ := wEx K
  zobtain ⟨dd, had, hfd⟩ := sup_pt hX hA hB ha ham hfm u hu x hx a0 ha0 g hg K hK y hy
  zhave hs2 : fml% Sup⟨s, a0, g⟩
  · zrw ← e1 using fml%[v] Sup⟨s, v, g⟩
    zrw ← e2 using fml%[v] Sup⟨s, a1, v⟩
    zexact hs1
  zhave hcl := wClosed K y hy
  zunfold Closed_def at hcl
  zunfold InT
  zexists y; zsplit
  · zunfold wF WOp
    zexists K; zsplit
    · zexact hK
    · zexact hy
  · zexact hcl a0 dd had g hfd s hs2)

/-! ### The recursion -/

/-- The step `d` at the point `⟨⟨⟨x, a⟩, f⟩, h⟩` has the value `v`. -/
def StepD (d : Fml) : Fml := fml%[a, f, h, v, x, u] ∃ c1, Pair⟨c1, x, a⟩ ∧ ∃ c2, Pair⟨c2, c1, f⟩ ∧
  ∃ c3, Pair⟨c3, c2, h⟩ ∧ {d}⟨c3, v, u⟩
/-- `v` is the value at the tree `w` of the recursion with step `d`, on the trees of `λ(x)`. -/
def RecAt (A B d : Fml) : Fml := fml%[x, w, v, u] ∃ K, {lamF A B}⟨x, K, u⟩ ∧ ∃ y, Wt⟨y, K⟩ ∧
  {ValT (StepD d)}⟨w, v, K, y, x, u⟩
/-- `wrec A B d w`: the value of the recursion at `w(x)`. -/
def recF (A B d w : Fml) : Fml := fml%[x, v, u] ∃ w0, {w}⟨x, w0, u⟩ ∧ {RecAt A B d}⟨x, w0, v, u⟩

/-- `p ∘ p ∘ p : Γ.A.F.H → Γ`. -/
def rho3 : Fml := compF (compF pF pF) pF
/-- `⟨p³, app(var 1, var 0)⟩ : Γ.A.F.B → Γ.W`, the point `⟨γ, f(b)⟩`. -/
def subF : Fml := pairF rho3 (appF (compF qF pF) qF)
/-- `⟨p³, sup(var 2, var 1)⟩ : Γ.A.F.H → Γ.W`, the point `⟨γ, sup a f⟩`. -/
def supH : Fml := pairF rho3 (supF (compF (compF qF pF) pF) (compF qF pF))

/-- `p³(⟨⟨⟨x, a⟩, f⟩, h⟩) = x`. -/
def rho3_at : Thm [] (fml% ∀ u, ∀ c1, ∀ x, ∀ a, ∀ c2, ∀ f, ∀ c3, ∀ h, Pair⟨c1, x, a⟩ →
    Pair⟨c2, c1, f⟩ → Pair⟨c3, c2, h⟩ → ∀ v, {rho3}⟨c3, v, u⟩ ↔ v = x) := .lem "rho3.at" (by
  zintro u c1 x a c2 f c3 h h1 h2 h3 v
  zunfold rho3
  zsplit
  · zintro k
    zobtain ⟨y1, hy1, y2, hy2, hv⟩ := k
    zhave e1 := fstPair c3 c2 h h3 y1 hy1
    zhave hy2' : fml% Fst⟨c2, y2⟩
    · zrw e1 using fml%[z] Fst⟨z, y2⟩
      zexact hy2
    zhave e2 := fstPair c2 c1 f h2 y2 hy2'
    zhave hv' : fml% Fst⟨c1, v⟩
    · zrw e2 using fml%[z] Fst⟨z, v⟩
      zexact hv
    zexact fstPair c1 x a h1 v hv'
  · zintro k
    zexists c2; zsplit
    · zapply fstPair c3 c2 h h3 c2; zrfl
    zexists c1; zsplit
    · zapply fstPair c2 c1 f h2 c1; zrfl
    · zapply fstPair c1 x a h1 v; zexact k)

/-- `subF(⟨⟨⟨x, a⟩, g⟩, b⟩) = ⟨x, g(b)⟩`. -/
def subF_at : Thm [] (fml% ∀ u, ∀ c1, ∀ x, ∀ a, ∀ c2, ∀ g, ∀ c, ∀ b, Pair⟨c1, x, a⟩ →
    Pair⟨c2, c1, g⟩ → Pair⟨c, c2, b⟩ → ∀ c', {subF}⟨c, c', u⟩ ↔
      ∃ t, Ap⟨g, b, t⟩ ∧ Pair⟨c', x, t⟩) := .lem "subF.at" (by
  zintro u c1 x a c2 g c b h1 h2 h3 c'
  zunfold subF pairF appF
  zsplit
  · zintro k
    zobtain ⟨s, hs, t, ⟨g', ⟨y, hy, hg'⟩, z', hz', ht⟩, hc'⟩ := k
    zhave es := rho3_at u c1 x a c2 g c b h1 h2 h3 s hs
    zhave ey := fstPair c c2 b h3 y hy
    zhave hg2 : fml% Snd⟨c2, g'⟩
    · zrw ey using fml%[z] Snd⟨z, g'⟩
      zexact hg'
    zhave eg := sndPair c2 c1 g h2 g' hg2
    zhave ez := sndPair c c2 b h3 z' hz'
    zexists t; zsplit
    · zrw eg using fml%[z] Ap⟨z, b, t⟩
      zrw ez using fml%[z] Ap⟨g', z, t⟩
      zexact ht
    · zrw es using fml%[z] Pair⟨c', z, t⟩
      zexact hc'
  · zintro k
    zobtain ⟨t, ht, hc'⟩ := k
    zexists x; zsplit
    · zapply rho3_at u c1 x a c2 g c b h1 h2 h3 x; zrfl
    zexists t; zsplit
    · zexists g; zsplit
      · zexists c2; zsplit
        · zapply fstPair c c2 b h3 c2; zrfl
        · zapply sndPair c2 c1 g h2 g; zrfl
      · zexists b; zsplit
        · zapply sndPair c c2 b h3 b; zrfl
        · zexact ht
    · zexact hc')

/-- `supH(⟨⟨⟨x, a⟩, g⟩, h⟩) = ⟨x, sup a g⟩`. -/
def supH_at : Thm [] (fml% ∀ u, ∀ c1, ∀ x, ∀ a, ∀ c2, ∀ g, ∀ c3, ∀ h, Pair⟨c1, x, a⟩ →
    Pair⟨c2, c1, g⟩ → Pair⟨c3, c2, h⟩ → ∀ c', {supH}⟨c3, c', u⟩ ↔
      ∃ s, Sup⟨s, a, g⟩ ∧ Pair⟨c', x, s⟩) := .lem "supH.at" (by
  zintro u c1 x a c2 g c3 h h1 h2 h3 c'
  zunfold supH pairF supF SupOp
  zsplit
  · zintro k
    zobtain ⟨s0, hs0, z, ⟨cc, ⟨a', ⟨y1, hy1, y2, hy2, ha'⟩, g', ⟨y3, hy3, hg'⟩, hcc⟩,
      a2, g2, hcc2, hz⟩, hc'⟩ := k
    zhave es := rho3_at u c1 x a c2 g c3 h h1 h2 h3 s0 hs0
    zhave e1 := fstPair c3 c2 h h3 y1 hy1
    zhave hy2' : fml% Fst⟨c2, y2⟩
    · zrw e1 using fml%[v] Fst⟨v, y2⟩
      zexact hy2
    zhave e2 := fstPair c2 c1 g h2 y2 hy2'
    zhave ha'' : fml% Snd⟨c1, a'⟩
    · zrw e2 using fml%[v] Snd⟨v, a'⟩
      zexact ha'
    zhave ea := sndPair c1 x a h1 a' ha''
    zhave e3 := fstPair c3 c2 h h3 y3 hy3
    zhave hg'' : fml% Snd⟨c2, g'⟩
    · zrw e3 using fml%[v] Snd⟨v, g'⟩
      zexact hg'
    zhave eg := sndPair c2 c1 g h2 g' hg''
    zobtain ⟨ea2, eg2⟩ := pairInj a' g' a2 g2 cc hcc hcc2
    zexists z; zsplit
    · zrw ea using fml%[v] Sup⟨z, v, g⟩
      zrw eg using fml%[v] Sup⟨z, a', v⟩
      zrw ← ea2 using fml%[v] Sup⟨z, v, g'⟩
      zrw ← eg2 using fml%[v] Sup⟨z, a2, v⟩
      zexact hz
    · zrw es using fml%[v] Pair⟨c', v, z⟩
      zexact hc'
  · zintro k
    zobtain ⟨s, hs, hc'⟩ := k
    zobtain ⟨cc, hcc⟩ := pairEx a g
    zexists x; zsplit
    · zapply rho3_at u c1 x a c2 g c3 h h1 h2 h3 x; zrfl
    zexists s; zsplit
    · zexists cc; zsplit
      · zexists a; zsplit
        · zexists c2; zsplit
          · zapply fstPair c3 c2 h h3 c2; zrfl
          · zexists c1; zsplit
            · zapply fstPair c2 c1 g h2 c1; zrfl
            · zapply sndPair c1 x a h1 a; zrfl
        · zexists g; zsplit
          · zexists c2; zsplit
            · zapply fstPair c3 c2 h h3 c2; zrfl
            · zapply sndPair c2 c1 g h2 g; zrfl
          · zexact hcc
      · zexists a; zexists g; zsplit
        · zexact hcc
        · zexact hs
    · zexact hc')

/-- The step at `⟨⟨⟨x, a⟩, f⟩, h⟩` is `d` at that point. -/
def stepD_pt (d : Fml) : Thm [] (fml% ∀ u, ∀ x, ∀ a, ∀ f, ∀ h, ∀ c1, ∀ c2, ∀ c3,
    Pair⟨c1, x, a⟩ → Pair⟨c2, c1, f⟩ → Pair⟨c3, c2, h⟩ → ∀ v,
    {StepD d}⟨a, f, h, v, x, u⟩ ↔ {d}⟨c3, v, u⟩) := .lem "stepD.pt" (by
  zintro u x a f h c1 c2 c3 h1 h2 h3 v
  zunfold StepD
  zsplit
  · zintro k
    zobtain ⟨c1', h1', c2', h2', c3', h3', hd⟩ := k
    zhave e1 := pairUniq x a c1' c1 h1' h1
    zhave h2'' : fml% Pair⟨c2', c1, f⟩
    · zrw e1 using fml%[z] Pair⟨c2', z, f⟩
      zexact h2'
    zhave e2 := pairUniq c1 f c2' c2 h2'' h2
    zhave h3'' : fml% Pair⟨c3', c2, h⟩
    · zrw e2 using fml%[z] Pair⟨c3', z, h⟩
      zexact h3'
    zhave e3 := pairUniq c2 h c3' c3 h3'' h3
    zrw e3 using fml%[z] {d}⟨z, v, u⟩
    zexact hd
  · zintro k
    zexists c1; zsplit
    · zexact h1
    zexists c2; zsplit
    · zexact h2
    zexists c3; zsplit
    · zexact h3
    · zexact k)

/-- `σ↑(⟨x, a⟩) = ⟨σ(x), a⟩`. -/
def upS_pt (P σ : Fml) : Thm [] (fml% ∀ u, ∀ x, {P}⟨x, u⟩ → ∀ g, {σ}⟨x, g, u⟩ → ∀ a, ∀ c, ∀ c',
    Pair⟨c, x, a⟩ → Pair⟨c', g, a⟩ → {upC P}⟨c, u⟩ ∧ {upS σ}⟨c, c', u⟩) := .lem "upS.pt" (by
  zintro u x hx g hg a c c' hc hc'
  zsplit
  · zunfold upC
    zexists x; zsplit
    · zexact hx
    · zexists a; zexact hc
  · zunfold upS pairF
    zexists g; zsplit
    · zexists x; zsplit
      · zapply fstPair c x a hc x; zrfl
      · zexact hg
    · zexists a; zsplit
      · zapply sndPair c x a hc a; zrfl
      · zexact hc')

/-! ### Reindexing the recursion, pointwise -/

/-- The recursion at `x` and at `g` has the same values, if `λ` and the step have. -/
def rec_pt0 (A B d A' B' d' : Fml) : Thm [] (fml% ∀ u, ∀ x, ∀ g,
    (∀ K, {lamF A' B'}⟨x, K, u⟩ ↔ {lamF A B}⟨g, K, u⟩) →
    (∀ a, ∀ f, ∀ h, ∀ v, {StepD d'}⟨a, f, h, v, x, u⟩ ↔ {StepD d}⟨a, f, h, v, g, u⟩) →
    ∀ w, ∀ v, {RecAt A' B' d'}⟨x, w, v, u⟩ → {RecAt A B d}⟨g, w, v, u⟩) := .lem "rec.pt0" (by
  zintro u x g hL hD w0 v k
  zunfold RecAt at k
  zobtain ⟨K, hK, y, hy, hv⟩ := k
  zunfold RecAt
  zexists K; zsplit
  · zapply hL K; zexact hK
  zexists y; zsplit
  · zexact hy
  · zexact valCongr (StepD d') (StepD d) x g u hD w0 v K y hv)

/-- **Reindexing the recursion at a point**: if `σ(x) = g`, the recursion of the reindexed data at
`x` is the recursion at `g`. The step is compared at `σ↑³(⟨⟨⟨x, a⟩, f⟩, h⟩) = ⟨⟨⟨g, a⟩, f⟩, h⟩`. -/
def rec_ptC (hσ : FunC P σ) (eA : FEqC P A' (compF A σ))
    (eB : FEqC (upC P) B' (compF B (upS σ)))
    (ed : FEqC (upC (upC (upC P))) d' (compF d (upS (upS (upS σ))))) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {P}⟨x, u⟩ → ∀ g, {σ}⟨x, g, u⟩ → ∀ w, ∀ v,
      {RecAt A' B' d'}⟨x, w, v, u⟩ ↔ {RecAt A B d}⟨g, w, v, u⟩) := .lem "rec.ptC" (by
  zintro u hu x hx g hg
  zhave hL := comp_pt hσ (lam_sub hσ eA eB) u hu x hx g hg
  zhave hD : fml% ∀ a, ∀ f, ∀ h, ∀ v,
      {StepD d'}⟨a, f, h, v, x, u⟩ ↔ {StepD d}⟨a, f, h, v, g, u⟩
  · zintro a f h v
    zobtain ⟨c1, hc1⟩ := pairEx x a
    zobtain ⟨c2, hc2⟩ := pairEx c1 f
    zobtain ⟨c3, hc3⟩ := pairEx c2 h
    zobtain ⟨e1, he1⟩ := pairEx g a
    zobtain ⟨e2, he2⟩ := pairEx e1 f
    zobtain ⟨e3, he3⟩ := pairEx e2 h
    zobtain ⟨k1, s1⟩ := upS_pt P σ u x hx g hg a c1 e1 hc1 he1
    zobtain ⟨k2, s2⟩ := upS_pt (upC P) (upS σ) u c1 k1 e1 s1 f c2 e2 hc2 he2
    zobtain ⟨k3, s3⟩ := upS_pt (upC (upC P)) (upS (upS σ)) u c2 k2 e2 s2 h c3 e3 hc3 he3
    zhave hdd := comp_pt (upS_fun (upS_fun (upS_fun hσ))) ed u hu c3 k3 e3 s3 v
    zsplit
    · zintro k
      zapply stepD_pt d u g a f h e1 e2 e3 he1 he2 he3 v
      zapply hdd
      zapply stepD_pt d' u x a f h c1 c2 c3 hc1 hc2 hc3 v
      zexact k
    · zintro k
      zapply stepD_pt d' u x a f h c1 c2 c3 hc1 hc2 hc3 v
      zapply hdd
      zapply stepD_pt d u g a f h e1 e2 e3 he1 he2 he3 v
      zexact k
  zintro w0 v
  zsplit
  · zintro k; zexact rec_pt0 A B d A' B' d' u x g hL hD w0 v k
  · zintro k
    zhave hL' : fml% ∀ K, {lamF A B}⟨g, K, u⟩ ↔ {lamF A' B'}⟨x, K, u⟩
    · zintro K; zsplit
      · zintro m; zapply hL K; zexact m
      · zintro m; zapply hL K; zexact m
    zhave hD' : fml% ∀ a, ∀ f, ∀ h, ∀ v,
        {StepD d}⟨a, f, h, v, g, u⟩ ↔ {StepD d'}⟨a, f, h, v, x, u⟩
    · zintro a f h v'; zsplit
      · zintro m; zapply hD a f h v'; zexact m
      · zintro m; zapply hD a f h v'; zexact m
    zexact rec_pt0 A' B' d' A B d u g x hL' hD' w0 v k)

/-- **Reindexing**: `(wrec A B d w)[σ] = wrec A[σ] B[σ↑] d[σ↑↑↑] w[σ]`, over a class. -/
def rec_sub (hσ : FunC P σ) (eA : FEqC P A' (compF A σ))
    (eB : FEqC (upC P) B' (compF B (upS σ)))
    (ed : FEqC (upC (upC (upC P))) d' (compF d (upS (upS (upS σ)))))
    (ew : FEqC P w' (compF w σ)) : FEqC P (recF A' B' d' w') (compF (recF A B d w) σ) :=
  pt_sub hσ (.lem "rec.pt" (by
  zintro u hu x hx g hg v
  zhave hW := comp_pt hσ ew u hu x hx g hg
  zhave hR := rec_ptC hσ eA eB ed u hu x hx g hg
  zunfold recF
  zsplit
  · zintro k
    zobtain ⟨w0, hw0, hr⟩ := k
    zexists w0; zsplit
    · zapply hW w0; zexact hw0
    · zapply hR w0 v; zexact hr
  · zintro k
    zobtain ⟨w0, hw0, hr⟩ := k
    zexists w0; zsplit
    · zapply hW w0; zexact hw0
    · zapply hR w0 v; zexact hr))

/-- **Congruence** in the tree: `wrec A B d w = wrec A B d w'` for `w = w'`, over a class. -/
def rec_congrW (ew : FEqC P w w') : FEqC P (recF A B d w) (recF A B d w') := .lem "rec.congrW" (by
  zhave hw := ew
  zintro u hu x hx v
  zunfold recF
  zsplit
  · zintro k
    zobtain ⟨w0, hw0, hr⟩ := k
    zexists w0; zsplit
    · zapply hw u hu x hx w0; zexact hw0
    · zexact hr
  · zintro k
    zobtain ⟨w0, hw0, hr⟩ := k
    zexists w0; zsplit
    · zapply hw u hu x hx w0; zexact hw0
    · zexact hr)

/-! ### The context of the step

`Γ, x : A, f : B → W, h : Π b : B. C(f b)`. Its types are given by formulas `FW` and `FH` equal to
the formulas of the CwF: `FW = Π B W[p][p]` (`WF`) and `FH = Π B[p] C[subF]` (`WH`). -/

/-- The hypotheses on `Γ, x : A, f : B → W`. -/
structure WF (X A B FW : Fml) where
  hX : Def X
  hA : Fun X A
  hB : Fun (extF X A) B
  eFW : FEq (extF X A) FW (piF B (compF (compF (wF A B) pF) pF))

/-- The hypotheses on `Γ, x : A, f : B → W, h : Π b : B. C(f b)`. -/
structure WH (X A B C FW FH : Fml) extends WF X A B FW where
  hC : Fun (extF X (wF A B)) C
  eFH : FEq (extF (extF X A) FW) FH (piF (compF B pF) (compF C subF))

/-- `W[p][p](⟨⟨x, a⟩, z⟩) = W(x)`. -/
def wpp_at (hX : Def X) (hA : Fun X A) (hB : Fun (extF X A) B) : Thm [] (fml% ∀ u, GUf⟨u⟩ →
    ∀ x, {In X}⟨x, u⟩ → ∀ K, {lamF A B}⟨x, K, u⟩ → ∀ y, Wt⟨y, K⟩ → ∀ a0, ∀ c1, ∀ z, ∀ c,
    Pair⟨c1, x, a0⟩ → Pair⟨c, c1, z⟩ → ∀ b,
    {InT (compF (compF (wF A B) pF) pF)}⟨c, b, u⟩ ↔ b ∈ y) := .lem "wpp.at" (by
  zintro u hu x hx K hK y hy a0 c1 z c h1 h2 b
  zunfold InT
  zsplit
  · zintro k
    zobtain ⟨s, hs, hbs⟩ := k
    zhave hs1 : fml% {compF (wF A B) pF}⟨c1, s, u⟩
    · zapply compP_at (compF (wF A B) pF) u c c1 z h2 s; zexact hs
    zhave hs2 : fml% {wF A B}⟨x, s, u⟩
    · zapply compP_at (wF A B) u c1 x a0 h1 s; zexact hs1
    zunfold wF at hs2
    zobtain ⟨K', hK', hsK'⟩ := hs2
    zunfold WOp at hsK'
    zhave eK := Fun.uniq (lam_fun hX hA hB) u hu x hx K hK K' hK'
    zhave hsK : fml% Wt⟨s, K⟩
    · zrw eK using fml%[v] Wt⟨s, v⟩
      zexact hsK'
    zhave es := wUniq K y s hy hsK
    zrw es using fml%[v] b ∈ v
    zexact hbs
  · zintro k
    zexists y; zsplit
    · zapply compP_at (compF (wF A B) pF) u c c1 z h2 y
      zapply compP_at (wF A B) u c1 x a0 h1 y
      zunfold wF WOp
      zexists K; zsplit
      · zexact hK
      · zexact hy
    · zexact k)

namespace WF
variable {FW Bw : Fml} (S : WF X A B FW)

def hX1 : Def (extF X A) := ext_def S.hX S.hA
def hFW : Fun (extF X A) FW :=
  Fun.congr (FEq.symm S.eFW) (pi_fun S.hX1 S.hB (comp_fun (p_fun S.hX1 S.hB) (p_into S.hX1 S.hB)
    (comp_fun (p_fun S.hX S.hA) (p_into S.hX S.hA) (W_fun S.hX S.hA S.hB))))
def hX2 : Def (extF (extF X A) FW) := ext_def S.hX1 S.hFW

/-- `f ∈ FW(⟨x, a⟩)` iff `f : B(⟨x, a⟩) → W(x)`. -/
def fw_mem : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X}⟨x, u⟩ → ∀ a0, {InT A}⟨x, a0, u⟩ → ∀ c1,
    Pair⟨c1, x, a0⟩ → ∀ K, {lamF A B}⟨x, K, u⟩ → ∀ y, Wt⟨y, K⟩ → ∀ dd, {B}⟨c1, dd, u⟩ → ∀ g,
    {InT FW}⟨c1, g, u⟩ ↔ FnTo⟨g, dd, y⟩) := .lem "fw.mem" (by
  zintro u hu x hx a0 ha0 c1 hc1 K hK y hy dd hdd g
  zhave hc1X := ext_pair S.hX S.hA u hu x hx a0 ha0 c1 hc1
  zhave hddu := Fun.uniq S.hB u hu c1 hc1X dd hdd
  zhave heq := S.eFW
  zobtain ⟨T, hT, _⟩ := S.hFW u hu c1 hc1X
  zhave hT' := heq u hu c1 hc1X T hT
  zunfold piF at hT'
  zobtain ⟨dd', hdd', hmem⟩ := hT'
  zhave edd := hddu dd' hdd'
  zhave hmem' : fml% ∀ g', g' ∈ T ↔ Fn⟨g', dd⟩ ∧ ∀ z ∈ dd, ∀ b, Ap⟨g', z, b⟩ →
      ∃ c, Pair⟨c, c1, z⟩ ∧ {InT (compF (compF (wF A B) pF) pF)}⟨c, b, u⟩
  · zrw edd using fml%[v] ∀ g', g' ∈ T ↔ Fn⟨g', v⟩ ∧ ∀ z ∈ v, ∀ b, Ap⟨g', z, b⟩ →
      ∃ c, Pair⟨c, c1, z⟩ ∧ {InT (compF (compF (wF A B) pF) pF)}⟨c, b, u⟩
    zexact hmem
  zsplit
  · zintro k
    zunfold InT at k
    zobtain ⟨T', hT'', hgT'⟩ := k
    zhave eT := Fun.uniq S.hFW u hu c1 hc1X T hT T' hT''
    zhave hgT : fml% g ∈ T
    · zrw eT using fml%[v] g ∈ v
      zexact hgT'
    zobtain ⟨hfn, hval⟩ := hmem' g hgT
    zunfold FnTo_def; zsplit
    · zexact hfn
    · zintro b t hbt
      zhave hb := apDom g dd b t hfn hbt
      zobtain ⟨c, hc, ht⟩ := hval b hb t hbt
      zapply wpp_at S.hX S.hA S.hB u hu x hx K hK y hy a0 c1 b c hc1 hc t; zexact ht
  · zintro k
    zunfold FnTo_def at k
    zobtain ⟨hfn, hval⟩ := k
    zunfold InT
    zexists T; zsplit
    · zexact hT
    · zapply hmem' g; zsplit
      · zexact hfn
      · zintro z _ b hb
        zobtain ⟨c, hc⟩ := pairEx c1 z
        zexists c; zsplit
        · zexact hc
        · zapply wpp_at S.hX S.hA S.hB u hu x hx K hK y hy a0 c1 z c hc1 hc b
          zexact hval z b hb)

/-- The points `⟨⟨⟨x, a⟩, g⟩, b⟩` of `Γ.A.FW.Bw`, for `Bw = B[p]`. -/
def pt2 (hBw : Fun (extF (extF X A) FW) Bw) (eBw : FEq (extF (extF X A) FW) Bw (compF B pF)) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c, {In (extF (extF (extF X A) FW) Bw)}⟨c, u⟩ →
      ∃ x, {In X}⟨x, u⟩ ∧ ∃ a0, {InT A}⟨x, a0, u⟩ ∧ ∃ c1, Pair⟨c1, x, a0⟩ ∧ ∃ g, ∃ c2,
      Pair⟨c2, c1, g⟩ ∧ ∃ b, Pair⟨c, c2, b⟩ ∧ ∃ K, {lamF A B}⟨x, K, u⟩ ∧ ∃ y, Wt⟨y, K⟩ ∧
      ∃ dd, {B}⟨c1, dd, u⟩ ∧ b ∈ dd ∧ FnTo⟨g, dd, y⟩) := .lem "pt2" (by
  zintro u hu c hc
  zobtain ⟨c2, hc2X, b, hb, hcb⟩ := ext_mem S.hX2 hBw u hu c hc
  zobtain ⟨c1, hc1X, g, hg, hc2⟩ := ext_mem S.hX1 S.hFW u hu c2 hc2X
  zobtain ⟨x, hx, a0, ha0, hc1⟩ := ext_mem S.hX S.hA u hu c1 hc1X
  zobtain ⟨K, hK, _⟩ := lam_fun S.hX S.hA S.hB u hu x hx
  zobtain ⟨y, hy⟩ := wEx K
  zobtain ⟨dd, hdd, _⟩ := S.hB u hu c1 hc1X
  zhave hbd : fml% b ∈ dd
  · zunfold InT at hb
    zobtain ⟨s, hs, hbs⟩ := hb
    zhave hs' := eBw u hu c2 hc2X s hs
    zhave hs'' : fml% {B}⟨c1, s, u⟩
    · zapply compP_at B u c2 c1 g hc2 s; zexact hs'
    zhave e := Fun.uniq S.hB u hu c1 hc1X dd hdd s hs''
    zrw e using fml%[v] b ∈ v
    zexact hbs
  zhave hgf : fml% FnTo⟨g, dd, y⟩
  · zapply S.fw_mem u hu x hx a0 ha0 c1 hc1 K hK y hy dd hdd g; zexact hg
  zexists x; zsplit
  · zexact hx
  zexists a0; zsplit
  · zexact ha0
  zexists c1; zsplit
  · zexact hc1
  zexists g; zexists c2; zsplit
  · zexact hc2
  zexists b; zsplit
  · zexact hcb
  zexists K; zsplit
  · zexact hK
  zexists y; zsplit
  · zexact hy
  zexists dd; zsplit
  · zexact hdd
  zsplit
  · zexact hbd
  · zexact hgf)

/-- `p³` is a function on `Γ.A.FW.Bw`. -/
def rho3_fun2 (hBw : Fun (extF (extF X A) FW) Bw)
    (eBw : FEq (extF (extF X A) FW) Bw (compF B pF)) :
    Fun (extF (extF (extF X A) FW) Bw) rho3 := .lem "rho3.fun2" (by
  zintro u hu c hc
  zobtain ⟨x, _, a0, _, c1, hc1, g, c2, hc2, b, hcb, _⟩ := S.pt2 hBw eBw u hu c hc
  zexists x; zsplit
  · zapply rho3_at u c1 x a0 c2 g c b hc1 hc2 hcb x; zrfl
  · zintro x' k; zexact rho3_at u c1 x a0 c2 g c b hc1 hc2 hcb x' k)

/-- `app(var 1, var 0)` has exactly one value on `Γ.A.FW.Bw`: `g(b)`. -/
def app_fun2 (hBw : Fun (extF (extF X A) FW) Bw)
    (eBw : FEq (extF (extF X A) FW) Bw (compF B pF)) :
    Fun (extF (extF (extF X A) FW) Bw) (appF (compF qF pF) qF) := .lem "app.fun2" (by
  zintro u hu c hc
  zobtain ⟨x, _, a0, _, c1, hc1, g, c2, hc2, b, hcb, K, _, y, _, dd, _, hbd, hgf⟩ :=
    S.pt2 hBw eBw u hu c hc
  zunfold FnTo_def at hgf
  zobtain ⟨hfn, _⟩ := hgf
  zhave hfn2 := hfn
  zunfold Fn_def at hfn2
  zobtain ⟨_, hfv⟩ := hfn2
  zobtain ⟨t, ht, _⟩ := hfv b hbd
  zhave hval : fml% ∀ t', {appF (compF qF pF) qF}⟨c, t', u⟩ ↔ Ap⟨g, b, t'⟩
  · zintro t'
    zunfold appF
    zsplit
    · zintro k
      zobtain ⟨g', ⟨y1, hy1, hg'⟩, z', hz', ht'⟩ := k
      zhave ey := fstPair c c2 b hcb y1 hy1
      zhave hg2 : fml% Snd⟨c2, g'⟩
      · zrw ey using fml%[v] Snd⟨v, g'⟩
        zexact hg'
      zhave eg := sndPair c2 c1 g hc2 g' hg2
      zhave ez := sndPair c c2 b hcb z' hz'
      zrw eg using fml%[v] Ap⟨v, b, t'⟩
      zrw ez using fml%[v] Ap⟨g', v, t'⟩
      zexact ht'
    · zintro k
      zexists g; zsplit
      · zexists c2; zsplit
        · zapply fstPair c c2 b hcb c2; zrfl
        · zapply sndPair c2 c1 g hc2 g; zrfl
      · zexists b; zsplit
        · zapply sndPair c c2 b hcb b; zrfl
        · zexact k
  zexists t; zsplit
  · zapply hval t; zexact ht
  · zintro t' k
    zhave ht' := hval t' k
    zexact apUniq g dd b t t' hfn ht ht')

/-- `subF` is a function from `Γ.A.FW.Bw` to `Γ.W`. -/
def subF_fun (hBw : Fun (extF (extF X A) FW) Bw)
    (eBw : FEq (extF (extF X A) FW) Bw (compF B pF)) :
    Fun (extF (extF (extF X A) FW) Bw) subF := .lem "subF.fun" (by
  zintro u hu c hc
  zobtain ⟨x, _, a0, _, c1, hc1, g, c2, hc2, b, hcb, K, _, y, _, dd, _, hbd, hgf⟩ :=
    S.pt2 hBw eBw u hu c hc
  zunfold FnTo_def at hgf
  zobtain ⟨hfn, _⟩ := hgf
  zhave hfn2 := hfn
  zunfold Fn_def at hfn2
  zobtain ⟨_, hfv⟩ := hfn2
  zobtain ⟨t, ht, _⟩ := hfv b hbd
  zobtain ⟨c', hc'⟩ := pairEx x t
  zexists c'; zsplit
  · zapply subF_at u c1 x a0 c2 g c b hc1 hc2 hcb c'
    zexists t; zsplit
    · zexact ht
    · zexact hc'
  · zintro c'' k
    zobtain ⟨t', ht', hc''⟩ := subF_at u c1 x a0 c2 g c b hc1 hc2 hcb c'' k
    zhave e := apUniq g dd b t t' hfn ht ht'
    zapply pairUniq x t c'' c'
    · zrw e using fml%[v] Pair⟨c'', x, v⟩
      zexact hc''
    · zexact hc')

def subF_into (hBw : Fun (extF (extF X A) FW) Bw)
    (eBw : FEq (extF (extF X A) FW) Bw (compF B pF)) :
    Into (extF (extF (extF X A) FW) Bw) subF (extF X (wF A B)) := .lem "subF.into" (by
  zintro u hu c hc c' k
  zobtain ⟨x, hx, a0, _, c1, hc1, g, c2, hc2, b, hcb, K, hK, y, hy, dd, _, _, hgf⟩ :=
    S.pt2 hBw eBw u hu c hc
  zobtain ⟨t, ht, hc'⟩ := subF_at u c1 x a0 c2 g c b hc1 hc2 hcb c' k
  zunfold FnTo_def at hgf
  zobtain ⟨_, hgy⟩ := hgf
  zhave hty := hgy b t ht
  zapply ext_mem S.hX (W_fun S.hX S.hA S.hB) u hu c'
  zexists x; zsplit
  · zexact hx
  · zexists t; zsplit
    · zunfold InT
      zexists y; zsplit
      · zunfold wF WOp
        zexists K; zsplit
        · zexact hK
        · zexact hy
      · zexact hty
    · zexact hc')

end WF

/-- `sup(var 2, var 1)(⟨⟨⟨x, a⟩, g⟩, h⟩) = sup a g`. -/
def supc_at : Thm [] (fml% ∀ u, ∀ c1, ∀ x, ∀ a, ∀ c2, ∀ g, ∀ c3, ∀ h, Pair⟨c1, x, a⟩ →
    Pair⟨c2, c1, g⟩ → Pair⟨c3, c2, h⟩ → ∀ s,
    {supF (compF (compF qF pF) pF) (compF qF pF)}⟨c3, s, u⟩ ↔ Sup⟨s, a, g⟩) :=
  .lem "supc.at" (by
  zintro u c1 x a c2 g c3 h h1 h2 h3 s
  zunfold supF pairF SupOp
  zsplit
  · zintro k
    zobtain ⟨cc, ⟨a', ⟨y1, hy1, y2, hy2, ha'⟩, g', ⟨y3, hy3, hg'⟩, hcc⟩, a2, g2, hcc2, hz⟩ := k
    zhave e1 := fstPair c3 c2 h h3 y1 hy1
    zhave hy2' : fml% Fst⟨c2, y2⟩
    · zrw e1 using fml%[v] Fst⟨v, y2⟩
      zexact hy2
    zhave e2 := fstPair c2 c1 g h2 y2 hy2'
    zhave ha'' : fml% Snd⟨c1, a'⟩
    · zrw e2 using fml%[v] Snd⟨v, a'⟩
      zexact ha'
    zhave ea := sndPair c1 x a h1 a' ha''
    zhave e3 := fstPair c3 c2 h h3 y3 hy3
    zhave hg'' : fml% Snd⟨c2, g'⟩
    · zrw e3 using fml%[v] Snd⟨v, g'⟩
      zexact hg'
    zhave eg := sndPair c2 c1 g h2 g' hg''
    zobtain ⟨ea2, eg2⟩ := pairInj a' g' a2 g2 cc hcc hcc2
    zrw ea using fml%[v] Sup⟨s, v, g⟩
    zrw eg using fml%[v] Sup⟨s, a', v⟩
    zrw ← ea2 using fml%[v] Sup⟨s, v, g'⟩
    zrw ← eg2 using fml%[v] Sup⟨s, a2, v⟩
    zexact hz
  · zintro k
    zobtain ⟨cc, hcc⟩ := pairEx a g
    zexists cc; zsplit
    · zexists a; zsplit
      · zexists c2; zsplit
        · zapply fstPair c3 c2 h h3 c2; zrfl
        · zexists c1; zsplit
          · zapply fstPair c2 c1 g h2 c1; zrfl
          · zapply sndPair c1 x a h1 a; zrfl
      · zexists g; zsplit
        · zexists c2; zsplit
          · zapply fstPair c3 c2 h h3 c2; zrfl
          · zapply sndPair c2 c1 g h2 g; zrfl
        · zexact hcc
    · zexists a; zexists g; zsplit
      · zexact hcc
      · zexact k)

/-- The recursion has at most one value at a tree. -/
def recAt_uniq (hX : Def X) (hA : Fun X A) (hB : Fun (extF X A) B) (d : Fml) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X}⟨x, u⟩ → ∀ w, ∀ v, ∀ v',
      {RecAt A B d}⟨x, w, v, u⟩ → {RecAt A B d}⟨x, w, v', u⟩ → v' = v) :=
  .lem "recAt.uniq" (by
  zintro u hu x hx w0 v v' h1 h2
  zunfold RecAt at h1
  zobtain ⟨K, hK, y, hy, hv⟩ := h1
  zunfold RecAt at h2
  zobtain ⟨K', hK', y', hy', hv'⟩ := h2
  zhave eK := Fun.uniq (lam_fun hX hA hB) u hu x hx K hK K' hK'
  zhave hy2 : fml% Wt⟨y', K⟩
  · zrw eK using fml%[z] Wt⟨y', z⟩
    zexact hy'
  zhave ey := wUniq K y y' hy hy2
  zhave hv2 : fml% {ValT (StepD d)}⟨w0, v', K, y, x, u⟩
  · zrw eK using fml%[z] {ValT (StepD d)}⟨w0, v', z, y, x, u⟩
    zrw ey using fml%[z] {ValT (StepD d)}⟨w0, v', K', z, x, u⟩
    zexact hv'
  zhave hw := valIn (StepD d) K y x u hy w0 v hv
  zexact recUniq (StepD d) K y x u hy (lam_funK hX hA hB u hu x hx K hK) w0 hw v v' hv hv2)

namespace WH
variable {FW FH : Fml} (S : WH X A B C FW FH)

def hBp : Fun (extF (extF X A) FW) (compF B pF) :=
  comp_fun (p_fun S.hX1 S.hFW) (p_into S.hX1 S.hFW) S.hB
def hFH : Fun (extF (extF X A) FW) FH :=
  Fun.congr (FEq.symm S.eFH) (pi_fun S.hX2 S.hBp
    (comp_fun (S.subF_fun S.hBp (FEq.refl _ _)) (S.subF_into S.hBp (FEq.refl _ _)) S.hC))
def hX3 : Def (extF (extF (extF X A) FW) FH) := ext_def S.hX2 S.hFH

/-- `h ∈ FH(⟨⟨x, a⟩, g⟩)` iff `h` is a function on `B(⟨x, a⟩)` with `h(b) ∈ C(⟨x, g(b)⟩)`. -/
def fh_mem : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X}⟨x, u⟩ → ∀ a0, {InT A}⟨x, a0, u⟩ → ∀ c1,
    Pair⟨c1, x, a0⟩ → ∀ K, {lamF A B}⟨x, K, u⟩ → ∀ y, Wt⟨y, K⟩ → ∀ dd, {B}⟨c1, dd, u⟩ → ∀ g,
    FnTo⟨g, dd, y⟩ → ∀ c2, Pair⟨c2, c1, g⟩ → ∀ h, {InT FH}⟨c2, h, u⟩ ↔ Fn⟨h, dd⟩ ∧
      ∀ b, ∀ t, ∀ v, Ap⟨g, b, t⟩ → Ap⟨h, b, v⟩ → ∃ c', Pair⟨c', x, t⟩ ∧ {InT C}⟨c', v, u⟩) :=
  .lem "fh.mem" (by
  zintro u hu x hx a0 ha0 c1 hc1 K hK y hy dd hdd g hgf c2 hc2 h
  zhave hc1X := ext_pair S.hX S.hA u hu x hx a0 ha0 c1 hc1
  zhave hgF : fml% {InT FW}⟨c1, g, u⟩
  · zapply S.fw_mem u hu x hx a0 ha0 c1 hc1 K hK y hy dd hdd g; zexact hgf
  zhave hc2X := ext_pair S.hX1 S.hFW u hu c1 hc1X g hgF c2 hc2
  zhave heq := S.eFH
  zobtain ⟨T, hT, _⟩ := S.hFH u hu c2 hc2X
  zhave hT' := heq u hu c2 hc2X T hT
  zunfold piF at hT'
  zobtain ⟨dd', hdd', hmem⟩ := hT'
  zhave hdd'' : fml% {B}⟨c1, dd', u⟩
  · zapply compP_at B u c2 c1 g hc2 dd'; zexact hdd'
  zhave edd := Fun.uniq S.hB u hu c1 hc1X dd hdd dd' hdd''
  zhave hmem' : fml% ∀ h', h' ∈ T ↔ Fn⟨h', dd⟩ ∧ ∀ z ∈ dd, ∀ v, Ap⟨h', z, v⟩ →
      ∃ c, Pair⟨c, c2, z⟩ ∧ {InT (compF C subF)}⟨c, v, u⟩
  · zrw edd using fml%[w] ∀ h', h' ∈ T ↔ Fn⟨h', w⟩ ∧ ∀ z ∈ w, ∀ v, Ap⟨h', z, v⟩ →
      ∃ c, Pair⟨c, c2, z⟩ ∧ {InT (compF C subF)}⟨c, v, u⟩
    zexact hmem
  zunfold FnTo_def at hgf
  zobtain ⟨hfn, _⟩ := hgf
  zsplit
  · zintro k
    zunfold InT at k
    zobtain ⟨T', hT'', hhT'⟩ := k
    zhave eT := Fun.uniq S.hFH u hu c2 hc2X T hT T' hT''
    zhave hhT : fml% h ∈ T
    · zrw eT using fml%[w] h ∈ w
      zexact hhT'
    zobtain ⟨hhfn, hval⟩ := hmem' h hhT
    zsplit
    · zexact hhfn
    · zintro b t v hbt hbv
      zhave hb := apDom h dd b v hhfn hbv
      zobtain ⟨c, hc, hv⟩ := hval b hb v hbv
      zunfold InT at hv
      zobtain ⟨s, ⟨c', hc', hCs⟩, hvs⟩ := hv
      zobtain ⟨t', ht', hc''⟩ := subF_at u c1 x a0 c2 g c b hc1 hc2 hc c' hc'
      zhave et := apUniq g dd b t t' hfn hbt ht'
      zexists c'; zsplit
      · zrw et using fml%[w] Pair⟨c', x, w⟩
        zexact hc''
      · zunfold InT
        zexists s; zsplit
        · zexact hCs
        · zexact hvs
  · zintro k
    zobtain ⟨hhfn, hval⟩ := k
    zunfold InT
    zexists T; zsplit
    · zexact hT
    · zapply hmem' h; zsplit
      · zexact hhfn
      · zintro z hz v hzv
        zhave hfn2 := hfn
        zunfold Fn_def at hfn2
        zobtain ⟨_, hfv⟩ := hfn2
        zobtain ⟨t, ht, _⟩ := hfv z hz
        zobtain ⟨c', hc', hv⟩ := hval z t v ht hzv
        zobtain ⟨c, hc⟩ := pairEx c2 z
        zexists c; zsplit
        · zexact hc
        · zunfold InT at hv
          zobtain ⟨s, hCs, hvs⟩ := hv
          zunfold InT
          zexists s; zsplit
          · zexists c'; zsplit
            · zapply subF_at u c1 x a0 c2 g c z hc1 hc2 hc c'
              zexists t; zsplit
              · zexact ht
              · zexact hc'
            · zexact hCs
          · zexact hvs)

/-- The points `⟨⟨⟨x, a⟩, g⟩, h⟩` of the context of the step. -/
def pt3 : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c3, {In (extF (extF (extF X A) FW) FH)}⟨c3, u⟩ →
    ∃ x, {In X}⟨x, u⟩ ∧ ∃ a0, ∃ c1, Pair⟨c1, x, a0⟩ ∧ ∃ g, ∃ c2, Pair⟨c2, c1, g⟩ ∧ ∃ h,
    Pair⟨c3, c2, h⟩ ∧ ∃ K, {lamF A B}⟨x, K, u⟩ ∧ ∃ y, Wt⟨y, K⟩ ∧ ∃ dd, Ap⟨K, a0, dd⟩ ∧
    FnTo⟨g, dd, y⟩) := .lem "pt3" (by
  zintro u hu c3 hc3
  zobtain ⟨c2, hc2X, h, _, hc3'⟩ := ext_mem S.hX2 S.hFH u hu c3 hc3
  zobtain ⟨c1, hc1X, g, hg, hc2⟩ := ext_mem S.hX1 S.hFW u hu c2 hc2X
  zobtain ⟨x, hx, a0, ha0, hc1⟩ := ext_mem S.hX S.hA u hu c1 hc1X
  zobtain ⟨K, hK, _⟩ := lam_fun S.hX S.hA S.hB u hu x hx
  zobtain ⟨y, hy⟩ := wEx K
  zobtain ⟨dd, hdd, _⟩ := S.hB u hu c1 hc1X
  zexists x; zsplit
  · zexact hx
  zexists a0; zexists c1; zsplit
  · zexact hc1
  zexists g; zexists c2; zsplit
  · zexact hc2
  zexists h; zsplit
  · zexact hc3'
  zexists K; zsplit
  · zexact hK
  zexists y; zsplit
  · zexact hy
  zexists dd; zsplit
  · zapply lam_ap A B u x K hK a0 dd; zsplit
    · zexact ha0
    · zexists c1; zsplit
      · zexact hc1
      · zexact hdd
  · zapply S.fw_mem u hu x hx a0 ha0 c1 hc1 K hK y hy dd hdd g; zexact hg)

/-- `p³` is a function on the context of the step. -/
def rho3_fun3 : Fun (extF (extF (extF X A) FW) FH) rho3 := .lem "rho3.fun3" (by
  zintro u hu c hc
  zobtain ⟨x, _, a0, c1, hc1, g, c2, hc2, h, hc3, _⟩ := S.pt3 u hu c hc
  zexists x; zsplit
  · zapply rho3_at u c1 x a0 c2 g c h hc1 hc2 hc3 x; zrfl
  · zintro x' k; zexact rho3_at u c1 x a0 c2 g c h hc1 hc2 hc3 x' k)

/-- `sup(var 2, var 1)` has exactly one value on the context of the step. -/
def supc_fun3 :
    Fun (extF (extF (extF X A) FW) FH) (supF (compF (compF qF pF) pF) (compF qF pF)) :=
  .lem "supc.fun3" (by
  zintro u hu c hc
  zobtain ⟨x, _, a0, c1, hc1, g, c2, hc2, h, hc3, K, _, y, hy, dd, had, hgf⟩ := S.pt3 u hu c hc
  zobtain ⟨s, hs⟩ := supEx K y hy a0 dd had g hgf
  zexists s; zsplit
  · zapply supc_at u c1 x a0 c2 g c h hc1 hc2 hc3 s; zexact hs
  · zintro s' k
    zhave hs' := supc_at u c1 x a0 c2 g c h hc1 hc2 hc3 s' k
    zexact supUniq s s' a0 g hs hs')

section core
variable {d d' : Fml} (hd : Fun (extF (extF (extF X A) FW) FH) d)
  (hdm : IntoT (extF (extF (extF X A) FW) FH) d (compF C supH))

/-- **The recursion in the CwF**: for `x ∈ Γ`, the recursions of `d` and of an equal `d'` have
the same value at each tree, in `C`. The step has exactly one value, as `d` has at the point
`⟨⟨⟨x, a⟩, f⟩, h⟩` of the context of the step (`fw_mem`, `fh_mem`), and it is in
`C(⟨x, sup a f⟩)` (`supH_at`). -/
def rec_core (ed : FEq (extF (extF (extF X A) FW) FH) d d') : Thm [] (fml% ∀ u, GUf⟨u⟩ →
    ∀ x, {In X}⟨x, u⟩ → ∀ K, {lamF A B}⟨x, K, u⟩ → ∀ y, Wt⟨y, K⟩ → ∀ w ∈ y, ∃ v,
    {ValT (StepD d)}⟨w, v, K, y, x, u⟩ ∧ {ValT (StepD d')}⟨w, v, K, y, x, u⟩ ∧
      ∃ c, Pair⟨c, x, w⟩ ∧ {InT C}⟨c, v, u⟩) := .lem "rec.core" (by
  zintro u hu x hx K hK y hy
  zapply recEx (StepD d) (StepD d') (fml%[t, v] ∃ c, Pair⟨c, x, t⟩ ∧ {InT C}⟨c, v, u⟩)
    K y x u hy (lam_funK S.hX S.hA S.hB u hu x hx K hK)
  zintro a0 dd had g hg s hs h hh hhT
  zobtain ⟨ha0, c1, hc1, hBc⟩ := lam_ap A B u x K hK a0 dd had
  zobtain ⟨c2, hc2⟩ := pairEx c1 g
  zobtain ⟨c3, hc3⟩ := pairEx c2 h
  zhave hc1X := ext_pair S.hX S.hA u hu x hx a0 ha0 c1 hc1
  zhave hgF : fml% {InT FW}⟨c1, g, u⟩
  · zapply S.fw_mem u hu x hx a0 ha0 c1 hc1 K hK y hy dd hBc g; zexact hg
  zhave hc2X := ext_pair S.hX1 S.hFW u hu c1 hc1X g hgF c2 hc2
  zhave hhF : fml% {InT FH}⟨c2, h, u⟩
  · zapply S.fh_mem u hu x hx a0 ha0 c1 hc1 K hK y hy dd hBc g hg c2 hc2 h
    zsplit
    · zexact hh
    · zexact hhT
  zhave hc3X := ext_pair S.hX2 S.hFH u hu c2 hc2X h hhF c3 hc3
  zobtain ⟨v, hv, hvu⟩ := hd u hu c3 hc3X
  zhave hvC := hdm u hu c3 hc3X v hv
  zunfold InT at hvC
  zobtain ⟨S0, ⟨c', hc', hS0⟩, hvS0⟩ := hvC
  zobtain ⟨s', hs', hc''⟩ := supH_at u c1 x a0 c2 g c3 h hc1 hc2 hc3 c' hc'
  zhave es := supUniq s s' a0 g hs hs'
  zexists v; zsplit
  · zsplit
    · zapply stepD_pt d u x a0 g h c1 c2 c3 hc1 hc2 hc3 v; zexact hv
    · zintro v' k
      zapply hvu v'
      zapply stepD_pt d u x a0 g h c1 c2 c3 hc1 hc2 hc3 v'; zexact k
  zsplit
  · zsplit
    · zapply stepD_pt d' u x a0 g h c1 c2 c3 hc1 hc2 hc3 v
      zapply ed u hu c3 hc3X v; zexact hv
    · zintro v' k
      zapply hvu v'
      zapply ed u hu c3 hc3X v'
      zapply stepD_pt d' u x a0 g h c1 c2 c3 hc1 hc2 hc3 v'; zexact k
  · zexists c'; zsplit
    · zrw es using fml%[w] Pair⟨c', x, w⟩
      zexact hc''
    · zunfold InT
      zexists S0; zsplit
      · zexact hS0
      · zexact hvS0)

/-- The value of the recursion at a tree `w ∈ W(x)`: exactly one, the same for `d'`, in `C`. -/
def rec_val (ed : FEq (extF (extF (extF X A) FW) FH) d d') : Thm [] (fml% ∀ u, GUf⟨u⟩ →
    ∀ x, {In X}⟨x, u⟩ → ∀ w, {InT (wF A B)}⟨x, w, u⟩ → ∃ v,
    ({RecAt A B d}⟨x, w, v, u⟩ ∧ ∀ v', {RecAt A B d}⟨x, w, v', u⟩ → v' = v) ∧
    {RecAt A B d'}⟨x, w, v, u⟩ ∧ ∃ c, Pair⟨c, x, w⟩ ∧ {InT C}⟨c, v, u⟩) := .lem "rec.val" (by
  zintro u hu x hx w0 hw0
  zunfold InT at hw0
  zobtain ⟨y, hy, hw0y⟩ := hw0
  zunfold wF at hy
  zobtain ⟨K, hK, hyK⟩ := hy
  zunfold WOp at hyK
  zobtain ⟨v, hv, hv', hT⟩ := S.rec_core hd hdm ed u hu x hx K hK y hyK w0 hw0y
  zexists v; zsplit
  · zsplit
    · zunfold RecAt
      zexists K; zsplit
      · zexact hK
      zexists y; zsplit
      · zexact hyK
      · zexact hv
    · zintro v' k
      zhave k' : fml% {RecAt A B d}⟨x, w0, v, u⟩
      · zunfold RecAt
        zexists K; zsplit
        · zexact hK
        zexists y; zsplit
        · zexact hyK
        · zexact hv
      zexact recAt_uniq S.hX S.hA S.hB d u hu x hx w0 v v' k' k
  zsplit
  · zunfold RecAt
    zexists K; zsplit
    · zexact hK
    zexists y; zsplit
    · zexact hyK
    · zexact hv'
  · zexact hT)

/-- `wrec A B d w` has exactly one value. -/
def rec_fun (hw : Fun X w) (hwm : IntoT X w (wF A B)) : Fun X (recF A B d w) :=
  .lem "rec.fun" (by
  zintro u hu x hx
  zobtain ⟨w0, hw0, hw0u⟩ := hw u hu x hx
  zobtain ⟨v, ⟨hv, hvu⟩, _⟩ :=
    S.rec_val hd hdm (FEq.refl _ _) u hu x hx w0 (hwm u hu x hx w0 hw0)
  zexists v; zsplit
  · zunfold recF
    zexists w0; zsplit
    · zexact hw0
    · zexact hv
  · zintro v' k
    zunfold recF at k
    zobtain ⟨w1, hw1, hv'⟩ := k
    zhave e := hw0u w1 hw1
    zapply hvu v'
    zrw e using fml%[z] {RecAt A B d}⟨x, z, v', u⟩
    zexact hv')

/-- **`wrec A B d w : C[⟨id, w⟩]`**. -/
def rec_into (hwm : IntoT X w (wF A B)) : IntoT X (recF A B d w) (compF C (pairF idF w)) :=
  .lem "rec.into" (by
  zintro u hu x hx v k
  zunfold recF at k
  zobtain ⟨w0, hw0, hv⟩ := k
  zobtain ⟨v0, ⟨_, hv0u⟩, _, c, hc, hC⟩ :=
    S.rec_val hd hdm (FEq.refl _ _) u hu x hx w0 (hwm u hu x hx w0 hw0)
  zhave e := hv0u v hv
  zunfold InT at hC
  zobtain ⟨T, hT, hv0T⟩ := hC
  zunfold InT
  zexists T; zsplit
  · zexists c; zsplit
    · zunfold pairF
      zexists x; zsplit
      · zrfl
      · zexists w0; zsplit
        · zexact hw0
        · zexact hc
    · zexact hT
  · zrw ← e using fml%[z] z ∈ T
    zexact hv0T)

/-- **Congruence**: `wrec A B d w = wrec A' B' d' w`, for `d = d'` on the context of the step. -/
def rec_eq (ed : FEq (extF (extF (extF X A) FW) FH) d d') (eA : FEq X A A')
    (eB : FEq (extF X A) B B') (hwm : IntoT X w (wF A B)) :
    FEq X (recF A B d w) (recF A' B' d' w) := .lem "rec.eq" (by
  zhave hL := lam_congr S.hX S.hA eA eB
  zintro u hu x hx v
  zhave hL1 := hL u hu x hx
  zhave hL2 : fml% ∀ K, {lamF A' B'}⟨x, K, u⟩ ↔ {lamF A B}⟨x, K, u⟩
  · zintro K; zsplit
    · zintro m; zapply hL1 K; zexact m
    · zintro m; zapply hL1 K; zexact m
  zhave hDD : fml% ∀ a, ∀ f, ∀ h, ∀ v,
      {StepD d'}⟨a, f, h, v, x, u⟩ ↔ {StepD d'}⟨a, f, h, v, x, u⟩
  · zintro a f h v'; zsplit
    · zintro m; zexact m
    · zintro m; zexact m
  zunfold recF
  zsplit
  · zintro k
    zobtain ⟨w0, hw0, hr⟩ := k
    zobtain ⟨v0, ⟨_, hv0u⟩, hv0', _⟩ :=
      S.rec_val hd hdm ed u hu x hx w0 (hwm u hu x hx w0 hw0)
    zhave e := hv0u v hr
    zexists w0; zsplit
    · zexact hw0
    · zapply rec_pt0 A' B' d' A B d' u x x hL1 hDD w0 v
      zrw ← e using fml%[z] {RecAt A B d'}⟨x, w0, z, u⟩
      zexact hv0'
  · zintro k
    zobtain ⟨w0, hw0, hr⟩ := k
    zhave hr' := rec_pt0 A B d' A' B' d' u x x hL2 hDD w0 v hr
    zobtain ⟨v0, ⟨hv0, _⟩, hv0', _⟩ :=
      S.rec_val hd hdm ed u hu x hx w0 (hwm u hu x hx w0 hw0)
    zhave e := recAt_uniq S.hX S.hA S.hB d' u hu x hx w0 v0 v hv0' hr'
    zexists w0; zsplit
    · zexact hw0
    · zrw ← e using fml%[z] {RecAt A B d}⟨x, w0, z, u⟩
      zexact hv0)

/-- **The computation rule**: `wrec A B d (sup a f) = d[⟨⟨⟨id, a⟩, f⟩, R⟩]`, for a function `R`
whose value at `γ` is the function `b ↦ wrec(f(γ)(b))` on `B(⟨γ, a(γ)⟩)`. -/
def rec_beta (ha : Fun X a) (ham : IntoT X a A) (hf : Fun X f)
    (hfm : IntoT X f (piF (compF B (pairF idF a)) (compF (wF A B) pF))) (hR : Fun X R)
    (hRpt : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X}⟨x, u⟩ → ∀ R0, {R}⟨x, R0, u⟩ → ∀ a0,
      {a}⟨x, a0, u⟩ → ∀ g, {f}⟨x, g, u⟩ → ∀ c1, Pair⟨c1, x, a0⟩ → ∀ dd, {B}⟨c1, dd, u⟩ →
      Fn⟨R0, dd⟩ ∧ ∀ b, ∀ v, Ap⟨R0, b, v⟩ → ∃ t, Ap⟨g, b, t⟩ ∧ {RecAt A B d}⟨x, t, v, u⟩)) :
    FEq X (recF A B d (supF a f)) (compF d (pairF (pairF (pairF idF a) f) R)) :=
  .lem "rec.beta" (by
  zintro u hu x hx v
  zobtain ⟨a0, ha0, _⟩ := ha u hu x hx
  zobtain ⟨g, hg, _⟩ := hf u hu x hx
  zobtain ⟨R0, hR0, _⟩ := hR u hu x hx
  zobtain ⟨K, hK, _⟩ := lam_fun S.hX S.hA S.hB u hu x hx
  zobtain ⟨y, hy⟩ := wEx K
  zobtain ⟨dd, had, hfd⟩ := sup_pt S.hX S.hA S.hB ha ham hfm u hu x hx a0 ha0 g hg K hK y hy
  zobtain ⟨ha0A, c1, hc1, hBc⟩ := lam_ap A B u x K hK a0 dd had
  zobtain ⟨s, hs⟩ := supEx K y hy a0 dd had g hfd
  zobtain ⟨hRfn, hRv⟩ := hRpt u hu x hx R0 hR0 a0 ha0 g hg c1 hc1 dd hBc
  zhave hfd2 := hfd
  zunfold FnTo_def at hfd2
  zobtain ⟨hgfn, hgy⟩ := hfd2
  -- the values of `R0` are the values of the recursion at the subtrees
  zhave hRval : fml% ∀ b, ∀ t, ∀ v', Ap⟨g, b, t⟩ → Ap⟨R0, b, v'⟩ →
      {ValT (StepD d)}⟨t, v', K, y, x, u⟩ ∧ ∃ c, Pair⟨c, x, t⟩ ∧ {InT C}⟨c, v', u⟩
  · zintro b t v' hbt hbv
    zobtain ⟨t', hbt', hr⟩ := hRv b v' hbv
    zhave et := apUniq g dd b t t' hgfn hbt hbt'
    zhave hr' : fml% {RecAt A B d}⟨x, t, v', u⟩
    · zrw et using fml%[z] {RecAt A B d}⟨x, z, v', u⟩
      zexact hr
    zhave htW : fml% {InT (wF A B)}⟨x, t, u⟩
    · zunfold InT
      zexists y; zsplit
      · zunfold wF WOp
        zexists K; zsplit
        · zexact hK
        · zexact hy
      · zexact hgy b t hbt
    zobtain ⟨v0, ⟨_, hv0u⟩, _, hT0⟩ := S.rec_val hd hdm (FEq.refl _ _) u hu x hx t htW
    zhave e := hv0u v' hr'
    zsplit
    · zunfold RecAt at hr'
      zobtain ⟨K', hK', y', hy', hval⟩ := hr'
      zhave eK := Fun.uniq (lam_fun S.hX S.hA S.hB) u hu x hx K hK K' hK'
      zhave hy2 : fml% Wt⟨y', K⟩
      · zrw eK using fml%[z] Wt⟨y', z⟩
        zexact hy'
      zhave ey := wUniq K y y' hy hy2
      zrw eK using fml%[z] {ValT (StepD d)}⟨t, v', z, y, x, u⟩
      zrw ey using fml%[z] {ValT (StepD d)}⟨t, v', K', z, x, u⟩
      zexact hval
    · zrw ← e using fml%[z] ∃ c, Pair⟨c, x, t⟩ ∧ {InT C}⟨c, z, u⟩
      zexact hT0
  zhave hhT : fml% ∀ b, ∀ t, ∀ v', Ap⟨g, b, t⟩ → Ap⟨R0, b, v'⟩ →
      ∃ c, Pair⟨c, x, t⟩ ∧ {InT C}⟨c, v', u⟩
  · zintro b t v' hbt hbv
    zobtain ⟨_, k⟩ := hRval b t v' hbt hbv
    zexact k
  zhave hvals : fml% ∀ b, ∀ t, ∀ v', Ap⟨g, b, t⟩ → Ap⟨R0, b, v'⟩ →
      {ValT (StepD d)}⟨t, v', K, y, x, u⟩
  · zintro b t v' hbt hbv
    zobtain ⟨k, _⟩ := hRval b t v' hbt hbv
    zexact k
  -- the point `⟨⟨⟨x, a0⟩, g⟩, R0⟩` of the context of the step
  zobtain ⟨c2, hc2⟩ := pairEx c1 g
  zobtain ⟨c3, hc3⟩ := pairEx c2 R0
  zhave hc1X := ext_pair S.hX S.hA u hu x hx a0 ha0A c1 hc1
  zhave hgF : fml% {InT FW}⟨c1, g, u⟩
  · zapply S.fw_mem u hu x hx a0 ha0A c1 hc1 K hK y hy dd hBc g; zexact hfd
  zhave hc2X := ext_pair S.hX1 S.hFW u hu c1 hc1X g hgF c2 hc2
  zhave hhF : fml% {InT FH}⟨c2, R0, u⟩
  · zapply S.fh_mem u hu x hx a0 ha0A c1 hc1 K hK y hy dd hBc g hfd c2 hc2 R0
    zsplit
    · zexact hRfn
    · zexact hhT
  zhave hc3X := ext_pair S.hX2 S.hFH u hu c2 hc2X R0 hhF c3 hc3
  zobtain ⟨v1, hv1, hv1u⟩ := hd u hu c3 hc3X
  zhave hD1 : fml% {StepD d}⟨a0, g, R0, v1, x, u⟩
  · zapply stepD_pt d u x a0 g R0 c1 c2 c3 hc1 hc2 hc3 v1; zexact hv1
  zhave hDu : fml% ∀ v', {StepD d}⟨a0, g, R0, v', x, u⟩ → v' = v1
  · zintro v' k
    zapply hv1u v'
    zapply stepD_pt d u x a0 g R0 c1 c2 c3 hc1 hc2 hc3 v'; zexact k
  zhave hValS := recStep (StepD d) K y x u hy (lam_funK S.hX S.hA S.hB u hu x hx K hK) a0 dd had
    g hfd s hs R0 hRfn hvals v1 hD1 hDu
  zhave hRecS : fml% {RecAt A B d}⟨x, s, v1, u⟩
  · zunfold RecAt
    zexists K; zsplit
    · zexact hK
    zexists y; zsplit
    · zexact hy
    · zexact hValS
  zhave hsupx : fml% {supF a f}⟨x, s, u⟩
  · zobtain ⟨cc, hcc⟩ := pairEx a0 g
    zunfold supF pairF SupOp
    zexists cc; zsplit
    · zexists a0; zsplit
      · zexact ha0
      · zexists g; zsplit
        · zexact hg
        · zexact hcc
    · zexists a0; zexists g; zsplit
      · zexact hcc
      · zexact hs
  zhave hτ : fml% {pairF (pairF (pairF idF a) f) R}⟨x, c3, u⟩
  · zunfold pairF
    zexists c2; zsplit
    · zexists c1; zsplit
      · zexists x; zsplit
        · zrfl
        · zexists a0; zsplit
          · zexact ha0
          · zexact hc1
      · zexists g; zsplit
        · zexact hg
        · zexact hc2
    · zexists R0; zsplit
      · zexact hR0
      · zexact hc3
  zsplit
  · zintro k
    zunfold recF at k
    zobtain ⟨w0, hw0, hr⟩ := k
    zhave ew := Fun.uniq (sup_fun S.hX S.hA S.hB ha ham hf hfm) u hu x hx s hsupx w0 hw0
    zhave hr2 : fml% {RecAt A B d}⟨x, s, v, u⟩
    · zrw ew using fml%[z] {RecAt A B d}⟨x, z, v, u⟩
      zexact hr
    zhave ev := recAt_uniq S.hX S.hA S.hB d u hu x hx s v1 v hRecS hr2
    zexists c3; zsplit
    · zexact hτ
    · zrw ← ev using fml%[z] {d}⟨c3, z, u⟩
      zexact hv1
  · zintro k
    zobtain ⟨c', hc', hdc'⟩ := k
    zhave ec := Fun.uniq (pair_fun (pair_fun (pair_fun (id_fun _) ha) hf) hR) u hu x hx c3 hτ c' hc'
    zhave hd3 : fml% {d}⟨c3, v, u⟩
    · zrw ec using fml%[z] {d}⟨z, v, u⟩
      zexact hdc'
    zhave ev := hv1u v hd3
    zunfold recF
    zexists s; zsplit
    · zexact hsupx
    · zrw ← ev using fml%[z] {RecAt A B d}⟨x, s, z, u⟩
      zexact hRecS)

end core

section recs
variable {d Ba A' B' d' f' : Fml}

/-- `B[a](x) = B(⟨x, a(x)⟩)`, the branching of `a(x)` in `λ(x)`. -/
def ba_at (ha : Fun X a) (eBa : FEq X Ba (compF B (pairF idF a))) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X}⟨x, u⟩ → ∀ a0, {a}⟨x, a0, u⟩ → ∀ K,
    {lamF A B}⟨x, K, u⟩ → ∀ dd, Ap⟨K, a0, dd⟩ → ∀ s, {Ba}⟨x, s, u⟩ → s = dd) :=
  .lem "ba.at" (by
  zintro u hu x hx a0 ha0 K hK dd had s hs
  zhave hs' := eBa u hu x hx s hs
  zobtain ⟨c, hc, hBs⟩ := hs'
  zunfold pairF at hc
  zobtain ⟨x', ex', a', ha', hc'⟩ := hc
  zhave ea := Fun.uniq ha u hu x hx a0 ha0 a' ha'
  zobtain ⟨ha0A, c1, hc1, hBd⟩ := lam_ap A B u x K hK a0 dd had
  zhave hc'' : fml% Pair⟨c, x, a0⟩
  · zrw ea using fml%[v] Pair⟨c, x, v⟩
    zrw ex' using fml%[v] Pair⟨c, v, a'⟩
    zexact hc'
  zhave ec := pairUniq x a0 c c1 hc'' hc1
  zhave hBs' : fml% {B}⟨c1, s, u⟩
  · zrw ec using fml%[v] {B}⟨v, s, u⟩
    zexact hBs
  zhave hc1X := ext_pair S.hX S.hA u hu x hx a0 ha0A c1 hc1
  zexact Fun.uniq S.hB u hu c1 hc1X dd hBd s hBs')


/-- The body of `recs`, `wrec A[p] B[p↑] d[p↑↑↑] app(f[p], q)`, at `⟨x, b⟩`: the recursion at `f(x)(b)`. -/
def body_pt (hf : Fun X f) (hBa : Fun X Ba)
    (eA' : FEqC (In (extF X Ba)) A' (compF A pF))
    (eB' : FEqC (upC (In (extF X Ba))) B' (compF B (upS pF)))
    (ed' : FEqC (upC (upC (upC (In (extF X Ba))))) d' (compF d (upS (upS (upS pF)))))
    (ef' : FEqC (In (extF X Ba)) f' (compF f pF)) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c, {In (extF X Ba)}⟨c, u⟩ → ∀ x, {In X}⟨x, u⟩ → ∀ b,
    Pair⟨c, x, b⟩ →
    ∀ g, {f}⟨x, g, u⟩ → ∀ v, {recF A' B' d' (appF f' qF)}⟨c, v, u⟩ ↔
      ∃ t, Ap⟨g, b, t⟩ ∧ {RecAt A B d}⟨x, t, v, u⟩) := .lem "body.pt" (by
  zintro u hu c hc x hx b hcb g hg v
  zhave hpx : fml% {pF}⟨c, x, u⟩
  · zapply fstPair c x b hcb x; zrfl
  zhave hR := rec_ptC (p_fun S.hX hBa) eA' eB' ed' u hu c hc x hpx
  zhave hF := comp_pt (p_fun S.hX hBa) ef' u hu c hc x hpx
  zunfold recF appF
  zsplit
  · zintro k
    zobtain ⟨w0, ⟨g', hg', z, hz, hap⟩, hr⟩ := k
    zhave hg'' := hF g' hg'
    zhave eg := Fun.uniq hf u hu x hx g hg g' hg''
    zhave ez := sndPair c x b hcb z hz
    zexists w0; zsplit
    · zrw eg using fml%[y] Ap⟨y, b, w0⟩
      zrw ez using fml%[y] Ap⟨g', y, w0⟩
      zexact hap
    · zapply hR w0 v; zexact hr
  · zintro k
    zobtain ⟨t, ht, hr⟩ := k
    zexists t; zsplit
    · zexists g; zsplit
      · zapply hF g; zexact hg
      · zexists b; zsplit
        · zapply sndPair c x b hcb b; zrfl
        · zexact ht
    · zapply hR t v; zexact hr)

/-- The body of `recs` has exactly one value. -/
def body_fun (hd : Fun (extF (extF (extF X A) FW) FH) d)
    (hdm : IntoT (extF (extF (extF X A) FW) FH) d (compF C supH))
    (ha : Fun X a) (ham : IntoT X a A) (hf : Fun X f)
    (hfm : IntoT X f (piF (compF B (pairF idF a)) (compF (wF A B) pF)))
    (hBa : Fun X Ba) (eBa : FEq X Ba (compF B (pairF idF a)))
    (eA' : FEqC (In (extF X Ba)) A' (compF A pF))
    (eB' : FEqC (upC (In (extF X Ba))) B' (compF B (upS pF)))
    (ed' : FEqC (upC (upC (upC (In (extF X Ba))))) d' (compF d (upS (upS (upS pF)))))
    (ef' : FEqC (In (extF X Ba)) f' (compF f pF)) : Fun (extF X Ba) (recF A' B' d' (appF f' qF)) := .lem "body.fun" (by
  zintro u hu c hc
  zobtain ⟨x, hx, b, hb, hcb⟩ := ext_mem S.hX hBa u hu c hc
  zobtain ⟨g, hg, _⟩ := hf u hu x hx
  zobtain ⟨a0, ha0, _⟩ := ha u hu x hx
  zobtain ⟨K, hK, _⟩ := lam_fun S.hX S.hA S.hB u hu x hx
  zobtain ⟨y, hy⟩ := wEx K
  zobtain ⟨dd, had, hfd⟩ := sup_pt S.hX S.hA S.hB ha ham hfm u hu x hx a0 ha0 g hg K hK y hy
  zhave hbd : fml% b ∈ dd
  · zunfold InT at hb
    zobtain ⟨s, hs, hbs⟩ := hb
    zhave es := S.ba_at ha eBa u hu x hx a0 ha0 K hK dd had s hs
    zrw es using fml%[z] b ∈ z
    zexact hbs
  zunfold FnTo_def at hfd
  zobtain ⟨hgfn, hgy⟩ := hfd
  zhave hgfn2 := hgfn
  zunfold Fn_def at hgfn2
  zobtain ⟨_, hgv⟩ := hgfn2
  zobtain ⟨t, ht, _⟩ := hgv b hbd
  zhave htW : fml% {InT (wF A B)}⟨x, t, u⟩
  · zunfold InT
    zexists y; zsplit
    · zunfold wF WOp
      zexists K; zsplit
      · zexact hK
      · zexact hy
    · zexact hgy b t ht
  zobtain ⟨v, ⟨hv, hvu⟩, _⟩ := S.rec_val hd hdm (FEq.refl _ _) u hu x hx t htW
  zhave hbody := S.body_pt hf hBa eA' eB' ed' ef' u hu c hc x hx b hcb g hg
  zexists v; zsplit
  · zapply hbody v
    zexists t; zsplit
    · zexact ht
    · zexact hv
  · zintro v' k
    zobtain ⟨t', ht', hr⟩ := hbody v' k
    zhave et := apUniq g dd b t t' hgfn ht ht'
    zapply hvu v'
    zrw et using fml%[z] {RecAt A B d}⟨x, z, v', u⟩
    zexact hr)

/-- `recs = λ b : B[a]. wrec(app(f[p], q))`: its value at `x` is the function
`b ↦ wrec(f(x)(b))` on `B(⟨x, a(x)⟩)`. -/
def recs_pt (hd : Fun (extF (extF (extF X A) FW) FH) d)
    (hdm : IntoT (extF (extF (extF X A) FW) FH) d (compF C supH))
    (ha : Fun X a) (ham : IntoT X a A) (hf : Fun X f)
    (hfm : IntoT X f (piF (compF B (pairF idF a)) (compF (wF A B) pF)))
    (hBa : Fun X Ba) (eBa : FEq X Ba (compF B (pairF idF a)))
    (eA' : FEqC (In (extF X Ba)) A' (compF A pF))
    (eB' : FEqC (upC (In (extF X Ba))) B' (compF B (upS pF)))
    (ed' : FEqC (upC (upC (upC (In (extF X Ba))))) d' (compF d (upS (upS (upS pF)))))
    (ef' : FEqC (In (extF X Ba)) f' (compF f pF)) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X}⟨x, u⟩ → ∀ R0,
    {lamF Ba (recF A' B' d' (appF f' qF))}⟨x, R0, u⟩ → ∀ a0, {a}⟨x, a0, u⟩ → ∀ g, {f}⟨x, g, u⟩ →
    ∀ c1, Pair⟨c1, x, a0⟩ → ∀ dd, {B}⟨c1, dd, u⟩ →
    Fn⟨R0, dd⟩ ∧ ∀ b, ∀ v, Ap⟨R0, b, v⟩ → ∃ t, Ap⟨g, b, t⟩ ∧ {RecAt A B d}⟨x, t, v, u⟩) :=
  .lem "recs.pt" (by
  zintro u hu x hx R0 hR0 a0 ha0 g hg c1 hc1 dd hdd
  zobtain ⟨ba, hba, _⟩ := hBa u hu x hx
  zhave hfn := lam_fn S.hX hBa (S.body_fun hd hdm ha ham hf hfm hBa eBa eA' eB' ed' ef')
    u hu x hx R0 hR0 ba hba
  zobtain ⟨K, hK, _⟩ := lam_fun S.hX S.hA S.hB u hu x hx
  zhave had : fml% Ap⟨K, a0, dd⟩
  · zapply lam_ap A B u x K hK a0 dd; zsplit
    · zexact ham u hu x hx a0 ha0
    · zexists c1; zsplit
      · zexact hc1
      · zexact hdd
  zhave e := S.ba_at ha eBa u hu x hx a0 ha0 K hK dd had ba hba
  zsplit
  · zrw e using fml%[z] Fn⟨R0, z⟩
    zexact hfn
  · zintro b v k
    zobtain ⟨hbBa, c, hc, hbody⟩ := lam_ap Ba (recF A' B' d' (appF f' qF)) u x R0 hR0 b v k
    zhave hcX := ext_pair S.hX hBa u hu x hx b hbBa c hc
    zapply S.body_pt hf hBa eA' eB' ed' ef' u hu c hcX x hx b hc g hg v
    zexact hbody)

/-- **The computation rule**, with `recs` as in the type theory. -/
def rec_betaR (hd : Fun (extF (extF (extF X A) FW) FH) d)
    (hdm : IntoT (extF (extF (extF X A) FW) FH) d (compF C supH))
    (ha : Fun X a) (ham : IntoT X a A) (hf : Fun X f)
    (hfm : IntoT X f (piF (compF B (pairF idF a)) (compF (wF A B) pF)))
    (hBa : Fun X Ba) (eBa : FEq X Ba (compF B (pairF idF a)))
    (eA' : FEqC (In (extF X Ba)) A' (compF A pF))
    (eB' : FEqC (upC (In (extF X Ba))) B' (compF B (upS pF)))
    (ed' : FEqC (upC (upC (upC (In (extF X Ba))))) d' (compF d (upS (upS (upS pF)))))
    (ef' : FEqC (In (extF X Ba)) f' (compF f pF)) : FEq X (recF A B d (supF a f))
    (compF d (pairF (pairF (pairF idF a) f) (lamF Ba (recF A' B' d' (appF f' qF))))) :=
  S.rec_beta hd hdm ha ham hf hfm
    (lam_fun S.hX hBa (S.body_fun hd hdm ha ham hf hfm hBa eBa eA' eB' ed' ef'))
    (S.recs_pt hd hdm ha ham hf hfm hBa eBa eA' eB' ed' ef')
end recs

end WH

/-! ### Variables of the context of the step

The substitutions `atSub`, `atSup` and `recs` of the type theory send the variable `i + 3` to `i`;
reindexing along `⟨…, a⟩` peels one `p` (`peel`, `var3_sub`). -/

/-- `t[p][⟨σ, a⟩] = t[σ]`. -/
def peel {Q t σ a : Fml} (ha : FunC Q a) : FEqC Q (compF (compF t pF) (pairF σ a)) (compF t σ) :=
  FEq.trans (FEq.symm (assoc _ _ _ _)) (comp_congrR t (p_pair ha))

/-- `t[p][p][p] = t[p][⟨p³, a⟩]`. -/
def var3_sub {Q Q' t a : Fml} (ha : FunC Q a) (hp : IntoC Q pF Q') :
    FEqC Q (compF (compF (compF t pF) pF) pF) (compF (compF t pF) (pairF rho3 a)) :=
  FEq.symm (FEq.trans (peel ha) (FEq.trans (assoc _ _ _ _) (comp_congrL (assoc _ _ _ _) hp)))

/-! ### W-types in the CwF -/

section
variable {Γ Δ : Obj}

/-- `W A B`. -/
def WT (A : Ty Γ) (B : Ty (ext Γ A)) : Ty Γ :=
  ⟨wF A.fml B.fml, .delay fun _ => W_fun Γ.ex A.ex B.ex⟩
/-- `W A B : Type`, for `A : Type` and `B : Type` over `Γ.A`. -/
def WT.U (A : Tm Γ (U Γ)) (B : Tm (ext Γ (El A)) (U _)) : Tm Γ (U Γ) :=
  ⟨wF A.fml B.fml, .delay fun _ => W_fun Γ.ex A.ex B.ex,
    .delay fun _ => W_intoU Γ.ex A.ex A.mem B.ex B.mem⟩
/-- `sup a f : W A B`, for `a : A` and `f : B[⟨id, a⟩] → W A B`. -/
def WT.sup {A : Ty Γ} {B : Ty (ext Γ A)} (a : Tm Γ A)
    (f : Tm Γ (Pi (B.sub (inst a)) ((WT A B).sub (p _)))) : Tm Γ (WT A B) :=
  ⟨supF a.fml f.fml, .delay fun _ => sup_fun Γ.ex A.ex B.ex a.ex a.mem f.ex f.mem,
    .delay fun _ => sup_into Γ.ex A.ex B.ex a.ex a.mem f.mem⟩

/-- **Congruence** of `W`, and **stability under reindexing**: `(W A B)[σ] = W A[σ] B[σ↑]` and
`(sup a f)[σ] = sup a[σ] f[σ]`. The recursion is reindexed by `rec_sub`. -/
def WT.congr {A A' : Ty Γ} (eA : TyEq A A') (B : Ty (ext Γ A)) (B' : Ty (ext Γ A'))
    (eB : FEq (ext Γ A).fml B.fml B'.fml) : TyEq (WT A B) (WT A' B') := .delay fun _ =>
  comp_congrR WOp (lam_congr Γ.ex A.ex eA eB)
def WT.sub (A : Ty Γ) (B : Ty (ext Γ A)) (σ : Hom Δ Γ) :
    TyEq ((WT A B).sub σ) (WT (A.sub σ) (B.sub (upH σ A))) := .delay fun _ =>
  FEq.symm (op_sub WOp (lam_sub σ.ex (FEq.refl _ _) (FEq.refl _ _)))
def WT.sup_sub {A : Ty Γ} {B : Ty (ext Γ A)} (a : Tm Γ A)
    (f : Tm Γ (Pi (B.sub (inst a)) ((WT A B).sub (p _)))) (σ : Hom Δ Γ) :
    FEq Δ.fml ((WT.sup a f).sub σ).fml (supF (a.sub σ).fml (f.sub σ).fml) := .delay fun _ =>
  FEq.symm (op_sub SupOp (pair_sub σ.ex (FEq.refl _ _) (FEq.refl _ _)))
end

end TTinZFC.CwF
