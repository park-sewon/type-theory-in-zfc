import TTinZFC.Cat
import TTinZFC.Struct
/-!
# The category with families on the category of sets

* A type over `Γ` is a formula `A⟨γ, y, u⟩` with a theorem `∀γ ∈ Γ. ∃!y. A⟨γ, y⟩` (`Ty`).
  `y ∈ A(γ)` is `InT A`: `∃s. A⟨γ, s⟩ ∧ y ∈ s`.
* A term of `A` is a formula `t⟨γ, y, u⟩` with theorems `∀γ ∈ Γ. ∃!y. t⟨γ, y⟩` and
  `∀γ ∈ Γ. ∀y. t⟨γ, y⟩ → y ∈ A(γ)` (`Tm`).
* Reindexing along `σ : Δ → Γ` is composition: `∃γ. σ⟨δ, γ⟩ ∧ A⟨γ, y⟩` (`compF`), for types and
  terms alike. So `A[id] = A` and `A[σ ∘ τ] = A[σ][τ]` are the laws of the category.
* The extension `Γ.A` is the set of pairs `⟨γ, a⟩` with `γ ∈ Γ` and `a ∈ A(γ)` (`extF`), with the
  projection `p` (`Fst`), the variable `q` (`Snd`), and the pairing `⟨σ, a⟩` (`pairF`).
* Types and terms are equal if they have the same values (`FEq`). The laws of a category with
  families hold up to this equality.
* The types `0 = ∅`, `1 = {∅}`, and `Type = u`, with `0 : Type` and `1 : Type`, `⋆ : 1`, the
  η-rule of `1`, `abort`, and `El`; they are stable under reindexing.
-/

namespace TTinZFC.CwF
open Fml Tac Lib Cat

/-- `y ∈ A(x)`, for the family of sets defined by `A⟨x, s, u⟩`. -/
def InT (A : Fml) : Fml := fml%[x, y, u] ∃ s, {A}⟨x, s, u⟩ ∧ y ∈ s

/-- The values of `t` on the class `P` are in `A`. -/
abbrev IntoTC (P t A : Fml) : Type :=
  Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {P}⟨x, u⟩ → ∀ y, {t}⟨x, y, u⟩ → {InT A}⟨x, y, u⟩)
/-- The values of `t` on `X` are in `A`. -/
abbrev IntoT (X t A : Fml) : Type := IntoTC (In X) t A

/-- A type over `Γ`: a formula that defines a set for each `γ ∈ Γ`. -/
structure Ty (Γ : Obj) where
  /-- The formula `A⟨γ, y, u⟩`. -/
  fml : Fml
  /-- A ZFC proof of existence and uniqueness: for each `γ ∈ Γ`, exactly one `y` satisfies
  `A⟨γ, y, u⟩`. -/
  ex : Fun Γ.fml fml

/-- A term of `A`: a formula that defines an element of `A(γ)` for each `γ ∈ Γ`. -/
structure Tm (Γ : Obj) (A : Ty Γ) where
  /-- The formula `t⟨γ, y, u⟩`. -/
  fml : Fml
  /-- A ZFC proof of existence and uniqueness: for each `γ ∈ Γ`, exactly one `y` satisfies
  `t⟨γ, y, u⟩`. -/
  ex : Fun Γ.fml fml
  /-- A ZFC proof that the value at `γ` is an element of `A(γ)`. -/
  mem : IntoT Γ.fml fml A.fml

variable {X P Q : Fml} {σ σ' τ t t' a a' A A' : Fml}

/-! ### Values in a family -/

/-- Values in `A`, by an equal formula. -/
def IntoTC.congr (e : FEqC P t t') (h : IntoTC P t A) : IntoTC P t' A := .lem "intoT.congr" (by
  zintro u hu x hx y k
  zapply h u hu x hx y; zapply e u hu x hx y; zexact k)

/-- Values in an equal family. -/
def IntoTC.congrTy (e : FEqC P A A') (h : IntoTC P t A) : IntoTC P t A' := .lem "intoT.congrTy" (by
  zintro u hu x hx y k
  zhave m := h u hu x hx y k
  zunfold InT at m
  zunfold InT
  zobtain ⟨s, hs, hys⟩ := m
  zexists s; zsplit
  · zapply e u hu x hx s; zexact hs
  · zexact hys)

/-- Reindexing keeps values in the family. -/
def sub_intoT (hσ : IntoC P σ Q) (ht : IntoTC Q t A) : IntoTC P (compF t σ) (compF A σ) :=
  .lem "sub.intoT" (by
  zintro u hu x hx y k
  zobtain ⟨γ, hγ, hy⟩ := k
  zhave m := ht u hu γ (hσ u hu x hx γ hγ) y hy
  zunfold InT at m
  zunfold InT
  zobtain ⟨s, hs, hys⟩ := m
  zexists s; zsplit
  · zexists γ; zsplit
    · zexact hγ
    · zexact hs
  · zexact hys)

section
variable {Γ Δ : Obj}

def Ty.sub (A : Ty Γ) (σ : Hom Δ Γ) : Ty Δ :=
  ⟨compF A.fml σ.fml, .delay fun _ => comp_fun σ.ex σ.mem A.ex⟩
def Tm.sub {A : Ty Γ} (t : Tm Γ A) (σ : Hom Δ Γ) : Tm Δ (A.sub σ) :=
  ⟨compF t.fml σ.fml, .delay fun _ => comp_fun σ.ex σ.mem t.ex,
    .delay fun _ => sub_intoT σ.mem t.mem⟩
/-- A term of an equal type. -/
def Tm.conv {A B : Ty Γ} (t : Tm Γ A) (e : FEq Γ.fml A.fml B.fml) : Tm Γ B :=
  ⟨t.fml, t.ex, .delay fun _ => t.mem.congrTy e⟩

@[zsimp] theorem Ty.sub_fml (A : Ty Γ) (σ : Hom Δ Γ) : (A.sub σ).fml = compF A.fml σ.fml := rfl
@[zsimp] theorem Tm.sub_fml {A : Ty Γ} (t : Tm Γ A) (σ : Hom Δ Γ) :
    (t.sub σ).fml = compF t.fml σ.fml := rfl
end

/-! ### Context extension -/

/-- `Γ.A = {⟨γ, a⟩ | γ ∈ Γ, a ∈ A(γ)}`. -/
def extF (X A : Fml) : Fml :=
  fml%[c, u] ∀ p, p ∈ c ↔ ∃ x, {In X}⟨x, u⟩ ∧ ∃ a, {InT A}⟨x, a, u⟩ ∧ Pair⟨p, x, a⟩

/-- `Γ.A` is a set: a subset of `Γ × ⋃{A(γ) | γ ∈ Γ}`. -/
def ext_def (hX : Def X) (hA : Fun X A) : Def (extF X A) := .lem "ext.def" (by
  zintro u hu
  zobtain ⟨g, hg, _⟩ := hX u hu
  zhave hfun : fml% ∀ x ∈ g, ∃! s, {A}⟨x, s, u⟩
  · zintro x hx
    zapply hA u hu x
    zapply in_iff hX u hu g hg x
    zexact hx
  zobtain ⟨b, hb⟩ := image (fml%[x, s] {A}⟨x, s, u⟩) g hfun
  zobtain ⟨v, hv⟩ := Thm.ax .union [b]
  zobtain ⟨w, hw⟩ := prodEx g v
  zobtain ⟨c, hc⟩ :=
    Thm.ax (.sep (fml%[p] ∃ x, {In X}⟨x, u⟩ ∧ ∃ a, {InT A}⟨x, a, u⟩ ∧ Pair⟨p, x, a⟩)) [w]
  zhave hE : fml% {extF X A}⟨c, u⟩
  · zunfold extF
    zintro p; zsplit
    · zintro hp
      zobtain ⟨_, k⟩ := hc p hp
      zexact k
    · zintro k
      zapply hc p; zsplit
      · zunfold Prod_def at hw
        zapply hw p
        zobtain ⟨x, hx, a, ha, hpair⟩ := k
        zhave hxg := in_iff hX u hu g hg x hx
        zexists x; zsplit
        · zexact hxg
        · zexists a; zsplit
          · zunfold InT at ha
            zobtain ⟨s, hs, has⟩ := ha
            zapply hv a
            zexists s; zsplit
            · zapply hb s
              zexists x; zsplit
              · zexact hxg
              · zexact hs
            · zexact has
          · zexact hpair
      · zexact k
  zexists c; zsplit
  · zexact hE
  · zintro c' hc'
    zunfold extF at hc'
    zunfold extF at hE
    zexact setUniq (fml%[p] ∃ x, {In X}⟨x, u⟩ ∧ ∃ a, {InT A}⟨x, a, u⟩ ∧ Pair⟨p, x, a⟩)
      c' c hc' hE)

/-- The elements of `Γ.A`. -/
def ext_mem (hX : Def X) (hA : Fun X A) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ c, {In (extF X A)}⟨c, u⟩ ↔
    ∃ x, {In X}⟨x, u⟩ ∧ ∃ a, {InT A}⟨x, a, u⟩ ∧ Pair⟨c, x, a⟩) := .lem "ext.mem" (by
  zintro u hu c
  zobtain ⟨e, he, _⟩ := ext_def hX hA u hu
  zhave hin := in_iff (ext_def hX hA) u hu e he c
  zunfold extF at he
  zsplit
  · zintro k
    zapply he c; zapply hin; zexact k
  · zintro k
    zapply hin; zapply he c; zexact k)

/-- The first projection `p : Γ.A → Γ`. -/
def pF : Fml := fml%[c, x, u] Fst⟨c, x⟩
/-- The variable `q : A[p]`. -/
def qF : Fml := fml%[c, a, u] Snd⟨c, a⟩
/-- The pairing `⟨σ, a⟩ : Δ → Γ.A`. -/
def pairF (σ a : Fml) : Fml :=
  fml%[d, c, u] ∃ x, {σ}⟨d, x, u⟩ ∧ ∃ y, {a}⟨d, y, u⟩ ∧ Pair⟨c, x, y⟩

@[zsimp] theorem pF_def : pF = fml%[c, x, u] Fst⟨c, x⟩ := rfl
@[zsimp] theorem qF_def : qF = fml%[c, a, u] Snd⟨c, a⟩ := rfl

def p_fun (hX : Def X) (hA : Fun X A) : Fun (extF X A) pF := .lem "p.fun" (by
  zintro u hu c hc
  zobtain ⟨x, _, a, _, hp⟩ := ext_mem hX hA u hu c hc
  zexists x; zsplit
  · zapply fstPair c x a hp x; zrfl
  · zintro x' k; zexact fstPair c x a hp x' k)

def p_into (hX : Def X) (hA : Fun X A) : Into (extF X A) pF X := .lem "p.into" (by
  zintro u hu c hc x' k
  zobtain ⟨x, hx, a, _, hp⟩ := ext_mem hX hA u hu c hc
  zhave e := fstPair c x a hp x' k
  zrw ← e using fml%[v] {In X}⟨v, u⟩
  zexact hx)

def q_fun (hX : Def X) (hA : Fun X A) : Fun (extF X A) qF := .lem "q.fun" (by
  zintro u hu c hc
  zobtain ⟨x, _, a, _, hp⟩ := ext_mem hX hA u hu c hc
  zexists a; zsplit
  · zapply sndPair c x a hp a; zrfl
  · zintro a' k; zexact sndPair c x a hp a' k)

def q_into (hX : Def X) (hA : Fun X A) : IntoT (extF X A) qF (compF A pF) := .lem "q.into" (by
  zintro u hu c hc a' k
  zobtain ⟨x, _, a, ha, hp⟩ := ext_mem hX hA u hu c hc
  zhave e := sndPair c x a hp a' k
  zunfold InT at ha
  zunfold InT
  zobtain ⟨s, hs, has⟩ := ha
  zexists s; zsplit
  · zexists x; zsplit
    · zapply fstPair c x a hp x; zrfl
    · zexact hs
  · zrw ← e using fml%[v] v ∈ s
    zexact has)

def pair_fun (hσ : FunC Q σ) (ha : FunC Q a) : FunC Q (pairF σ a) := .lem "pair.fun" (by
  zintro u hu d hd
  zobtain ⟨x, hx, hxu⟩ := hσ u hu d hd
  zobtain ⟨y, hy, hyu⟩ := ha u hu d hd
  zobtain ⟨c, hc⟩ := pairEx x y
  zunfold pairF
  zexists c; zsplit
  · zexists x; zsplit
    · zexact hx
    · zexists y; zsplit
      · zexact hy
      · zexact hc
  · zintro c' k
    zobtain ⟨x', hx', y', hy', hc'⟩ := k
    zhave e1 := hxu x' hx'
    zhave e2 := hyu y' hy'
    zapply pairUniq x y c' c
    · zrw e2 using fml%[v] Pair⟨c', x, v⟩
      zrw e1 using fml%[v] Pair⟨c', v, y'⟩
      zexact hc'
    · zexact hc)

def pair_into (hX : Def X) (hA : Fun X A) (hσ : FunC Q σ) (hσm : IntoC Q σ (In X))
    (ham : IntoTC Q a (compF A σ)) : IntoC Q (pairF σ a) (In (extF X A)) := .lem "pair.into" (by
  zintro u hu d hd c k
  zunfold pairF at k
  zobtain ⟨x, hx, y, hy, hc⟩ := k
  zapply ext_mem hX hA u hu c
  zexists x; zsplit
  · zexact hσm u hu d hd x hx
  · zexists y; zsplit
    · zhave m := ham u hu d hd y hy
      zunfold InT at m
      zobtain ⟨s, ⟨x', hx', hs⟩, hys⟩ := m
      zobtain ⟨x0, _, h0⟩ := hσ u hu d hd
      zhave e : fml% x' = x
      · ztrans x0
        · zexact h0 x' hx'
        · zsymm; zexact h0 x hx
      zunfold InT
      zexists s; zsplit
      · zrw e using fml%[v] {A}⟨v, s, u⟩
        zexact hs
      · zexact hys
    · zexact hc)

/-- `Γ.A`, with `p`, `q` and pairing. -/
def ext (Γ : Obj) (A : Ty Γ) : Obj := ⟨extF Γ.fml A.fml, .delay fun _ => ext_def Γ.ex A.ex⟩

section
variable {Γ Δ : Obj} {A : Ty Γ}

def p (A : Ty Γ) : Hom (ext Γ A) Γ :=
  ⟨pF, .delay fun _ => p_fun Γ.ex A.ex, .delay fun _ => p_into Γ.ex A.ex⟩
def q (A : Ty Γ) : Tm (ext Γ A) (A.sub (p A)) :=
  ⟨qF, .delay fun _ => q_fun Γ.ex A.ex, .delay fun _ => q_into Γ.ex A.ex⟩
def pair (σ : Hom Δ Γ) (a : Tm Δ (A.sub σ)) : Hom Δ (ext Γ A) :=
  ⟨pairF σ.fml a.fml, .delay fun _ => pair_fun σ.ex a.ex,
    .delay fun _ => pair_into Γ.ex A.ex σ.ex σ.mem a.mem⟩

@[zsimp] theorem ext_fml (A : Ty Γ) : (ext Γ A).fml = extF Γ.fml A.fml := rfl
@[zsimp] theorem p_fml (A : Ty Γ) : (p A).fml = pF := rfl
@[zsimp] theorem q_fml (A : Ty Γ) : (q A).fml = qF := rfl
@[zsimp] theorem pair_fml (σ : Hom Δ Γ) (a : Tm Δ (A.sub σ)) :
    (pair σ a).fml = pairF σ.fml a.fml := rfl
end

/-! ### The laws of the extension -/

/-- `p ∘ ⟨σ, a⟩ = σ`. -/
def p_pair (ha : FunC Q a) : FEqC Q (compF pF (pairF σ a)) σ := .lem "p.pair" (by
  zintro u hu d hd x
  zunfold pairF
  zsplit
  · zintro k
    zobtain ⟨c, ⟨x', hx', y, _, hc⟩, hfst⟩ := k
    zhave e := fstPair c x' y hc x hfst
    zrw ← e using fml%[v] {σ}⟨d, v, u⟩
    zexact hx'
  · zintro k
    zobtain ⟨y, hy, _⟩ := ha u hu d hd
    zobtain ⟨c, hc⟩ := pairEx x y
    zexists c; zsplit
    · zexists x; zsplit
      · zexact k
      · zexists y; zsplit
        · zexact hy
        · zexact hc
    · zapply fstPair c x y hc x; zrfl)

/-- `q[⟨σ, a⟩] = a`. -/
def q_pair (hσ : FunC Q σ) : FEqC Q (compF qF (pairF σ a)) a := .lem "q.pair" (by
  zintro u hu d hd y
  zunfold pairF
  zsplit
  · zintro k
    zobtain ⟨c, ⟨x, _, y', hy', hc⟩, hsnd⟩ := k
    zhave e := sndPair c x y' hc y hsnd
    zrw ← e using fml%[v] {a}⟨d, v, u⟩
    zexact hy'
  · zintro k
    zobtain ⟨x, hx, _⟩ := hσ u hu d hd
    zobtain ⟨c, hc⟩ := pairEx x y
    zexists c; zsplit
    · zexists x; zsplit
      · zexact hx
      · zexists y; zsplit
        · zexact k
        · zexact hc
    · zapply sndPair c x y hc y; zrfl)

/-- `⟨p, q⟩ = id`. -/
def pair_pq (hX : Def X) (hA : Fun X A) : FEq (extF X A) (pairF pF qF) idF := .lem "pair.pq" (by
  zintro u hu c hc c'
  zobtain ⟨x, _, a, _, hp⟩ := ext_mem hX hA u hu c hc
  zunfold pairF
  zsplit
  · zintro k
    zobtain ⟨x', hx', a', ha', hp'⟩ := k
    zhave e1 := fstPair c x a hp x' hx'
    zhave e2 := sndPair c x a hp a' ha'
    zapply pairUniq x a c' c
    · zrw e2 using fml%[v] Pair⟨c', x, v⟩
      zrw e1 using fml%[v] Pair⟨c', v, a'⟩
      zexact hp'
    · zexact hp
  · zintro e
    zexists x; zsplit
    · zapply fstPair c x a hp x; zrfl
    · zexists a; zsplit
      · zapply sndPair c x a hp a; zrfl
      · zrw ← e using fml%[v] Pair⟨v, x, a⟩
        zexact hp)

/-- `⟨σ, a⟩ ∘ τ = ⟨σ ∘ τ, a[τ]⟩`. -/
def pair_comp (hτ : FunC P τ) : FEqC P (compF (pairF σ a) τ) (pairF (compF σ τ) (compF a τ)) :=
  .lem "pair.comp" (by
  zintro u hu e he c
  zunfold pairF
  zsplit
  · zintro k
    zobtain ⟨d, hd, x, hx, y, hy, hc⟩ := k
    zexists x; zsplit
    · zexists d; zsplit
      · zexact hd
      · zexact hx
    · zexists y; zsplit
      · zexists d; zsplit
        · zexact hd
        · zexact hy
      · zexact hc
  · zintro k
    zobtain ⟨x, ⟨d, hd, hx⟩, y, ⟨d', hd', hy⟩, hc⟩ := k
    zobtain ⟨d0, _, h0⟩ := hτ u hu e he
    zhave e1 : fml% d' = d
    · ztrans d0
      · zexact h0 d' hd'
      · zsymm; zexact h0 d hd
    zexists d; zsplit
    · zexact hd
    · zexists x; zsplit
      · zexact hx
      · zexists y; zsplit
        · zrw e1 using fml%[v] {a}⟨v, y, u⟩
          zexact hy
        · zexact hc)

/-- Pairing respects equality. -/
def pair_congr (eσ : FEqC P σ σ') (ea : FEqC P a a') : FEqC P (pairF σ a) (pairF σ' a') :=
  .lem "pair.congr" (by
  zhave heσ := eσ
  zhave hea := ea
  zintro u hu d hd c
  zunfold pairF
  zsplit
  · zintro k
    zobtain ⟨x, hx, y, hy, hc⟩ := k
    zexists x; zsplit
    · zapply heσ u hu d hd x; zexact hx
    · zexists y; zsplit
      · zapply hea u hu d hd y; zexact hy
      · zexact hc
  · zintro k
    zobtain ⟨x, hx, y, hy, hc⟩ := k
    zexists x; zsplit
    · zapply heσ u hu d hd x; zexact hx
    · zexists y; zsplit
      · zapply hea u hu d hd y; zexact hy
      · zexact hc)

/-! ### Operations on sets

An operation is a formula `O⟨c, y, u⟩` that defines a function on all sets. A type former without
binders is interpreted by an operation composed with the tuple of its arguments (`pairF`), so that
reindexing needs no proof of its own. -/

/-- `O` defines a function on all sets. -/
abbrev Op (O : Fml) : Type := Thm [] (fml% ∀ u, ∀ c, ∃! y, {O}⟨c, y, u⟩)

/-- An operation composed with a function. -/
def op_fun {O : Fml} (hO : Op O) (ha : FunC P a) : FunC P (compF O a) := .lem "op.fun" (by
  zintro u hu x hx
  zobtain ⟨c, hc, hcu⟩ := ha u hu x hx
  zobtain ⟨y, hy, hyu⟩ := hO u c
  zexists y; zsplit
  · zexists c; zsplit
    · zexact hc
    · zexact hy
  · zintro y' k
    zobtain ⟨c', hc', hy'⟩ := k
    zhave e := hcu c' hc'
    zapply hyu y'
    zrw e using fml%[w] {O}⟨w, y', u⟩
    zexact hy')

/-- Reindexing at a point: if `a' = a ∘ σ` and `σ(x) = g`, then `a'(x) = a(g)`. -/
def comp_pt (hσ : FunC P σ) (e : FEqC P a' (compF a σ)) : Thm [] (fml% ∀ u, GUf⟨u⟩ →
    ∀ x, {P}⟨x, u⟩ → ∀ g, {σ}⟨x, g, u⟩ → ∀ v, {a'}⟨x, v, u⟩ ↔ {a}⟨g, v, u⟩) := .lem "comp.pt" (by
  zintro u hu x hx g hg v
  zsplit
  · zintro k
    zobtain ⟨g', hg', hv⟩ := e u hu x hx v k
    zhave e1 := Fun.uniq hσ u hu x hx g hg g' hg'
    zrw e1 using fml%[w] {a}⟨w, v, u⟩
    zexact hv
  · zintro k
    zapply e u hu x hx v
    zexists g; zsplit
    · zexact hg
    · zexact k)

/-- **Reindexing, pointwise**: `F' = F ∘ σ` if `F'(x) = F(g)` whenever `σ(x) = g`. -/
def pt_sub {F F' : Fml} (hσ : FunC P σ) (h : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {P}⟨x, u⟩ →
    ∀ g, {σ}⟨x, g, u⟩ → ∀ y, {F'}⟨x, y, u⟩ ↔ {F}⟨g, y, u⟩)) : FEqC P F' (compF F σ) :=
  .lem "pt.sub" (by
  zintro u hu x hx y
  zobtain ⟨g, hg, _⟩ := hσ u hu x hx
  zsplit
  · zintro k
    zexists g; zsplit
    · zexact hg
    · zapply h u hu x hx g hg y; zexact k
  · zintro k
    zobtain ⟨g', hg', k'⟩ := k
    zapply h u hu x hx g' hg' y; zexact k')

/-- **Reindexing** an operation composed with `a`. -/
def op_sub (O : Fml) (e : FEqC P a' (compF a σ)) : FEqC P (compF O a') (compF (compF O a) σ) :=
  FEq.trans (comp_congrR O e) (assoc P O a σ)

/-- **Reindexing** a pair. -/
def pair_sub {b b' : Fml} (hσ : FunC P σ) (ea : FEqC P a' (compF a σ))
    (eb : FEqC P b' (compF b σ)) : FEqC P (pairF a' b') (compF (pairF a b) σ) :=
  FEq.trans (pair_congr ea eb) (FEq.symm (pair_comp hσ))

/-! ### Under a binder

The class `upC P` of pairs `⟨x, a⟩` with `P x` and `a` any set, and `σ↑ = ⟨σ ∘ p, q⟩` on it. Laws
over classes need no premise that the type of the binder is a type, or that the extended context is
a set. -/

/-- The class of pairs `⟨x, a⟩` with `P x` and `a` any set. -/
def upC (P : Fml) : Fml := fml%[c, u] ∃ x, {P}⟨x, u⟩ ∧ ∃ a, Pair⟨c, x, a⟩
/-- `σ` under a binder: `σ↑ = ⟨σ ∘ p, q⟩`. -/
def upS (σ : Fml) : Fml := pairF (compF σ pF) qF

def p_funC (P : Fml) : FunC (upC P) pF := .lem "p.funC" (by
  zintro u _ c hc
  zunfold upC at hc
  zobtain ⟨x, _, a, hp⟩ := hc
  zexists x; zsplit
  · zapply fstPair c x a hp x; zrfl
  · zintro x' k; zexact fstPair c x a hp x' k)

def p_intoC (P : Fml) : IntoC (upC P) pF P := .lem "p.intoC" (by
  zintro u _ c hc x' k
  zunfold upC at hc
  zobtain ⟨x, hx, a, hp⟩ := hc
  zhave e := fstPair c x a hp x' k
  zrw ← e using fml%[v] {P}⟨v, u⟩
  zexact hx)

def q_funC (P : Fml) : FunC (upC P) qF := .lem "q.funC" (by
  zintro u _ c hc
  zunfold upC at hc
  zobtain ⟨x, _, a, hp⟩ := hc
  zexists a; zsplit
  · zapply sndPair c x a hp a; zrfl
  · zintro a' k; zexact sndPair c x a hp a' k)

/-- `σ↑` is a function on the class of pairs, whatever the type of the binder is. -/
def upS_fun (h : FunC P σ) : FunC (upC P) (upS σ) :=
  pair_fun (comp_fun (p_funC P) (p_intoC P) h) (q_funC P)

/-- `λ`: the graph `{⟨a, t(⟨x, a⟩)⟩ | a ∈ A(x)}`. -/
def lamF (A t : Fml) : Fml := fml%[x, y, u] ∀ z, z ∈ y ↔
  ∃ a, {InT A}⟨x, a, u⟩ ∧ ∃ c, Pair⟨c, x, a⟩ ∧ ∃ b, {t}⟨c, b, u⟩ ∧ Pair⟨z, a, b⟩

/-- **Reindexing under a binder**: `(λ A. t)[σ] = λ A[σ]. t[σ↑]`. No premise says that `A` is a
type, or that the extended context is a set. -/
def lam_sub {P σ A A' t t' : Fml} (hσ : FunC P σ) (eA : FEqC P A' (compF A σ))
    (et : FEqC (upC P) t' (compF t (upS σ))) : FEqC P (lamF A' t') (compF (lamF A t) σ) :=
  .lem "lam.sub" (by
  zhave hA := eA
  zhave ht := et
  zintro u hu x hx y
  zobtain ⟨g, hg, hgu⟩ := hσ u hu x hx
  zhave body : fml% ∀ z, (∃ a, {InT A'}⟨x, a, u⟩ ∧ ∃ c, Pair⟨c, x, a⟩ ∧ ∃ b, {t'}⟨c, b, u⟩ ∧ Pair⟨z, a, b⟩) ↔
      (∃ a, {InT A}⟨g, a, u⟩ ∧ ∃ c, Pair⟨c, g, a⟩ ∧ ∃ b, {t}⟨c, b, u⟩ ∧ Pair⟨z, a, b⟩)
  · zintro z; zsplit
    · zintro k
      zobtain ⟨a, ha, c, hc, b, hb, hz⟩ := k
      zunfold InT at ha
      zobtain ⟨s, hs, has⟩ := ha
      zhave k1 := hA u hu x hx s hs
      zobtain ⟨g', hg', hs'⟩ := k1
      zhave e := hgu g' hg'
      zexists a; zsplit
      · zunfold InT
        zexists s; zsplit
        · zrw e using fml%[v] {A}⟨v, s, u⟩
          zexact hs'
        · zexact has
      · zhave hP : fml% {upC P}⟨c, u⟩
        · zunfold upC
          zexists x; zsplit
          · zexact hx
          · zexists a; zexact hc
        zhave k2 := ht u hu c hP b hb
        zunfold upS pairF at k2
        zobtain ⟨d, ⟨g2, ⟨x2, hx2, hg2⟩, a2, ha2, hd⟩, hb2⟩ := k2
        zhave e1 := fstPair c x a hc x2 hx2
        zhave e2 := sndPair c x a hc a2 ha2
        zhave e3 : fml% g2 = g
        · zapply hgu g2
          zrw e1 using fml%[v] {σ}⟨v, g2, u⟩
          zexact hg2
        zexists d; zsplit
        · zrw e3 using fml%[v] Pair⟨d, v, a⟩
          zrw e2 using fml%[v] Pair⟨d, g2, v⟩
          zexact hd
        · zexists b; zsplit
          · zexact hb2
          · zexact hz
    · zintro k
      zobtain ⟨a, ha, d, hd, b, hb, hz⟩ := k
      zunfold InT at ha
      zobtain ⟨s, hs, has⟩ := ha
      zobtain ⟨c, hc⟩ := pairEx x a
      zexists a; zsplit
      · zunfold InT
        zexists s; zsplit
        · zapply hA u hu x hx s
          zexists g; zsplit
          · zexact hg
          · zexact hs
        · zexact has
      · zexists c; zsplit
        · zexact hc
        · zexists b; zsplit
          · zhave hP : fml% {upC P}⟨c, u⟩
            · zunfold upC
              zexists x; zsplit
              · zexact hx
              · zexists a; zexact hc
            zapply ht u hu c hP b
            zunfold upS pairF
            zexists d; zsplit
            · zexists g; zsplit
              · zexists x; zsplit
                · zapply fstPair c x a hc x; zrfl
                · zexact hg
              · zexists a; zsplit
                · zapply sndPair c x a hc a; zrfl
                · zexact hd
            · zexact hb
          · zexact hz
  zunfold lamF
  zsplit
  · zintro k
    zexists g; zsplit
    · zexact hg
    · zintro z; zsplit
      · zintro hz; zapply body z; zapply k z; zexact hz
      · zintro hz; zapply k z; zapply body z; zexact hz
  · zintro k
    zobtain ⟨g', hg', k'⟩ := k
    zhave e := hgu g' hg'
    zhave k2 : fml% ∀ z, z ∈ y ↔ ∃ a, {InT A}⟨g, a, u⟩ ∧ ∃ c, Pair⟨c, g, a⟩ ∧ ∃ b, {t}⟨c, b, u⟩ ∧ Pair⟨z, a, b⟩
    · zrw e using fml%[v] ∀ z, z ∈ y ↔ ∃ a, {InT A}⟨v, a, u⟩ ∧ ∃ c, Pair⟨c, v, a⟩ ∧ ∃ b, {t}⟨c, b, u⟩ ∧ Pair⟨z, a, b⟩
      zexact k'
    zintro z; zsplit
    · zintro hz; zapply body z; zapply k2 z; zexact hz
    · zintro hz; zapply k2 z; zapply body z; zexact hz)
/-! ### `Type`, `0`, `1` -/

/-- A family that does not depend on `x`: `C⟨y, u⟩`. -/
def constF (C : Fml) : Fml := fml%[x, y, u] {C}⟨y, u⟩
@[zsimp] theorem constF_def (C : Fml) : constF C = fml%[x, y, u] {C}⟨y, u⟩ := rfl

/-- A constant family is stable under reindexing. -/
def const_sub (C : Fml) (hσ : FunC P σ) : FEqC P (compF (constF C) σ) (constF C) :=
  .lem "const.sub" (by
  zintro u hu d hd y
  zsplit
  · zintro k
    zobtain ⟨x, _, k'⟩ := k
    zexact k'
  · zintro k
    zobtain ⟨x, hx, _⟩ := hσ u hu d hd
    zexists x; zsplit
    · zexact hx
    · zexact k)

/-- `Type`: `y = u`. -/
def UF : Fml := constF (fml%[y, u] y = u)
/-- `0`: `y = ∅`. -/
def EmpF : Fml := constF (fml%[y, u] Emp⟨y⟩)
/-- `1`: `y = {∅}`. -/
def OneF : Fml := constF (fml%[y, u] One⟨y⟩)
/-- `abort`: no value. -/
def BotF : Fml := constF (fml%[y, u] ⊥)

def U_fun (P : Fml) : FunC P UF := .lem "U.fun" (by
  zunfold UF
  zintro u _ x _
  zexists u; zsplit
  · zrfl
  · zintro y k; zexact k)

def Emp_fun (P : Fml) : FunC P EmpF := .lem "empty.fun" (by
  zunfold EmpF
  zintro u _ x _
  zobtain ⟨e, he⟩ := empEx
  zexists e; zsplit
  · zexact he
  · zintro e' k; zexact empUniq e' e k he)

def One_fun (P : Fml) : FunC P OneF := .lem "unit.fun" (by
  zunfold OneF
  zintro u _ x _
  zobtain ⟨o, ho⟩ := oneEx
  zexists o; zsplit
  · zexact ho
  · zintro o' k; zexact oneUniq o' o k ho)

/-- `0 : Type`: `∅ ∈ u`. -/
def Emp_intoU (P : Fml) : IntoTC P EmpF UF := .lem "empty.intoU" (by
  zunfold EmpF UF InT
  zintro u hu x _ y hy
  zexists u; zsplit
  · zrfl
  · zobtain ⟨e, heu, he⟩ := guEmp u hu
    zhave k := empUniq y e hy he
    zrw ← k using fml%[v] v ∈ u
    zexact heu)

/-- `1 : Type`: `{∅} ∈ u`. -/
def One_intoU (P : Fml) : IntoTC P OneF UF := .lem "unit.intoU" (by
  zunfold OneF UF InT
  zintro u hu x _ y hy
  zexists u; zsplit
  · zrfl
  · zobtain ⟨o, hou, ho⟩ := guOne u hu
    zhave k := oneUniq y o hy ho
    zrw ← k using fml%[v] v ∈ u
    zexact hou)

/-- `⋆ : 1`: `∅ ∈ {∅}`. -/
def star_into (P : Fml) : IntoTC P EmpF OneF := .lem "star.into" (by
  zunfold EmpF OneF InT
  zintro u _ x _ y hy
  zobtain ⟨o, ho⟩ := oneEx
  zexists o; zsplit
  · zexact ho
  · zunfold One_def at ho
    zapply ho y; zexact hy)

/-- The η-rule of `1`: every term of `1` is `⋆`. -/
def unit_eta (ht : FunC P t) (hm : IntoTC P t OneF) : FEqC P t EmpF := .lem "unit.eta" (by
  zhave hm' := hm
  zunfold EmpF
  zintro u hu x hx y
  zsplit
  · zintro k
    zhave m := hm' u hu x hx y k
    zunfold InT OneF at m
    zobtain ⟨s, hs, hys⟩ := m
    zunfold One_def at hs
    zexact hs y hys
  · zintro k
    zobtain ⟨y', hy', _⟩ := ht u hu x hx
    zhave m := hm' u hu x hx y' hy'
    zunfold InT OneF at m
    zobtain ⟨s, hs, hys⟩ := m
    zunfold One_def at hs
    zhave e := empUniq y y' k (hs y' hys)
    zrw ← e using fml%[v] {t}⟨x, v, u⟩
    zexact hy')

/-- There is no `γ ∈ Γ` with a term of `0`. -/
def emp_absurd (ht : FunC P t) (hm : IntoTC P t EmpF) :
    Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {P}⟨x, u⟩ → ⊥) := .lem "empty.absurd" (by
  zintro u hu x hx
  zobtain ⟨y, hy, _⟩ := ht u hu x hx
  zhave m := hm u hu x hx y hy
  zunfold InT EmpF at m
  zobtain ⟨s, hs, hys⟩ := m
  zunfold Emp_def at hs
  zexact hs y hys)

def abort_fun (ht : FunC P t) (hm : IntoTC P t EmpF) : FunC P BotF := .lem "abort.fun" (by
  zintro u hu x hx
  zexfalso
  zexact emp_absurd ht hm u hu x hx)

def abort_into (ht : FunC P t) (hm : IntoTC P t EmpF) : IntoTC P BotF A := .lem "abort.into" (by
  zintro u hu x hx y _
  zexfalso
  zexact emp_absurd ht hm u hu x hx)

section
variable {Γ Δ : Obj}

def U (Γ : Obj) : Ty Γ := ⟨UF, .delay fun _ => U_fun _⟩
def Empty (Γ : Obj) : Ty Γ := ⟨EmpF, .delay fun _ => Emp_fun _⟩
def Unit (Γ : Obj) : Ty Γ := ⟨OneF, .delay fun _ => One_fun _⟩
/-- `0 : Type`. -/
def emptyU (Γ : Obj) : Tm Γ (U Γ) := ⟨EmpF, .delay fun _ => Emp_fun _, .delay fun _ => Emp_intoU _⟩
/-- `1 : Type`. -/
def unitU (Γ : Obj) : Tm Γ (U Γ) := ⟨OneF, .delay fun _ => One_fun _, .delay fun _ => One_intoU _⟩
def star (Γ : Obj) : Tm Γ (Unit Γ) := ⟨EmpF, .delay fun _ => Emp_fun _, .delay fun _ => star_into _⟩
/-- A term of `Type` is a type. -/
def El (a : Tm Γ (U Γ)) : Ty Γ := ⟨a.fml, a.ex⟩
def abort (C : Ty Γ) (t : Tm Γ (Empty Γ)) : Tm Γ C :=
  ⟨BotF, .delay fun _ => abort_fun t.ex t.mem, .delay fun _ => abort_into t.ex t.mem⟩

/-! Stability under reindexing. `El a` and `a` have the same formula, so `El(a)[σ] = El(a[σ])`
holds by `FEq.refl`. -/

def U_sub (σ : Hom Δ Γ) : FEq Δ.fml ((U Γ).sub σ).fml (U Δ).fml := .delay fun _ => const_sub _ σ.ex
def Empty_sub (σ : Hom Δ Γ) : FEq Δ.fml ((Empty Γ).sub σ).fml (Empty Δ).fml :=
  .delay fun _ => const_sub _ σ.ex
def Unit_sub (σ : Hom Δ Γ) : FEq Δ.fml ((Unit Γ).sub σ).fml (Unit Δ).fml :=
  .delay fun _ => const_sub _ σ.ex
def emptyU_sub (σ : Hom Δ Γ) : FEq Δ.fml ((emptyU Γ).sub σ).fml (emptyU Δ).fml := .delay fun _ =>
  const_sub _ σ.ex
def unitU_sub (σ : Hom Δ Γ) : FEq Δ.fml ((unitU Γ).sub σ).fml (unitU Δ).fml :=
  .delay fun _ => const_sub _ σ.ex
def star_sub (σ : Hom Δ Γ) : FEq Δ.fml ((star Γ).sub σ).fml (star Δ).fml :=
  .delay fun _ => const_sub _ σ.ex
def abort_sub (C : Ty Γ) (t : Tm Γ (Empty Γ)) (σ : Hom Δ Γ) (t' : Tm Δ (Empty Δ)) :
    FEq Δ.fml ((abort C t).sub σ).fml (abort (C.sub σ) t').fml := .delay fun _ => const_sub _ σ.ex
def El_sub (a : Tm Γ (U Γ)) (σ : Hom Δ Γ) : FEq Δ.fml ((El a).sub σ).fml (a.sub σ).fml :=
  .delay fun _ => FEq.refl _ _
end

/-! ### The laws of reindexing, for types and terms -/

section
variable {Γ Δ Θ : Obj}

def Ty.sub_id (A : Ty Γ) : FEq Γ.fml (A.sub (id Γ)).fml A.fml := .delay fun _ => comp_id _ _
def Ty.sub_comp (A : Ty Γ) (σ : Hom Δ Γ) (τ : Hom Θ Δ) :
    FEq Θ.fml (A.sub (comp σ τ)).fml ((A.sub σ).sub τ).fml := .delay fun _ => assoc _ _ _ _
def Tm.sub_id {A : Ty Γ} (t : Tm Γ A) : FEq Γ.fml (t.sub (id Γ)).fml t.fml :=
  .delay fun _ => comp_id _ _
def Tm.sub_comp {A : Ty Γ} (t : Tm Γ A) (σ : Hom Δ Γ) (τ : Hom Θ Δ) :
    FEq Θ.fml (t.sub (comp σ τ)).fml ((t.sub σ).sub τ).fml := .delay fun _ => assoc _ _ _ _
/-- `p ∘ ⟨σ, a⟩ = σ`. -/
def EqH.p_pair {A : Ty Γ} (σ : Hom Δ Γ) (a : Tm Δ (A.sub σ)) : EqH (comp (p A) (pair σ a)) σ :=
  .delay fun _ => CwF.p_pair a.ex
/-- `q[⟨σ, a⟩] = a`. -/
def q_pair' {A : Ty Γ} (σ : Hom Δ Γ) (a : Tm Δ (A.sub σ)) :
    FEq Δ.fml ((q A).sub (pair σ a)).fml a.fml := .delay fun _ => CwF.q_pair σ.ex
/-- `⟨p, q⟩ = id`. -/
def EqH.pair_pq (A : Ty Γ) : EqH (pair (p A) (q A)) (id (ext Γ A)) :=
  .delay fun _ => CwF.pair_pq Γ.ex A.ex
/-- `⟨σ, a⟩ ∘ τ = ⟨σ ∘ τ, a[τ]⟩`. -/
def EqH.pair_comp {A : Ty Γ} (σ : Hom Δ Γ) (a : Tm Δ (A.sub σ)) (τ : Hom Θ Δ) :
    EqH (comp (pair σ a) τ) (pair (comp σ τ) ((a.sub τ).conv (FEq.symm (A.sub_comp σ τ)))) :=
  .delay fun _ => CwF.pair_comp τ.ex
end

/-! ### The instance

The category of sets and the category with families on it, as instances of the structures of
`Struct.lean`. Equality of types and of terms is equality of formulas on `Γ` (`TyEq`, `TmEq`). -/

/-- Equal types: their formulas have the same values on `Γ`. -/
abbrev TyEq {Γ : Obj} (A B : Ty Γ) : Type := FEq Γ.fml A.fml B.fml
/-- Equal terms: their formulas have the same values on `Γ`. -/
abbrev TmEq {Γ : Obj} {A B : Ty Γ} (t : Tm Γ A) (s : Tm Γ B) : Type := FEq Γ.fml t.fml s.fml

section
variable {Γ Δ : Obj}

/-- Reindexing respects equality. -/
def Ty.sub_congr {A A' : Ty Γ} {σ σ' : Hom Δ Γ} (eA : TyEq A A') (eσ : EqH σ σ') :
    TyEq (A.sub σ) (A'.sub σ') := .delay fun _ =>
  FEq.trans (comp_congrL eA σ.mem) (comp_congrR _ eσ)
def Tm.sub_congr {A : Ty Γ} {t s : Tm Γ A} {σ σ' : Hom Δ Γ} (e : TmEq t s) (eσ : EqH σ σ') :
    TmEq (t.sub σ) (s.sub σ') := .delay fun _ =>
  FEq.trans (comp_congrL e σ.mem) (comp_congrR _ eσ)
end

/-- The category of sets, an E-category. -/
def setsCat : ECat.{0, 0, 0} where
  Obj := Obj
  Hom := Hom
  Eq := EqH
  id := Cat.id
  comp := Cat.comp
  refl _ := FEq.refl _ _
  symm e := FEq.symm e
  trans e e' := FEq.trans e e'
  id_comp := EqH.id_comp
  comp_id := EqH.comp_id
  assoc := EqH.assoc
  comp_congr := EqH.comp_congr

/-- The category with families on the category of sets. -/
def sets : ECwF.{0, 0, 0, 0, 0, 0} setsCat where
  Ty := Ty
  TyEq := TyEq
  Tm := Tm
  TmEq := TmEq
  tyRefl _ := FEq.refl _ _
  tySymm e := FEq.symm e
  tyTrans e e' := FEq.trans e e'
  tmRefl _ := FEq.refl _ _
  tmSymm e := FEq.symm e
  tmTrans e e' := FEq.trans e e'
  subTy := Ty.sub
  subTm := Tm.sub
  conv e t := t.conv e
  subTy_id := Ty.sub_id
  subTy_comp := Ty.sub_comp
  subTm_id := Tm.sub_id
  subTm_comp := Tm.sub_comp
  conv_refl _ _ := FEq.refl _ _
  conv_trans _ _ _ := FEq.refl _ _
  conv_congr _ := fun e => e
  subTy_congr := Ty.sub_congr
  subTm_congr := Tm.sub_congr
  conv_sub _ _ _ := FEq.refl _ _
  one := unit
  bang := bang
  bang_uniq := bang_uniq
  ext := ext
  p := p
  q := q
  pair := pair
  p_pair := EqH.p_pair
  q_pair := q_pair'
  pair_pq := EqH.pair_pq
  pair_comp := EqH.pair_comp
  pair_congr := CwF.pair_congr

example : sets.Ty = Ty := rfl
example (Γ : Obj) (A B : Ty Γ) : sets.TyEq A B = FEq Γ.fml A.fml B.fml := rfl

end TTinZFC.CwF
