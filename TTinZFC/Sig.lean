import TTinZFC.Bool
/-!
# `Σ` in the category with families

* `Σ(γ)` (`sigF`): the set of pairs `⟨a, b⟩` with `a ∈ A(γ)` and `b ∈ B(⟨γ, a⟩)`. It is the
  operation `SigOp`, which sends a function `f` to `{⟨a, b⟩ | b ∈ f(a)}`, composed with the family
  `λ(γ) = {⟨a, B(⟨γ, a⟩)⟩ | a ∈ A(γ)}` (`lamF`). Reindexing and congruence are those of `λ`
  (`lam_sub`, `lam_congr`).
* `pair a b` is `⟨a, b⟩` (`pairF`), and `fst p`, `snd p` are `p` composed with the projections
  `pF`, `qF`.

The elements of `Σ(γ)` (`sig_mem`), `Σ(γ)` a set (`sig_fun`), in `U` if `A` and `B` are
(`sig_intoU`), pairs in `Σ` (`pair_intoSig`), the projections (`fst_into`, `snd_into`), and η
(`sig_eta`). The β-rules are `p_pair` and `q_pair`.
-/

namespace TTinZFC.CwF
open Fml Tac Lib Cat

/-- `y = {⟨a, b⟩ | b ∈ f(a)}`, for a function `f`. -/
def SigOp : Fml := fml%[f, y, u] ∀ p, p ∈ y ↔ ∃ a, ∃ s, Ap⟨f, a, s⟩ ∧ ∃ b ∈ s, Pair⟨p, a, b⟩

/-- `Σ A B`: `SigOp` composed with the family `λ A. B`. -/
def sigF (A B : Fml) : Fml := compF SigOp (lamF A B)

variable {X P A A' B B' a b p : Fml}

/-- `SigOp` is an operation: its value is a subset of `⋃⋃f × ⋃⋃⋃f`, by Separation. -/
def SigOp_op : Op SigOp := .lem "sig.op" (by
  zintro u f
  zobtain ⟨d, hd⟩ := Thm.ax .union [f]
  zobtain ⟨e, he⟩ := Thm.ax .union [d]
  zobtain ⟨g, hg⟩ := Thm.ax .union [e]
  -- `a ∈ e` and `s ∈ e` for `⟨a, s⟩ ∈ f`
  zhave hap : fml% ∀ a, ∀ s, Ap⟨f, a, s⟩ → a ∈ e ∧ s ∈ e
  · zintro a s k
    zunfold Ap_def at k
    zobtain ⟨q, hqf, hq⟩ := k
    zobtain ⟨t, ht⟩ := upEx a s
    zhave htq : fml% t ∈ q
    · zunfold Pair_def at hq
      zapply hq t; zright; zexact ht
    zhave htd : fml% t ∈ d
    · zapply hd t; zexists q; zsplit
      · zexact hqf
      · zexact htq
    zsplit
    · zapply he a; zexists t; zsplit
      · zexact htd
      · zexact upMemL a s t ht
    · zapply he s; zexists t; zsplit
      · zexact htd
      · zexact upMemR a s t ht
  zobtain ⟨w, hw⟩ := prodBound e g
  zobtain ⟨y, hy⟩ :=
    Thm.ax (.sep (fml%[p] ∃ a, ∃ s, Ap⟨f, a, s⟩ ∧ ∃ b ∈ s, Pair⟨p, a, b⟩)) [w]
  zhave hY : fml% {SigOp}⟨f, y, u⟩
  · zunfold SigOp
    zintro p; zsplit
    · zintro k
      zobtain ⟨_, k'⟩ := hy p k
      zexact k'
    · zintro k
      zapply hy p; zsplit
      · zobtain ⟨a, s, has, b, hbs, hp⟩ := k
        zobtain ⟨hae, hse⟩ := hap a s has
        zhave hbg : fml% b ∈ g
        · zapply hg b; zexists s; zsplit
          · zexact hse
          · zexact hbs
        zexact hw a hae b hbg p hp
      · zexact k
  zexists y; zsplit
  · zexact hY
  · zintro y' k
    zunfold SigOp at k
    zunfold SigOp at hY
    zexact setUniq (fml%[p] ∃ a, ∃ s, Ap⟨f, a, s⟩ ∧ ∃ b ∈ s, Pair⟨p, a, b⟩) y' y k hY)

/-- **The elements of `Σ(γ)`**: the pairs `⟨a, b⟩` with `a ∈ A(γ)` and `b ∈ B(⟨γ, a⟩)`. -/
def sig_mem (A B : Fml) : Thm [] (fml% ∀ u, ∀ x, ∀ y, {sigF A B}⟨x, y, u⟩ → ∀ p, p ∈ y ↔
    ∃ a, {InT A}⟨x, a, u⟩ ∧ ∃ c, Pair⟨c, x, a⟩ ∧ ∃ b, {InT B}⟨c, b, u⟩ ∧ Pair⟨p, a, b⟩) :=
  .lem "sig.mem" (by
  zintro u x y hy p
  zunfold sigF at hy
  zobtain ⟨g, hg, hyg⟩ := hy
  zunfold SigOp at hyg
  zhave hap := lam_ap A B u x g hg
  zsplit
  · zintro k
    zobtain ⟨a, s, has, b, hbs, hp⟩ := hyg p k
    zobtain ⟨ha, c, hc, hB⟩ := hap a s has
    zexists a; zsplit
    · zexact ha
    · zexists c; zsplit
      · zexact hc
      · zexists b; zsplit
        · zunfold InT
          zexists s; zsplit
          · zexact hB
          · zexact hbs
        · zexact hp
  · zintro k
    zobtain ⟨a, ha, c, hc, b, hb, hp⟩ := k
    zunfold InT at hb
    zobtain ⟨s, hBs, hbs⟩ := hb
    zapply hyg p
    zexists a; zexists s; zsplit
    · zapply hap a s; zsplit
      · zexact ha
      · zexists c; zsplit
        · zexact hc
        · zexact hBs
    · zexists b; zsplit
      · zexact hbs
      · zexact hp)

/-- `Σ(γ)` is a set. -/
def sig_fun (hX : Def X) (hA : Fun X A) (hB : Fun (extF X A) B) : Fun X (sigF A B) :=
  op_fun SigOp_op (lam_fun hX hA hB)

/-- **`Σ A B : Type`** for `A : Type` and `B : Type` over `Γ.A`: `Σ(γ)` is a subset of
`A(γ) × ⋃_{a ∈ A(γ)} B(⟨γ, a⟩) ∈ u` (`guProd`). -/
def sig_intoU (hX : Def X) (hA : Fun X A) (hAU : IntoT X A UF) (hB : Fun (extF X A) B)
    (hBU : IntoT (extF X A) B UF) : IntoT X (sigF A B) UF := .lem "sig.intoU" (by
  zintro u hu x hx S hS
  zunfold UF InT
  zexists u; zsplit
  · zrfl
  zobtain ⟨a, ha, _⟩ := hA u hu x hx
  zobtain ⟨haU, w, hwu, hw⟩ := body_union hX hA hAU hB hBU u hu x hx a ha
  zobtain ⟨c, hc⟩ := prodEx a w
  zapply guSub u hu c (guProd u hu a haU w hwu c hc) S
  zunfold Sub_def
  zintro p hp
  zobtain ⟨a', ha', c', hc', b, hb, hpab⟩ := sig_mem A B u x S hS p hp
  zhave ha'a : fml% a' ∈ a
  · zapply val_mem hA u hu x hx a ha a'; zexact ha'
  zunfold Prod_def at hc
  zapply hc p
  zexists a'; zsplit
  · zexact ha'a
  · zexists b; zsplit
    · zexact hw a' ha'a c' hc' b hb
    · zexact hpab)

/-- The value of a term of `Σ` is a pair `⟨a, b⟩` with `a ∈ A(γ)` and `b ∈ B(⟨γ, a⟩)`. -/
def sig_pt (hpm : IntoTC P p (sigF A B)) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {P}⟨x, u⟩ → ∀ v,
    {p}⟨x, v, u⟩ → ∃ a, {InT A}⟨x, a, u⟩ ∧ ∃ c, Pair⟨c, x, a⟩ ∧ ∃ b, {InT B}⟨c, b, u⟩ ∧
      Pair⟨v, a, b⟩) := .lem "sig.pt" (by
  zintro u hu x hx v hv
  zhave k := hpm u hu x hx v hv
  zunfold InT at k
  zobtain ⟨S, hS, hvS⟩ := k
  zexact sig_mem A B u x S hS v hvS)

/-- `⟨a, b⟩ ∈ Σ A B` for `a ∈ A` and `b ∈ B[⟨id, a⟩]`. -/
def pair_intoSig (ha : FunC P a) (ham : IntoTC P a A) (hbm : IntoTC P b (compF B (pairF idF a)))
    (hS : FunC P (sigF A B)) : IntoTC P (pairF a b) (sigF A B) := .lem "pair.intoSig" (by
  zintro u hu x hx p hp
  zunfold pairF at hp
  zobtain ⟨a', ha', b', hb', hpab⟩ := hp
  zobtain ⟨S, hS', _⟩ := hS u hu x hx
  zunfold InT
  zexists S; zsplit
  · zexact hS'
  zapply sig_mem A B u x S hS' p
  zexists a'; zsplit
  · zexact ham u hu x hx a' ha'
  zhave k := hbm u hu x hx b' hb'
  zunfold InT pairF at k
  zobtain ⟨s, ⟨c, ⟨x', ex', y, hy, hc⟩, hBs⟩, hbs⟩ := k
  zobtain ⟨a0, _, ha0u⟩ := ha u hu x hx
  zhave e1 := ha0u y hy
  zhave e2 := ha0u a' ha'
  zexists c; zsplit
  · zrw ex' using fml%[v] Pair⟨c, v, a'⟩
    zrw ← e2 using fml%[v] Pair⟨c, x', v⟩
    zrw e1 using fml%[v] Pair⟨c, x', v⟩
    zexact hc
  · zexists b'; zsplit
    · zunfold InT
      zexists s; zsplit
      · zexact hBs
      · zexact hbs
    · zexact hpab)

/-- `fst p` has exactly one value. -/
def fst_fun (hp : FunC P p) (hpm : IntoTC P p (sigF A B)) : FunC P (compF pF p) :=
  .lem "fst.fun" (by
  zintro u hu x hx
  zobtain ⟨v, hv, hvu⟩ := hp u hu x hx
  zobtain ⟨a, _, c, _, b, _, hvab⟩ := sig_pt hpm u hu x hx v hv
  zexists a; zsplit
  · zexists v; zsplit
    · zexact hv
    · zapply fstPair v a b hvab a; zrfl
  · zintro a' k
    zobtain ⟨v', hv', hf⟩ := k
    zhave e := hvu v' hv'
    zhave hf' : fml% Fst⟨v, a'⟩
    · zrw e using fml%[w] Fst⟨w, a'⟩
      zexact hf
    zexact fstPair v a b hvab a' hf')

/-- `fst p ∈ A`. -/
def fst_into (hpm : IntoTC P p (sigF A B)) : IntoTC P (compF pF p) A := .lem "fst.into" (by
  zintro u hu x hx a' k
  zobtain ⟨v, hv, hf⟩ := k
  zobtain ⟨a, ha, c, _, b, _, hvab⟩ := sig_pt hpm u hu x hx v hv
  zhave e := fstPair v a b hvab a' hf
  zrw ← e using fml%[w] {InT A}⟨x, w, u⟩
  zexact ha)

/-- `snd p` has exactly one value. -/
def snd_fun (hp : FunC P p) (hpm : IntoTC P p (sigF A B)) : FunC P (compF qF p) :=
  .lem "snd.fun" (by
  zintro u hu x hx
  zobtain ⟨v, hv, hvu⟩ := hp u hu x hx
  zobtain ⟨a, _, c, _, b, _, hvab⟩ := sig_pt hpm u hu x hx v hv
  zexists b; zsplit
  · zexists v; zsplit
    · zexact hv
    · zapply sndPair v a b hvab b; zrfl
  · zintro b' k
    zobtain ⟨v', hv', hs⟩ := k
    zhave e := hvu v' hv'
    zhave hs' : fml% Snd⟨v, b'⟩
    · zrw e using fml%[w] Snd⟨w, b'⟩
      zexact hs
    zexact sndPair v a b hvab b' hs')

/-- `snd p ∈ B[⟨id, fst p⟩]`. -/
def snd_into (hpm : IntoTC P p (sigF A B)) :
    IntoTC P (compF qF p) (compF B (pairF idF (compF pF p))) := .lem "snd.into" (by
  zintro u hu x hx b' k
  zobtain ⟨v, hv, hs⟩ := k
  zobtain ⟨a, _, c, hc, b, hb, hvab⟩ := sig_pt hpm u hu x hx v hv
  zhave e := sndPair v a b hvab b' hs
  zunfold InT at hb
  zobtain ⟨s, hBs, hbs⟩ := hb
  zunfold InT pairF
  zexists s; zsplit
  · zexists c; zsplit
    · zexists x; zsplit
      · zrfl
      · zexists a; zsplit
        · zexists v; zsplit
          · zexact hv
          · zapply fstPair v a b hvab a; zrfl
        · zexact hc
    · zexact hBs
  · zrw ← e using fml%[w] w ∈ s
    zexact hbs)

/-- **η**: `⟨fst p, snd p⟩ = p`. -/
def sig_eta (hp : FunC P p) (hpm : IntoTC P p (sigF A B)) :
    FEqC P (pairF (compF pF p) (compF qF p)) p := .lem "sig.eta" (by
  zintro u hu x hx y
  zunfold pairF
  zsplit
  · zintro k
    zobtain ⟨a', ⟨v1, hv1, hf⟩, b', ⟨v2, hv2, hs⟩, hy⟩ := k
    zobtain ⟨v, hv, hvu⟩ := hp u hu x hx
    zobtain ⟨a, _, c, _, b, _, hvab⟩ := sig_pt hpm u hu x hx v hv
    zhave e1 := hvu v1 hv1
    zhave e2 := hvu v2 hv2
    zhave hf' : fml% Fst⟨v, a'⟩
    · zrw e1 using fml%[w] Fst⟨w, a'⟩
      zexact hf
    zhave hs' : fml% Snd⟨v, b'⟩
    · zrw e2 using fml%[w] Snd⟨w, b'⟩
      zexact hs
    zhave ea := fstPair v a b hvab a' hf'
    zhave eb := sndPair v a b hvab b' hs'
    zhave hy' : fml% Pair⟨y, a, b⟩
    · zrw ea using fml%[w] Pair⟨y, w, b⟩
      zrw eb using fml%[w] Pair⟨y, a', w⟩
      zexact hy
    zhave ey := pairUniq a b y v hy' hvab
    zrw ← ey using fml%[w] {p}⟨x, w, u⟩
    zexact hv
  · zintro k
    zobtain ⟨a, _, c, _, b, _, hyab⟩ := sig_pt hpm u hu x hx y k
    zexists a; zsplit
    · zexists y; zsplit
      · zexact k
      · zapply fstPair y a b hyab a; zrfl
    · zexists b; zsplit
      · zexists y; zsplit
        · zexact k
        · zapply sndPair y a b hyab b; zrfl
      · zexact hyab)

/-! ### `Σ` in the CwF -/

section
variable {Γ Δ : Obj}

/-- `Σ A B`. -/
def Sig (A : Ty Γ) (B : Ty (ext Γ A)) : Ty Γ :=
  ⟨sigF A.fml B.fml, .delay fun _ => sig_fun Γ.ex A.ex B.ex⟩
/-- `Σ A B : Type`, for `A : Type` and `B : Type` over `Γ.A`. -/
def Sig.U (A : Tm Γ (U Γ)) (B : Tm (ext Γ (El A)) (U _)) : Tm Γ (U Γ) :=
  ⟨sigF A.fml B.fml, .delay fun _ => sig_fun Γ.ex A.ex B.ex,
    .delay fun _ => sig_intoU Γ.ex A.ex A.mem B.ex B.mem⟩
/-- `⟨a, b⟩ : Σ A B`, for `a : A` and `b : B[⟨id, a⟩]`. -/
def Sig.pair {A : Ty Γ} {B : Ty (ext Γ A)} (a : Tm Γ A) (b : Tm Γ (B.sub (inst a))) :
    Tm Γ (Sig A B) :=
  ⟨pairF a.fml b.fml, .delay fun _ => pair_fun a.ex b.ex,
    .delay fun _ => pair_intoSig a.ex a.mem b.mem (Sig A B).ex⟩
/-- `fst p : A` and `snd p : B[⟨id, fst p⟩]`. -/
def Sig.fst {A : Ty Γ} {B : Ty (ext Γ A)} (p : Tm Γ (Sig A B)) : Tm Γ A :=
  ⟨compF pF p.fml, .delay fun _ => fst_fun p.ex p.mem, .delay fun _ => fst_into p.mem⟩
def Sig.snd {A : Ty Γ} {B : Ty (ext Γ A)} (p : Tm Γ (Sig A B)) : Tm Γ (B.sub (inst (Sig.fst p))) :=
  ⟨compF qF p.fml, .delay fun _ => snd_fun p.ex p.mem, .delay fun _ => snd_into p.mem⟩

/-- **β** and **η**. -/
def Sig.fstB {A : Ty Γ} {B : Ty (ext Γ A)} (a : Tm Γ A) (b : Tm Γ (B.sub (inst a))) :
    TmEq (Sig.fst (Sig.pair a b)) a := .delay fun _ => p_pair b.ex
def Sig.sndB {A : Ty Γ} {B : Ty (ext Γ A)} (a : Tm Γ A) (b : Tm Γ (B.sub (inst a))) :
    TmEq (Sig.snd (Sig.pair a b)) b := .delay fun _ => q_pair a.ex
def Sig.eta {A : Ty Γ} {B : Ty (ext Γ A)} (p : Tm Γ (Sig A B)) :
    TmEq (Sig.pair (Sig.fst p) (Sig.snd p)) p := .delay fun _ => sig_eta p.ex p.mem

/-- **Congruence** of `Σ`, and **stability under reindexing**: `(Σ A B)[σ] = Σ A[σ] B[σ↑]`. -/
def Sig.congr {A A' : Ty Γ} (eA : TyEq A A') (B : Ty (ext Γ A)) (B' : Ty (ext Γ A'))
    (eB : FEq (ext Γ A).fml B.fml B'.fml) : TyEq (Sig A B) (Sig A' B') := .delay fun _ =>
  comp_congrR SigOp (lam_congr Γ.ex A.ex eA eB)
def Sig.sub (A : Ty Γ) (B : Ty (ext Γ A)) (σ : Hom Δ Γ) :
    TyEq ((Sig A B).sub σ) (Sig (A.sub σ) (B.sub (upH σ A))) := .delay fun _ =>
  FEq.symm (op_sub SigOp (lam_sub σ.ex (FEq.refl _ _) (FEq.refl _ _)))
end

end TTinZFC.CwF
