import TTinZFC.Sig
/-!
# `Prop` in the category with families

* `Prop = {∅, {∅}}` (`BoolF`): a proposition is a subset of `{∅}`, and `PLift p` is `p` itself.
* `(∀ x:A. P)(γ) = {z ∈ {∅} | ∀ a ∈ A(γ). ∅ ∈ P(⟨γ, a⟩)}` (`allF`): the operation `AllOp`
  composed with the family `λ A. P`, as `Σ` is. Reindexing and congruence are those of `λ`.
* Every proof is `∅`, and `exf h` is interpreted as `abort h` is (`BotF`): the type `PLift ⊥` is
  empty (`bot_empty`).

A proposition is in `U` (`prop_intoU`), `∀` is a proposition (`all_intoProp`), introduction and
elimination (`all_intro`, `all_elim`), and proof irrelevance (`prop_irr`).
-/

namespace TTinZFC.CwF
open Fml Tac Lib Cat

/-- `y = {z ∈ {∅} | ∀ a. ∅ ∈ f(a)}`, for a function `f`. -/
def AllOp : Fml := fml%[f, y, u] ∀ z, z ∈ y ↔ Emp⟨z⟩ ∧ ∀ a, ∀ s, Ap⟨f, a, s⟩ → ∃ e ∈ s, Emp⟨e⟩

/-- `∀ x:A. P`: `AllOp` composed with the family `λ A. P`. -/
def allF (A P : Fml) : Fml := compF AllOp (lamF A P)

variable {X Q A A' P P' a h s t : Fml}

/-- `AllOp` is an operation: a subset of `{∅}`, by Separation. -/
def AllOp_op : Op AllOp := .lem "all.op" (by
  zintro u f
  zobtain ⟨o, ho⟩ := oneEx
  zunfold One_def at ho
  zobtain ⟨y, hy⟩ := Thm.ax (.sep (fml%[z] ∀ a, ∀ s, Ap⟨f, a, s⟩ → ∃ e ∈ s, Emp⟨e⟩)) [o]
  zhave hY : fml% {AllOp}⟨f, y, u⟩
  · zunfold AllOp
    zintro z; zsplit
    · zintro hz
      zobtain ⟨hzo, hv⟩ := hy z hz
      zsplit
      · zapply ho z; zexact hzo
      · zexact hv
    · zintro k
      zobtain ⟨hz, hv⟩ := k
      zapply hy z; zsplit
      · zapply ho z; zexact hz
      · zexact hv
  zexists y; zsplit
  · zexact hY
  · zintro y' k
    zunfold AllOp at k
    zunfold AllOp at hY
    zexact setUniq (fml%[z] Emp⟨z⟩ ∧ ∀ a, ∀ s, Ap⟨f, a, s⟩ → ∃ e ∈ s, Emp⟨e⟩) y' y k hY)

/-- `y ∈ {∅, {∅}}` iff `y = ∅` or `y = {∅}`. -/
def bool_mem : Thm [] (fml% ∀ u, ∀ x, ∀ y, {InT BoolF}⟨x, y, u⟩ ↔ Emp⟨y⟩ ∨ One⟨y⟩) :=
  .lem "bool.mem" (by
  zintro u x y
  zunfold InT BoolF
  zsplit
  · zintro k
    zobtain ⟨b, hb, hyb⟩ := k
    zunfold Two_def at hb
    zexact hb y hyb
  · zintro k
    zobtain ⟨b, hb⟩ := twoEx
    zexists b; zsplit
    · zexact hb
    · zunfold Two_def at hb
      zapply hb y; zexact k)

/-- The elements of a proposition are `∅`. -/
def prop_pt (hpm : IntoTC Q P BoolF) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {Q}⟨x, u⟩ → ∀ s,
    {P}⟨x, s, u⟩ → ∀ z ∈ s, Emp⟨z⟩) := .lem "prop.pt" (by
  zintro u hu x hx s hs z hz
  zhave k := hpm u hu x hx s hs
  zcases bool_mem u x s k with m m
  · zexfalso
    zunfold Emp_def at m
    zexact m z hz
  · zunfold One_def at m
    zexact m z hz)

/-- **`PLift p : Type`**: a proposition is a subset of `{∅} ∈ u`. -/
def prop_intoU (hpm : IntoTC Q P BoolF) : IntoTC Q P UF := .lem "prop.intoU" (by
  zintro u hu x hx s hs
  zunfold UF InT
  zexists u; zsplit
  · zrfl
  zobtain ⟨o, hou, ho⟩ := guOne u hu
  zapply guSub u hu o hou s
  zunfold Sub_def
  zintro z hz
  zunfold One_def at ho
  zapply ho z
  zexact prop_pt hpm u hu x hx s hs z hz)

/-- **`∀ x:A. P : Prop`**: its value is a subset of `{∅}`. -/
def all_intoProp (t : Fml) : IntoTC Q (compF AllOp t) BoolF := .lem "all.intoProp" (by
  zintro u hu x hx y hy
  zobtain ⟨g, _, hgy⟩ := hy
  zunfold AllOp at hgy
  zapply bool_mem u x y
  zapply subOne y
  zintro z hz
  zobtain ⟨k, _⟩ := hgy z hz
  zexact k)

/-- **Introduction**: `∅ ∈ (∀ x:A. P)(γ)` if `P` has a proof `t` over `Γ.A`: `t(⟨γ, a⟩) = ∅` is in
`P(⟨γ, a⟩)`. -/
def all_intro (hX : Def X) (hA : Fun X A) (hP : Fun (extF X A) P) (hPm : IntoT (extF X A) P BoolF)
    (ht : Fun (extF X A) t) (htm : IntoT (extF X A) t P) : IntoT X EmpF (allF A P) :=
  .lem "all.intro" (by
  zintro u hu x hx e he
  zunfold EmpF at he
  zobtain ⟨g, hg, _⟩ := lam_fun hX hA hP u hu x hx
  zobtain ⟨y, hy, _⟩ := AllOp_op u g
  zunfold InT allF
  zexists y; zsplit
  · zexists g; zsplit
    · zexact hg
    · zexact hy
  zunfold AllOp at hy
  zapply hy e; zsplit
  · zexact he
  zintro a s has
  zobtain ⟨ha, c, hc, hPs⟩ := lam_ap A P u x g hg a s has
  zhave hcX := ext_pair hX hA u hu x hx a ha c hc
  zobtain ⟨b, hb, _⟩ := ht u hu c hcX
  zhave hbP := htm u hu c hcX b hb
  zunfold InT at hbP
  zobtain ⟨s', hs', hbs'⟩ := hbP
  zobtain ⟨s0, _, hs0u⟩ := hP u hu c hcX
  zhave e1 := hs0u s' hs'
  zhave e2 := hs0u s hPs
  zexists b; zsplit
  · zrw ← e2 using fml%[v] b ∈ v
    zrw e1 using fml%[v] b ∈ v
    zexact hbs'
  · zexact prop_pt hPm u hu c hcX s' hs' b hbs')

/-- **Elimination**: `∅ ∈ P(⟨γ, a(γ)⟩)` if `(∀ x:A. P)(γ)` has an element. -/
def all_elim (hX : Def X) (hA : Fun X A) (hP : Fun (extF X A) P) (hh : Fun X h)
    (hhm : IntoT X h (allF A P)) (ha : Fun X a) (ham : IntoT X a A) :
    IntoT X EmpF (compF P (pairF idF a)) := .lem "all.elim" (by
  zintro u hu x hx e he
  zunfold EmpF at he
  zobtain ⟨v, hv, _⟩ := hh u hu x hx
  zhave k := hhm u hu x hx v hv
  zunfold InT allF at k
  zobtain ⟨y, ⟨g, hg, hgy⟩, hvy⟩ := k
  zunfold AllOp at hgy
  zobtain ⟨_, hall⟩ := hgy v hvy
  zobtain ⟨a0, ha0, _⟩ := ha u hu x hx
  zhave ha0A := ham u hu x hx a0 ha0
  zobtain ⟨c, hc⟩ := pairEx x a0
  zhave hcX := ext_pair hX hA u hu x hx a0 ha0A c hc
  zobtain ⟨s, hs, _⟩ := hP u hu c hcX
  zhave has : fml% Ap⟨g, a0, s⟩
  · zapply lam_ap A P u x g hg a0 s; zsplit
    · zexact ha0A
    · zexists c; zsplit
      · zexact hc
      · zexact hs
  zobtain ⟨e', he's, he'⟩ := hall a0 s has
  zunfold InT pairF
  zexists s; zsplit
  · zexists c; zsplit
    · zexists x; zsplit
      · zrfl
      · zexists a0; zsplit
        · zexact ha0
        · zexact hc
    · zexact hs
  · zhave ee := empUniq e e' he he'
    zrw ← ee using fml%[v] v ∈ s
    zexact he's)

/-- **Proof irrelevance**: two elements of a proposition are equal. -/
def prop_irr (hpm : IntoTC Q P BoolF) (hs : FunC Q s) (hsm : IntoTC Q s P) (ht : FunC Q t)
    (htm : IntoTC Q t P) : FEqC Q s t := .lem "prop.irr" (by
  zintro u hu x hx y
  zobtain ⟨s0, hs0, hs0u⟩ := hs u hu x hx
  zobtain ⟨t0, ht0, ht0u⟩ := ht u hu x hx
  zhave ks := hsm u hu x hx s0 hs0
  zunfold InT at ks
  zobtain ⟨r, hr, hs0r⟩ := ks
  zhave kt := htm u hu x hx t0 ht0
  zunfold InT at kt
  zobtain ⟨r', hr', ht0r⟩ := kt
  zhave e := empUniq s0 t0 (prop_pt hpm u hu x hx r hr s0 hs0r) (prop_pt hpm u hu x hx r' hr' t0 ht0r)
  zsplit
  · zintro k
    zhave ey := hs0u y k
    zrw ← ey using fml%[v] {t}⟨x, v, u⟩
    zrw ← e using fml%[v] {t}⟨x, v, u⟩
    zexact ht0
  · zintro k
    zhave ey := ht0u y k
    zrw ← ey using fml%[v] {s}⟨x, v, u⟩
    zrw e using fml%[v] {s}⟨x, v, u⟩
    zexact hs0)

/-- **`PLift ⊥` is empty**: `(∀ p:Prop. p)(γ) = ∅`, since `∅ ∉ ∅`. -/
def bot_empty (hhm : IntoTC Q h (allF BoolF qF)) : IntoTC Q h EmpF := .lem "bot.empty" (by
  zintro u hu x hx v hv
  zhave k := hhm u hu x hx v hv
  zunfold InT allF at k
  zobtain ⟨y, ⟨g, hg, hgy⟩, hvy⟩ := k
  zunfold AllOp at hgy
  zobtain ⟨_, hall⟩ := hgy v hvy
  zobtain ⟨e, he⟩ := empEx
  zobtain ⟨c, hc⟩ := pairEx x e
  zhave has : fml% Ap⟨g, e, e⟩
  · zapply lam_ap BoolF qF u x g hg e e; zsplit
    · zapply bool_mem u x e; zleft; zexact he
    · zexists c; zsplit
      · zexact hc
      · zapply sndPair c x e hc e; zrfl
  zobtain ⟨e', he'e, _⟩ := hall e e has
  zexfalso
  zunfold Emp_def at he
  zexact he e' he'e)

/-! ### `Prop` in the CwF -/

section
variable {Γ : Obj}

/-- `Prop`, and `Prop : Type`. -/
def PropT (Γ : Obj) : Ty Γ := BoolT Γ
def PropT.U (Γ : Obj) : Tm Γ (U Γ) := BoolT.U Γ
/-- `PLift p : Type`. -/
def PLift (p : Tm Γ (PropT Γ)) : Tm Γ (U Γ) := ⟨p.fml, p.ex, .delay fun _ => prop_intoU p.mem⟩
/-- `∀ x:A. P : Prop`. -/
def All (A : Ty Γ) (P : Tm (ext Γ A) (PropT _)) : Tm Γ (PropT Γ) :=
  ⟨allF A.fml P.fml, .delay fun _ => op_fun AllOp_op (lam_fun Γ.ex A.ex P.ex),
    .delay fun _ => all_intoProp _⟩
/-- Introduction and elimination: `∅ : PLift (∀ x:A. P)` and `∅ : PLift P[⟨id, a⟩]`. -/
def All.intro {A : Ty Γ} {P : Tm (ext Γ A) (PropT _)} (t : Tm (ext Γ A) (El (PLift P))) :
    Tm Γ (El (PLift (All A P))) :=
  ⟨EmpF, .delay fun _ => Emp_fun _, .delay fun _ => all_intro Γ.ex A.ex P.ex P.mem t.ex t.mem⟩
def All.elim {A : Ty Γ} {P : Tm (ext Γ A) (PropT _)} (k : Tm Γ (El (PLift (All A P))))
    (a : Tm Γ A) : Tm Γ ((El (PLift P)).sub (inst a)) :=
  ⟨EmpF, .delay fun _ => Emp_fun _, .delay fun _ => all_elim Γ.ex A.ex P.ex k.ex k.mem a.ex a.mem⟩
/-- **Proof irrelevance**. -/
def PLift.irr {p : Tm Γ (PropT Γ)} (s t : Tm Γ (El (PLift p))) : TmEq s t := .delay fun _ =>
  prop_irr p.mem s.ex s.mem t.ex t.mem
end

end TTinZFC.CwF
