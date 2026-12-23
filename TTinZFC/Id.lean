import TTinZFC.Pi
/-!
# Identity types in the category with families

* `Id(γ) = {z ∈ {∅} | a(γ) = b(γ)}`: the operation `IdOp` composed with `⟨a, b⟩`.
* `refl` is `∅`.

`Id(γ)` is a subset of `{∅}`, so it is in `U` (`id_intoU`), its only element is `∅` (`id_uip`), and
an element gives `a(γ) = b(γ)` (`id_reflect`). Reindexing and congruence are those of the
composite (`op_sub`, `pair_sub`, `comp_congrR`, `pair_congr`).
-/

namespace TTinZFC.CwF
open Fml Tac Lib Cat

/-- `y = {z ∈ {∅} | π₁(c) = π₂(c)}`. -/
def IdOp : Fml := fml%[c, y, u] ∀ z, z ∈ y ↔ Emp⟨z⟩ ∧ ∃ v, Fst⟨c, v⟩ ∧ Snd⟨c, v⟩

variable {P t a a' b b' p : Fml}

/-- `IdOp` is an operation: a subset of `{∅}`, by Separation. -/
def IdOp_op : Op IdOp := .lem "id.op" (by
  zintro u c
  zobtain ⟨o, ho⟩ := oneEx
  zunfold One_def at ho
  zobtain ⟨y, hy⟩ := Thm.ax (.sep (fml%[z] ∃ v, Fst⟨c, v⟩ ∧ Snd⟨c, v⟩)) [o]
  zhave hY : fml% {IdOp}⟨c, y, u⟩
  · zunfold IdOp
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
    zunfold IdOp at k
    zunfold IdOp at hY
    zexact setUniq (fml%[z] Emp⟨z⟩ ∧ ∃ v, Fst⟨c, v⟩ ∧ Snd⟨c, v⟩) y' y k hY)

/-- The elements of `IdOp(⟨v, w⟩)`: `z = ∅`, if `v = w`. -/
def idOp_mem : Thm [] (fml% ∀ u, ∀ c, ∀ v, ∀ w, Pair⟨c, v, w⟩ → ∀ y, {IdOp}⟨c, y, u⟩ →
    ∀ z, z ∈ y ↔ Emp⟨z⟩ ∧ v = w) := .lem "id.mem" (by
  zintro u c v w hc y hy z
  zunfold IdOp at hy
  zsplit
  · zintro hz
    zobtain ⟨he, m, hm1, hm2⟩ := hy z hz
    zhave e1 := fstPair c v w hc m hm1
    zhave e2 := sndPair c v w hc m hm2
    zsplit
    · zexact he
    · zrw e1 using fml%[k] k = w
      zexact e2
  · zintro k
    zobtain ⟨he, e⟩ := k
    zapply hy z; zsplit
    · zexact he
    · zexists v; zsplit
      · zapply fstPair c v w hc v; zrfl
      · zapply sndPair c v w hc v; zexact e)

/-- `Id(γ) ∈ U`: it is a subset of `{∅} ∈ U`. -/
def id_intoU (t : Fml) : IntoTC P (compF IdOp t) UF := .lem "id.intoU" (by
  zunfold UF InT
  zintro u hu x _ y hy
  zobtain ⟨c, _, hcy⟩ := hy
  zexists u; zsplit
  · zrfl
  · zobtain ⟨o, hou, ho⟩ := guOne u hu
    zunfold One_def at ho
    zapply guSub u hu o hou y
    zunfold Sub_def
    zintro z hz
    zunfold IdOp at hcy
    zobtain ⟨he, _⟩ := hcy z hz
    zapply ho z; zexact he)

/-- `refl ∈ Id(a, a)`: `∅ ∈ {z ∈ {∅} | a(γ) = a(γ)}`. -/
def refl_into (ha : FunC P a) : IntoTC P EmpF (compF IdOp (pairF a a)) := .lem "refl.into" (by
  zunfold EmpF InT pairF
  zintro u hu x hx y hy
  zobtain ⟨v, hv, _⟩ := ha u hu x hx
  zobtain ⟨c, hc⟩ := pairEx v v
  zobtain ⟨s, hs, _⟩ := IdOp_op u c
  zexists s; zsplit
  · zexists c; zsplit
    · zexists v; zsplit
      · zexact hv
      · zexists v; zsplit
        · zexact hv
        · zexact hc
    · zexact hs
  · zapply idOp_mem u c v v hc s hs y; zsplit
    · zexact hy
    · zrfl)

/-- **Reflection**: an element of `Id(γ)` gives `a(γ) = b(γ)`. -/
def id_reflect (ha : FunC P a) (hb : FunC P b) (hp : FunC P p)
    (hpm : IntoTC P p (compF IdOp (pairF a b))) : FEqC P a b := .lem "reflect" (by
  zintro u hu x hx y
  zobtain ⟨q, hq, _⟩ := hp u hu x hx
  zhave m := hpm u hu x hx q hq
  zunfold InT pairF at m
  zobtain ⟨s, ⟨c, ⟨v, hv, w, hw, hc⟩, hs⟩, hqs⟩ := m
  zobtain ⟨_, e⟩ := idOp_mem u c v w hc s hs q hqs
  zsplit
  · zintro k
    zhave e1 := Fun.uniq ha u hu x hx v hv y k
    zrw ← e1 using fml%[k] {b}⟨x, k, u⟩
    zrw ← e using fml%[k] {b}⟨x, k, u⟩
    zexact hw
  · zintro k
    zhave e1 := Fun.uniq hb u hu x hx w hw y k
    zrw ← e1 using fml%[k] {a}⟨x, k, u⟩
    zrw e using fml%[k] {a}⟨x, k, u⟩
    zexact hv)

/-- **UIP**: the only element of `Id(γ)` is `∅`. -/
def id_uip (hp : FunC P p) (hpm : IntoTC P p (compF IdOp t)) : FEqC P p EmpF := .lem "uip" (by
  zunfold EmpF
  zintro u hu x hx y
  zobtain ⟨q, hq, hqu⟩ := hp u hu x hx
  zhave hqe : fml% Emp⟨q⟩
  · zhave m := hpm u hu x hx q hq
    zunfold InT at m
    zobtain ⟨s, ⟨c, _, hs⟩, hqs⟩ := m
    zunfold IdOp at hs
    zobtain ⟨he, _⟩ := hs q hqs
    zexact he
  zsplit
  · zintro k
    zhave e := hqu y k
    zrw ← e using fml%[k] Emp⟨k⟩
    zexact hqe
  · zintro k
    zhave e := empUniq y q k hqe
    zrw ← e using fml%[k] {p}⟨x, k, u⟩
    zexact hq)

/-! ### `Id` and `refl` in the CwF -/

section
variable {Γ : Obj}

/-- `Id A a b`. -/
def Id {A : Ty Γ} (a b : Tm Γ A) : Ty Γ :=
  ⟨compF IdOp (pairF a.fml b.fml), .delay fun _ => op_fun IdOp_op (pair_fun a.ex b.ex)⟩
/-- `refl : Id A a a`. -/
def Id.refl {A : Ty Γ} (a : Tm Γ A) : Tm Γ (Id a a) :=
  ⟨EmpF, .delay fun _ => Emp_fun _, .delay fun _ => refl_into a.ex⟩
/-- **Reflection**: `a = b` for an element of `Id A a b`. -/
def Id.reflect {A : Ty Γ} {a b : Tm Γ A} (q : Tm Γ (Id a b)) : TmEq a b := .delay fun _ =>
  id_reflect a.ex b.ex q.ex q.mem
/-- **UIP**: every element of `Id A a b` is `refl`. -/
def Id.uip {A : Ty Γ} {a b : Tm Γ A} (q : Tm Γ (Id a b)) : FEq Γ.fml q.fml EmpF := .delay fun _ =>
  id_uip q.ex q.mem
/-- **Congruence** of `Id`. -/
def Id.congr {A : Ty Γ} {a a' b b' : Tm Γ A} (ea : TmEq a a') (eb : TmEq b b') :
    TyEq (Id a b) (Id a' b') := .delay fun _ => comp_congrR IdOp (pair_congr ea eb)
/-- **Stability under reindexing**: `(Id A a b)[σ] = Id A[σ] a[σ] b[σ]`. -/
def Id.sub {Δ : Obj} {A : Ty Γ} (a b : Tm Γ A) (σ : Hom Δ Γ) :
    TyEq ((Id a b).sub σ) (Id (a.sub σ) (b.sub σ)) := .delay fun _ =>
  FEq.symm (op_sub IdOp (pair_sub σ.ex (FEq.refl _ _) (FEq.refl _ _)))
end

end TTinZFC.CwF
