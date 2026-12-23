import TTinZFC.Id
/-!
# The type `2` in the category with families

* `2 = {∅, {∅}}` (`BoolF`), with `tt = {∅}` and `ff = ∅`.
* `ite c t e` (`IteF`) is defined by cases on the value of `c`: it is `t` if `c = {∅}`, and `e`
  otherwise.

`2 ∈ U` (`Bool_intoU`), `ite c t e ∈ C[c]` for `t ∈ C[tt]` and `e ∈ C[ff]` (`ite_into`), the
computation rules (`ite_tt`, `ite_ff`), and stability under reindexing (`ite_sub`), pointwise.
-/

namespace TTinZFC.CwF
open Fml Tac Lib Cat

/-- `2`: `y = {∅, {∅}}`. -/
def BoolF : Fml := constF (fml%[y, u] Two⟨y⟩)

/-- `ite c t e`: `t` if `c = {∅}`, and `e` otherwise. -/
def IteF (c t e : Fml) : Fml := fml%[x, y, u] ∃ v, {c}⟨x, v, u⟩ ∧
  ((One⟨v⟩ ∧ {t}⟨x, y, u⟩) ∨ (¬ One⟨v⟩ ∧ {e}⟨x, y, u⟩))

variable {P σ c c' t t' e e' C : Fml}

def Bool_fun (P : Fml) : FunC P BoolF := .lem "bool.fun" (by
  zunfold BoolF
  zintro u _ x _
  zobtain ⟨b, hb⟩ := twoEx
  zexists b; zsplit
  · zexact hb
  · zintro b' k; zexact twoUniq b' b k hb)

/-- `2 : Type`: `{∅, {∅}} ∈ u`. -/
def Bool_intoU (P : Fml) : IntoTC P BoolF UF := .lem "bool.intoU" (by
  zunfold BoolF UF InT
  zintro u hu x _ y hy
  zexists u; zsplit
  · zrfl
  · zobtain ⟨b, hbu, hb⟩ := guTwo u hu
    zhave k := twoUniq y b hy hb
    zrw ← k using fml%[w] w ∈ u
    zexact hbu)

/-- `tt : 2`. -/
def tt_into (P : Fml) : IntoTC P OneF BoolF := .lem "tt.into" (by
  zunfold OneF BoolF InT
  zintro u _ x _ y hy
  zobtain ⟨b, hb⟩ := twoEx
  zexists b; zsplit
  · zexact hb
  · zunfold Two_def at hb
    zapply hb y; zright; zexact hy)

/-- `ff : 2`. -/
def ff_into (P : Fml) : IntoTC P EmpF BoolF := .lem "ff.into" (by
  zunfold EmpF BoolF InT
  zintro u _ x _ y hy
  zobtain ⟨b, hb⟩ := twoEx
  zexists b; zsplit
  · zexact hb
  · zunfold Two_def at hb
    zapply hb y; zleft; zexact hy)

/-- `ite c t e` has exactly one value. -/
def ite_fun (hc : FunC P c) (ht : FunC P t) (he : FunC P e) : FunC P (IteF c t e) :=
  .lem "ite.fun" (by
  zintro u hu x hx
  zobtain ⟨v, hv, hvu⟩ := hc u hu x hx
  zunfold IteF
  zcases em (fml% One⟨v⟩) with k k
  · zobtain ⟨y, hy, hyu⟩ := ht u hu x hx
    zexists y; zsplit
    · zexists v; zsplit
      · zexact hv
      · zleft; zsplit
        · zexact k
        · zexact hy
    · zintro y' k'
      zobtain ⟨v', hv', k''⟩ := k'
      zhave e1 := hvu v' hv'
      zcases k'' with m m
      · zobtain ⟨_, m2⟩ := m
        zexact hyu y' m2
      · zobtain ⟨m1, _⟩ := m
        zexfalso
        zapply m1
        zrw ← e1 using fml%[w] One⟨w⟩
        zexact k
  · zobtain ⟨y, hy, hyu⟩ := he u hu x hx
    zexists y; zsplit
    · zexists v; zsplit
      · zexact hv
      · zright; zsplit
        · zexact k
        · zexact hy
    · zintro y' k'
      zobtain ⟨v', hv', k''⟩ := k'
      zhave e1 := hvu v' hv'
      zcases k'' with m m
      · zobtain ⟨m1, _⟩ := m
        zexfalso
        zapply k
        zrw e1 using fml%[w] One⟨w⟩
        zexact m1
      · zobtain ⟨_, m2⟩ := m
        zexact hyu y' m2)

/-- `ite c t e ∈ C[⟨id, c⟩]`, for `t ∈ C[⟨id, tt⟩]` and `e ∈ C[⟨id, ff⟩]`. -/
def ite_into (hcm : IntoTC P c BoolF) (htm : IntoTC P t (compF C (pairF idF OneF)))
    (hem : IntoTC P e (compF C (pairF idF EmpF))) :
    IntoTC P (IteF c t e) (compF C (pairF idF c)) := .lem "ite.into" (by
  zintro u hu x hx y hy
  zunfold IteF at hy
  zobtain ⟨v, hv, k⟩ := hy
  zunfold InT pairF
  zcases k with k k
  · zobtain ⟨ho, hty⟩ := k
    zhave m := htm u hu x hx y hty
    zunfold InT pairF at m
    zobtain ⟨s, ⟨d, ⟨x', ex, o', ho', hp⟩, hs⟩, hys⟩ := m
    zunfold OneF at ho'
    zhave e1 := oneUniq v o' ho ho'
    zexists s; zsplit
    · zexists d; zsplit
      · zexists x'; zsplit
        · zexact ex
        · zexists v; zsplit
          · zexact hv
          · zrw ← e1 using fml%[w] Pair⟨d, x', w⟩
            zexact hp
      · zexact hs
    · zexact hys
  · zobtain ⟨hno, hey⟩ := k
    zhave mv := hcm u hu x hx v hv
    zunfold InT BoolF at mv
    zobtain ⟨b, hb, hvb⟩ := mv
    zunfold Two_def at hb
    zhave he : fml% Emp⟨v⟩
    · zcases hb v hvb with q q
      · zexact q
      · zexfalso; zexact hno q
    zhave m := hem u hu x hx y hey
    zunfold InT pairF at m
    zobtain ⟨s, ⟨d, ⟨x', ex, o', ho', hp⟩, hs⟩, hys⟩ := m
    zunfold EmpF at ho'
    zhave e1 := empUniq v o' he ho'
    zexists s; zsplit
    · zexists d; zsplit
      · zexists x'; zsplit
        · zexact ex
        · zexists v; zsplit
          · zexact hv
          · zrw ← e1 using fml%[w] Pair⟨d, x', w⟩
            zexact hp
      · zexact hs
    · zexact hys)

/-- `ite tt t e = t`. -/
def ite_tt (t e : Fml) : FEqC P (IteF OneF t e) t := .lem "ite.tt" (by
  zunfold IteF OneF
  zintro u _ x _ y
  zsplit
  · zintro k
    zobtain ⟨v, hv, k'⟩ := k
    zcases k' with m m
    · zobtain ⟨_, m2⟩ := m
      zexact m2
    · zobtain ⟨m1, _⟩ := m
      zexfalso
      zexact m1 hv
  · zintro k
    zobtain ⟨o, ho⟩ := oneEx
    zexists o; zsplit
    · zexact ho
    · zleft; zsplit
      · zexact ho
      · zexact k)

/-- `ite ff t e = e`. -/
def ite_ff (t e : Fml) : FEqC P (IteF EmpF t e) e := .lem "ite.ff" (by
  zunfold IteF EmpF
  zintro u _ x _ y
  zsplit
  · zintro k
    zobtain ⟨v, hv, k'⟩ := k
    zcases k' with m m
    · zobtain ⟨m1, _⟩ := m
      zexfalso
      zexact empNotOne v hv m1
    · zobtain ⟨_, m2⟩ := m
      zexact m2
  · zintro k
    zobtain ⟨o, ho⟩ := empEx
    zexists o; zsplit
    · zexact ho
    · zright; zsplit
      · zintro m
        zexact empNotOne o ho m
      · zexact k)

/-- **Reindexing**: `(ite c t e)[σ] = ite c[σ] t[σ] e[σ]`, over a class. -/
def ite_sub (hσ : FunC P σ) (ec : FEqC P c' (compF c σ)) (et : FEqC P t' (compF t σ))
    (ee : FEqC P e' (compF e σ)) : FEqC P (IteF c' t' e') (compF (IteF c t e) σ) :=
  pt_sub hσ (.lem "ite.pt" (by
  zintro u hu x hx g hg y
  zhave hc := comp_pt hσ ec u hu x hx g hg
  zhave ht := comp_pt hσ et u hu x hx g hg y
  zhave he := comp_pt hσ ee u hu x hx g hg y
  zunfold IteF
  zsplit
  · zintro k
    zobtain ⟨v, hv, k'⟩ := k
    zexists v; zsplit
    · zapply hc v; zexact hv
    · zcases k' with m m
      · zobtain ⟨m1, m2⟩ := m
        zleft; zsplit
        · zexact m1
        · zapply ht; zexact m2
      · zobtain ⟨m1, m2⟩ := m
        zright; zsplit
        · zexact m1
        · zapply he; zexact m2
  · zintro k
    zobtain ⟨v, hv, k'⟩ := k
    zexists v; zsplit
    · zapply hc v; zexact hv
    · zcases k' with m m
      · zobtain ⟨m1, m2⟩ := m
        zleft; zsplit
        · zexact m1
        · zapply ht; zexact m2
      · zobtain ⟨m1, m2⟩ := m
        zright; zsplit
        · zexact m1
        · zapply he; zexact m2))

/-! ### `2` in the CwF -/

section
variable {Γ : Obj}

/-- `2`. -/
def BoolT (Γ : Obj) : Ty Γ := ⟨BoolF, .delay fun _ => Bool_fun _⟩
/-- `2 : Type`, `tt : 2` and `ff : 2`. -/
def BoolT.U (Γ : Obj) : Tm Γ (U Γ) :=
  ⟨BoolF, .delay fun _ => Bool_fun _, .delay fun _ => Bool_intoU _⟩
def BoolT.tt (Γ : Obj) : Tm Γ (BoolT Γ) :=
  ⟨OneF, .delay fun _ => One_fun _, .delay fun _ => tt_into _⟩
def BoolT.ff (Γ : Obj) : Tm Γ (BoolT Γ) :=
  ⟨EmpF, .delay fun _ => Emp_fun _, .delay fun _ => ff_into _⟩
/-- `ite c t e : C[⟨id, c⟩]`. -/
def BoolT.ite {C : Ty (ext Γ (BoolT Γ))} (c : Tm Γ (BoolT Γ)) (t : Tm Γ (C.sub (inst (BoolT.tt Γ))))
    (e : Tm Γ (C.sub (inst (BoolT.ff Γ)))) : Tm Γ (C.sub (inst c)) :=
  ⟨IteF c.fml t.fml e.fml, .delay fun _ => ite_fun c.ex t.ex e.ex,
    .delay fun _ => ite_into c.mem t.mem e.mem⟩
end

end TTinZFC.CwF
