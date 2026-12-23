import TTinZFC.Lib
/-!
# The category of sets, explicitly in ZFC

Everything is relative to a parameter `u`, under the hypothesis `GU(u)`: a theorem about the
category is a ZFC theorem `∀u. GU(u) → …`.

* An object is a formula `X⟨x, u⟩` with a theorem that it defines exactly one set (`Def`). So the
  objects are the ZFC-definable sets. `x ∈ X` is `In X`: `∃s. X⟨s, u⟩ ∧ x ∈ s`.
* A morphism `X → Y` is a formula `f⟨x, y, u⟩`, with theorems `∀x ∈ X. ∃!y. f⟨x, y⟩` (`Fun`) and
  `∀x ∈ X. ∀y. f⟨x, y⟩ → y ∈ Y` (`Into`).
* Two morphisms are equal if there is a theorem that they have the same values on `X` (`FEq`).
  The laws of a category hold up to this ZFC-provable equality.

There are no quotients: an object, a morphism and an equality are data, computed from the
formulas, together with their proofs. The laws are stated for formulas (`idF`, `compF`), so that
the category with families (`CwF.lean`) uses them for reindexing too.
-/

namespace TTinZFC.Cat
open Fml Tac Lib

/-- `x ∈ X`, for the set defined by `X⟨s, u⟩`. -/
def In (X : Fml) : Fml := fml%[x, u] ∃ s, {X}⟨s, u⟩ ∧ x ∈ s

/-- `X` defines exactly one set. -/
abbrev Def (X : Fml) : Type := Thm [] (fml% ∀ u, GUf⟨u⟩ → ∃! x, {X}⟨x, u⟩)

/-! The statements are over a class `P⟨x, u⟩`; over a set `X` they are over the class `In X`. -/

/-- `f` defines a function on the class `P`. -/
abbrev FunC (P f : Fml) : Type :=
  Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {P}⟨x, u⟩ → ∃! y, {f}⟨x, y, u⟩)
/-- The values of `f` on `P` are in `Q`. -/
abbrev IntoC (P f Q : Fml) : Type :=
  Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {P}⟨x, u⟩ → ∀ y, {f}⟨x, y, u⟩ → {Q}⟨y, u⟩)
/-- `f` and `g` have the same values on `P`. -/
abbrev FEqC (P f g : Fml) : Type :=
  Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {P}⟨x, u⟩ → ∀ y, {f}⟨x, y, u⟩ ↔ {g}⟨x, y, u⟩)

/-- `f` defines a function on `X`. -/
abbrev Fun (X f : Fml) : Type := FunC (In X) f
/-- The values of `f` on `X` are in `Y`. -/
abbrev Into (X f Y : Fml) : Type := IntoC (In X) f (In Y)
/-- `f` and `g` have the same values on `X`. -/
abbrev FEq (X f g : Fml) : Type := FEqC (In X) f g

example (X f g : Fml) : FEq X f g = FEqC (In X) f g := rfl

/-- The identity: `y = x`. -/
def idF : Fml := fml%[x, y, u] y = x
/-- The composite `g ∘ f`: `∃y. f⟨x, y⟩ ∧ g⟨y, z⟩`. -/
def compF (g f : Fml) : Fml := fml%[x, z, u] ∃ y, {f}⟨x, y, u⟩ ∧ {g}⟨y, z, u⟩

@[zsimp] theorem idF_def : idF = fml%[x, y, u] y = x := rfl
@[zsimp] theorem compF_def (g f : Fml) :
    compF g f = fml%[x, z, u] ∃ y, {f}⟨x, y, u⟩ ∧ {g}⟨y, z, u⟩ := rfl

variable {X P Q R : Fml} {f f' g g' h : Fml}

/-! ### Laws for formulas -/

namespace FEq
def refl' (P f : Fml) : FEqC P f f := by
  zintro u _ x _ y
  zsplit <;> (zintro k; zexact k)

def symm' (e : FEqC P f g) : FEqC P g f := .lem "eq.symm" (by
  zhave he := e
  zintro u hu x hx y
  zsplit
  · zintro k; zapply he u hu x hx y; zexact k
  · zintro k; zapply he u hu x hx y; zexact k)

def trans' (e : FEqC P f g) (e' : FEqC P g h) : FEqC P f h := .lem "eq.trans" (by
  zhave he := e
  zhave he' := e'
  zintro u hu x hx y
  zsplit
  · zintro k; zapply he' u hu x hx y; zapply he u hu x hx y; zexact k
  · zintro k; zapply he u hu x hx y; zapply he' u hu x hx y; zexact k)

/-! `refl`, `symm` and `trans` are used everywhere, with formulas computed from objects, such as
`In Γ.fml`. They are inlined and delayed (`Thm.delay`), so that these formulas are computed only
when the proof term is needed. -/
@[macro_inline] def refl (P f : Fml) : FEqC P f f := .delay fun _ => refl' P f
@[macro_inline] def symm (e : FEqC P f g) : FEqC P g f := .delay fun _ => symm' e
@[macro_inline] def trans (e : FEqC P f g) (e' : FEqC P g h) : FEqC P f h :=
  .delay fun _ => trans' e e'
end FEq

/-- The value of a function is unique: `f⟨x, y⟩` and `f⟨x, y'⟩` give `y' = y`. -/
def Fun.uniq (hf : FunC P f) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {P}⟨x, u⟩ → ∀ y, {f}⟨x, y, u⟩ →
    ∀ y', {f}⟨x, y', u⟩ → y' = y) := .lem "fun.uniq" (by
  zintro u hu x hx y hy y' hy'
  zobtain ⟨v, _, hvu⟩ := hf u hu x hx
  zhave e1 := hvu y' hy'
  zhave e2 := hvu y hy
  zrw ← e2 using fml%[w] y' = w
  zexact e1)

/-- A function, by an equal formula. -/
def Fun.congr (e : FEqC P f g) (hf : FunC P f) : FunC P g := .lem "fun.congr" (by
  zhave he := e
  zintro u hu x hx
  zobtain ⟨y, hy, hyu⟩ := hf u hu x hx
  zexists y; zsplit
  · zapply he u hu x hx y; zexact hy
  · zintro y' k; zapply hyu y'; zapply he u hu x hx y'; zexact k)

/-- Values in `Y`, by an equal formula. -/
def Into.congr (e : FEqC P f g) (hf : IntoC P f Q) : IntoC P g Q := .lem "into.congr" (by
  zintro u hu x hx y k
  zapply hf u hu x hx y; zapply e u hu x hx y; zexact k)

def id_fun (P : Fml) : FunC P idF := .lem "id.fun" (by
  zintro u _ x _
  zexists x; zsplit
  · zrfl
  · zintro y k; zexact k)

def id_into (P : Fml) : IntoC P idF P := .lem "id.into" (by
  zintro u _ x hx y k
  zrw ← k using fml%[v] {P}⟨v, u⟩
  zexact hx)

def comp_fun (hf : FunC P f) (hm : IntoC P f Q) (hg : FunC Q g) : FunC P (compF g f) :=
  .lem "comp.fun" (by
  zintro u hu x hx
  zobtain ⟨y, hy, hyu⟩ := hf u hu x hx
  zobtain ⟨z, hz, hzu⟩ := hg u hu y (hm u hu x hx y hy)
  zexists z; zsplit
  · zexists y; zsplit
    · zexact hy
    · zexact hz
  · zintro z' k
    zobtain ⟨y', hy', hz'⟩ := k
    zhave e := hyu y' hy'
    zapply hzu z'
    zrw e using fml%[v] {g}⟨v, z', u⟩
    zexact hz')

def comp_into (hf : IntoC P f Q) (hg : IntoC Q g R) : IntoC P (compF g f) R := .lem "comp.into" (by
  zintro u hu x hx z k
  zobtain ⟨y, hy, hz⟩ := k
  zexact hg u hu y (hf u hu x hx y hy) z hz)

def id_comp (P f : Fml) : FEqC P (compF idF f) f := .lem "id.comp" (by
  zintro u _ x _ y
  zsplit
  · zintro k
    zobtain ⟨y', hy', e⟩ := k
    zrw ← e using fml%[v] {f}⟨x, v, u⟩
    zexact hy'
  · zintro k
    zexists y; zsplit
    · zexact k
    · zrfl)

def comp_id (P f : Fml) : FEqC P (compF f idF) f := .lem "comp.id" (by
  zintro u _ x _ y
  zsplit
  · zintro k
    zobtain ⟨x', e, hy⟩ := k
    zrw e using fml%[v] {f}⟨v, y, u⟩
    zexact hy
  · zintro k
    zexists x; zsplit
    · zrfl
    · zexact k)

def assoc (P h g f : Fml) : FEqC P (compF h (compF g f)) (compF (compF h g) f) :=
  .lem "assoc" (by
  zintro u _ x _ w
  zsplit
  · zintro k
    zobtain ⟨z, ⟨y, hy, hz⟩, hw⟩ := k
    zexists y; zsplit
    · zexact hy
    · zexists z; zsplit
      · zexact hz
      · zexact hw
  · zintro k
    zobtain ⟨y, hy, z, hz, hw⟩ := k
    zexists z; zsplit
    · zexists y; zsplit
      · zexact hy
      · zexact hz
    · zexact hw)

/-- Composition respects equality on the left. -/
def comp_congrL (e : FEqC Q g g') (hf : IntoC P f Q) : FEqC P (compF g f) (compF g' f) :=
  .lem "comp.congrL" (by
  zhave he := e
  zhave hf' := hf
  zintro u hu x hx z
  zsplit
  · zintro k
    zobtain ⟨y, hy, hz⟩ := k
    zexists y; zsplit
    · zexact hy
    · zapply he u hu y (hf' u hu x hx y hy) z; zexact hz
  · zintro k
    zobtain ⟨y, hy, hz⟩ := k
    zexists y; zsplit
    · zexact hy
    · zapply he u hu y (hf' u hu x hx y hy) z; zexact hz)

/-- Composition respects equality on the right. -/
def comp_congrR (g : Fml) (e : FEqC P f f') : FEqC P (compF g f) (compF g f') :=
  .lem "comp.congrR" (by
  zhave he := e
  zintro u hu x hx z
  zsplit
  · zintro k
    zobtain ⟨y, hy, hz⟩ := k
    zexists y; zsplit
    · zapply he u hu x hx y; zexact hy
    · zexact hz
  · zintro k
    zobtain ⟨y, hy, hz⟩ := k
    zexists y; zsplit
    · zapply he u hu x hx y; zexact hy
    · zexact hz)

/-- Membership in a defined set. -/
def in_iff {Γ : List Fml} (hX : Def X) :
    Thm Γ (fml% ∀ u, GUf⟨u⟩ → ∀ s, {X}⟨s, u⟩ → ∀ x, {In X}⟨x, u⟩ ↔ x ∈ s) := .lem "in.iff" (by
  zintro u hu s hs x
  zunfold In
  zobtain ⟨s0, _, h0⟩ := hX u hu
  zsplit
  · zintro k
    zobtain ⟨s', hs', hxs'⟩ := k
    zhave e : fml% s' = s
    · ztrans s0
      · zexact h0 s' hs'
      · zsymm; zexact h0 s hs
    zrw e using fml%[v] x ∈ v
    zexact hxs'
  · zintro k
    zexists s; zsplit
    · zexact hs
    · zexact k)

/-! ### The category -/

/-- An object: a formula `X⟨x, u⟩` that defines exactly one set. -/
structure Obj where
  /-- The formula `X⟨x, u⟩`. -/
  fml : Fml
  /-- A ZFC proof of existence and uniqueness: in each universe `u`, exactly one `x` satisfies
  `X⟨x, u⟩`. -/
  ex : Def fml

/-- A morphism `X → Y`: a formula `f⟨x, y, u⟩` that defines a function from `X` to `Y`. -/
structure Hom (X Y : Obj) where
  /-- The formula `f⟨x, y, u⟩`. -/
  fml : Fml
  /-- A ZFC proof of existence and uniqueness: for each `x ∈ X`, exactly one `y` satisfies
  `f⟨x, y, u⟩`. -/
  ex : Fun X.fml fml
  /-- A ZFC proof that the values are in `Y`. -/
  mem : Into X.fml fml Y.fml

/-- Equality of morphisms: they have the same values on `X`. -/
abbrev EqH {X Y : Obj} (f g : Hom X Y) : Type := FEq X.fml f.fml g.fml

section
variable {X Y Z W : Obj}

def id (X : Obj) : Hom X X := ⟨idF, .delay fun _ => id_fun _, .delay fun _ => id_into _⟩
def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z :=
  ⟨compF g.fml f.fml, .delay fun _ => comp_fun f.ex f.mem g.ex,
    .delay fun _ => comp_into f.mem g.mem⟩

@[zsimp] theorem id_fml (X : Obj) : (id X).fml = idF := rfl
@[zsimp] theorem comp_fml (g : Hom Y Z) (f : Hom X Y) : (comp g f).fml = compF g.fml f.fml := rfl

def EqH.id_comp (f : Hom X Y) : EqH (comp (id Y) f) f := .delay fun _ => Cat.id_comp _ _
def EqH.comp_id (f : Hom X Y) : EqH (comp f (id X)) f := .delay fun _ => Cat.comp_id _ _
def EqH.assoc (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y) :
    EqH (comp h (comp g f)) (comp (comp h g) f) := .delay fun _ => Cat.assoc _ _ _ _
def EqH.comp_congr {g g' : Hom Y Z} {f f' : Hom X Y} (eg : EqH g g') (ef : EqH f f') :
    EqH (comp g f) (comp g' f') :=
  .delay fun _ => FEq.trans (comp_congrL eg f.mem) (comp_congrR _ ef)
end

/-! ### The terminal object `{∅}` -/

/-- The terminal object: `x = {∅}`. -/
def unit : Obj where
  fml := fml%[x, u] One⟨x⟩
  ex := .lem "unit.ex" (by
    zintro u _
    zobtain ⟨o, ho⟩ := oneEx
    zexists o; zsplit
    · zexact ho
    · zintro o' k; zexact oneUniq o' o k ho)

@[zsimp] theorem unit_fml : unit.fml = fml%[x, u] One⟨x⟩ := rfl

/-- The morphism to `{∅}`: `y = ∅`. -/
def bang (X : Obj) : Hom X unit where
  fml := fml%[x, y, u] Emp⟨y⟩
  ex := .lem "bang.fun" (by
    zintro u _ x _
    zobtain ⟨e, he⟩ := empEx
    zexists e; zsplit
    · zexact he
    · zintro e' k; zexact empUniq e' e k he)
  mem := .lem "bang.into" (by
    zintro u _ x _ y hy
    zunfold In
    zobtain ⟨o, ho⟩ := oneEx
    zexists o; zsplit
    · zexact ho
    · zunfold One_def at ho
      zapply ho y; zexact hy)

@[zsimp] theorem bang_fml (X : Obj) : (bang X).fml = fml%[x, y, u] Emp⟨y⟩ := rfl

/-- Every morphism to `{∅}` is `bang`. -/
def bang_uniq {X : Obj} (h : Hom X unit) : EqH h (bang X) := .lem "bang.uniq" (by
  zintro u hu x hx y
  zsplit
  · zintro hy
    zhave m := h.mem u hu x hx y hy
    zunfold In at m
    zobtain ⟨o, ho, hyo⟩ := m
    zunfold One_def at ho
    zexact ho y hyo
  · zintro hy
    zobtain ⟨y', hy', _⟩ := h.ex u hu x hx
    zhave m := h.mem u hu x hx y' hy'
    zunfold In at m
    zobtain ⟨o, ho, hyo⟩ := m
    zunfold One_def at ho
    zhave e := empUniq y y' hy (ho y' hyo)
    zrw ← e using fml%[v] {h.fml}⟨x, v, u⟩
    zexact hy')

end TTinZFC.Cat
