import TTinZFC.Lib
/-!
# The category of sets, explicitly in ZFC

Everything is relative to a parameter `u`, under the hypothesis `GU(u)`: a theorem about the
category is a ZFC theorem `∀u. GU(u) → …`.

* An object is a formula `X⟨x, u⟩` with a theorem that it defines exactly one set. So the objects
  are the ZFC-definable sets. `x ∈ X` is `In X`: `∃s. X⟨s, u⟩ ∧ x ∈ s`.
* A morphism `X → Y` is a formula `f⟨x, y, u⟩`, with theorems `∀x ∈ X. ∃!y. f⟨x, y⟩` and
  `∀x ∈ X. ∀y. f⟨x, y⟩ → y ∈ Y`.
* Two morphisms are equal (`EqH`) if there is a theorem that they have the same values on `X`.
  The laws of a category hold up to this ZFC-provable equality.

There are no quotients: an object, a morphism and an equality are data, computed from the
formulas, together with their proofs.
-/

namespace TTinZFC.Cat
open Fml Tac Lib

/-- `x ∈ X`, for the set defined by `X⟨s, u⟩`. -/
def In (X : Fml) : Fml := fml%[x, u] ∃ s, {X}⟨s, u⟩ ∧ x ∈ s

/-- An object: a formula `X⟨x, u⟩` that defines exactly one set. -/
structure Obj where
  fml : Fml
  ex : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∃! x, {fml}⟨x, u⟩)

/-- A morphism `X → Y`: a formula `f⟨x, y, u⟩` that defines a function from `X` to `Y`. -/
structure Hom (X Y : Obj) where
  fml : Fml
  ex : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X.fml}⟨x, u⟩ → ∃! y, {fml}⟨x, y, u⟩)
  mem : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X.fml}⟨x, u⟩ → ∀ y, {fml}⟨x, y, u⟩ →
    {In Y.fml}⟨y, u⟩)

/-- Equality of morphisms: they have the same values on `X`. -/
abbrev EqH {X Y : Obj} (f g : Hom X Y) : Type :=
  Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ x, {In X.fml}⟨x, u⟩ → ∀ y, {f.fml}⟨x, y, u⟩ ↔ {g.fml}⟨x, y, u⟩)

variable {X Y Z W : Obj}

/-! ### Identity and composition -/

/-- The identity: `y = x`. -/
def id (X : Obj) : Hom X X where
  fml := fml%[x, y, u] y = x
  ex := .lem "id.ex" (by
    zintro u _ x _
    zexists x; zsplit
    · zrfl
    · zintro y h; zexact h)
  mem := .lem "id.mem" (by
    zintro u _ x hx y h
    zrw ← h using fml%[v] {In X.fml}⟨v, u⟩
    zexact hx)

/-- The composite `g ∘ f`: `∃y. f⟨x, y⟩ ∧ g⟨y, z⟩`. -/
def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  fml := fml%[x, z, u] ∃ y, {f.fml}⟨x, y, u⟩ ∧ {g.fml}⟨y, z, u⟩
  ex := .lem "comp.ex" (by
    zintro u hu x hx
    zobtain ⟨y, hy, hyu⟩ := f.ex u hu x hx
    zobtain ⟨z, hz, hzu⟩ := g.ex u hu y (f.mem u hu x hx y hy)
    zexists z; zsplit
    · zexists y; zsplit
      · zexact hy
      · zexact hz
    · zintro z' h
      zobtain ⟨y', hy', hz'⟩ := h
      zhave e := hyu y' hy'
      zapply hzu z'
      zrw e using fml%[v] {g.fml}⟨v, z', u⟩
      zexact hz')
  mem := .lem "comp.mem" (by
    zintro u hu x hx z h
    zobtain ⟨y, hy, hz⟩ := h
    zexact g.mem u hu y (f.mem u hu x hx y hy) z hz)

@[zsimp] theorem id_fml (X : Obj) : (id X).fml = fml%[x, y, u] y = x := rfl
@[zsimp] theorem comp_fml (g : Hom Y Z) (f : Hom X Y) :
    (comp g f).fml = fml%[x, z, u] ∃ y, {f.fml}⟨x, y, u⟩ ∧ {g.fml}⟨y, z, u⟩ := rfl

/-! ### Equality of morphisms -/

namespace EqH
variable {f g h : Hom X Y}

def refl (f : Hom X Y) : EqH f f := by
  zintro u _ x _ y
  zsplit <;> (zintro k; zexact k)

def symm (e : EqH f g) : EqH g f := by
  zintro u hu x hx y
  zsplit
  · zintro k; zapply e u hu x hx y; zexact k
  · zintro k; zapply e u hu x hx y; zexact k

def trans (e : EqH f g) (e' : EqH g h) : EqH f h := by
  zintro u hu x hx y
  zsplit
  · zintro k; zapply e' u hu x hx y; zapply e u hu x hx y; zexact k
  · zintro k; zapply e u hu x hx y; zapply e' u hu x hx y; zexact k
end EqH

/-- Composition respects equality. -/
def comp_congr {g g' : Hom Y Z} {f f' : Hom X Y} (eg : EqH g g') (ef : EqH f f') :
    EqH (comp g f) (comp g' f') := by
  zintro u hu x hx z
  zsplit
  · zintro k
    zobtain ⟨y, hy, hz⟩ := k
    zexists y; zsplit
    · zapply ef u hu x hx y; zexact hy
    · zapply eg u hu y (f.mem u hu x hx y hy) z; zexact hz
  · zintro k
    zobtain ⟨y, hy, hz⟩ := k
    zexists y; zsplit
    · zapply ef u hu x hx y; zexact hy
    · zapply eg u hu y (f'.mem u hu x hx y hy) z; zexact hz

/-! ### The laws -/

def id_comp (f : Hom X Y) : EqH (comp (id Y) f) f := by
  zintro u _ x _ y
  zsplit
  · zintro k
    zobtain ⟨y', hy', e⟩ := k
    zrw ← e using fml%[v] {f.fml}⟨x, v, u⟩
    zexact hy'
  · zintro k
    zexists y; zsplit
    · zexact k
    · zrfl

def comp_id (f : Hom X Y) : EqH (comp f (id X)) f := by
  zintro u _ x _ y
  zsplit
  · zintro k
    zobtain ⟨x', e, hy⟩ := k
    zrw e using fml%[v] {f.fml}⟨v, y, u⟩
    zexact hy
  · zintro k
    zexists x; zsplit
    · zrfl
    · zexact k

def assoc (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y) :
    EqH (comp h (comp g f)) (comp (comp h g) f) := by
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
    · zexact hw

/-! ### The terminal object `{∅}` -/

/-- The terminal object: `x = {∅}`. -/
def unit : Obj where
  fml := fml%[x, u] One⟨x⟩
  ex := .lem "unit.ex" (by
    zintro u _
    zobtain ⟨o, ho⟩ := oneEx
    zexists o; zsplit
    · zexact ho
    · zintro o' h; zexact oneUniq o' o h ho)

@[zsimp] theorem unit_fml : unit.fml = fml%[x, u] One⟨x⟩ := rfl

/-- The morphism to `{∅}`: `y = ∅`. -/
def bang (X : Obj) : Hom X unit where
  fml := fml%[x, y, u] Emp⟨y⟩
  ex := .lem "bang.ex" (by
    zintro u _ x _
    zobtain ⟨e, he⟩ := empEx
    zexists e; zsplit
    · zexact he
    · zintro e' h; zexact empUniq e' e h he)
  mem := .lem "bang.mem" (by
    zintro u _ x _ y hy
    zunfold In
    zobtain ⟨o, ho⟩ := oneEx
    zexists o; zsplit
    · zexact ho
    · zunfold One_def at ho
      zapply ho y; zexact hy)

@[zsimp] theorem bang_fml (X : Obj) : (bang X).fml = fml%[x, y, u] Emp⟨y⟩ := rfl

/-- Every morphism to `{∅}` is `bang`. -/
def bang_uniq (h : Hom X unit) : EqH h (bang X) := by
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
    zexact hy'

end TTinZFC.Cat
