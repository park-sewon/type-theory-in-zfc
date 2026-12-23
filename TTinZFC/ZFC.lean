import TTinZFC.FOL
/-!
# ZFC, and Grothendieck universes

The axioms are formulas; free variables are parameters, read universally.

`zfc_iff` and `sat_fGU` say what the axioms and `fGU` mean in a structure. They are not an
interpretation of the type theory, and nothing else uses them. They let a reader check that the
axioms and `GU` are written correctly.
-/

namespace TTinZFC
open Fml

/-- `at_ φ [i₀,…,iₙ] k`: put `φ`'s first variables at `i₀,…,iₙ`, and shift the others so that
the next one lands on `k`. -/
def pl : List Nat → Nat → Nat → Nat
  | [], k, n => n + k
  | i :: _, _, 0 => i
  | _ :: l, k, n + 1 => pl l k n

abbrev Fml.at_ (φ : Fml) (l : List Nat) (k : Nat) : Fml := φ.ren (pl l k)

/-! ### Valuations -/
section
variable {α : Type _}

def drop (k : Nat) (v : Nat → α) : Nat → α := fun n => v (n + k)

@[simp] theorem cons_zero (a : α) (v) : cons a v 0 = a := rfl
@[simp] theorem cons_succ (a : α) (v) (n) : cons a v (n + 1) = v n := rfl
@[simp] theorem cons_1 (a : α) (v) : cons a v 1 = v 0 := rfl
@[simp] theorem cons_2 (a : α) (v) : cons a v 2 = v 1 := rfl
@[simp] theorem cons_3 (a : α) (v) : cons a v 3 = v 2 := rfl
@[simp] theorem cons_4 (a : α) (v) : cons a v 4 = v 3 := rfl
@[simp] theorem cons_5 (a : α) (v) : cons a v 5 = v 4 := rfl
@[simp] theorem cons_6 (a : α) (v) : cons a v 6 = v 5 := rfl
@[simp] theorem cons_7 (a : α) (v) : cons a v 7 = v 6 := rfl
@[simp] theorem cons_8 (a : α) (v) : cons a v 8 = v 7 := rfl
@[simp] theorem cons_9 (a : α) (v) : cons a v 9 = v 8 := rfl
@[simp] theorem cons_10 (a : α) (v) : cons a v 10 = v 9 := rfl
@[simp] theorem drop_0 (v : Nat → α) : drop 0 v = v := rfl
@[simp] theorem drop_1 (a : α) (v) : drop 1 (cons a v) = v := rfl
@[simp] theorem drop_2 (a : α) (v) : drop 2 (cons a v) = drop 1 v := rfl
@[simp] theorem drop_3 (a : α) (v) : drop 3 (cons a v) = drop 2 v := rfl
@[simp] theorem drop_4 (a : α) (v) : drop 4 (cons a v) = drop 3 v := rfl
@[simp] theorem drop_5 (a : α) (v) : drop 5 (cons a v) = drop 4 v := rfl
@[simp] theorem drop_6 (a : α) (v) : drop 6 (cons a v) = drop 5 v := rfl
@[simp] theorem drop_7 (a : α) (v) : drop 7 (cons a v) = drop 6 v := rfl
@[simp] theorem drop_8 (a : α) (v) : drop 8 (cons a v) = drop 7 v := rfl
@[simp] theorem drop_9 (a : α) (v) : drop 9 (cons a v) = drop 8 v := rfl
@[simp] theorem drop_10 (a : α) (v) : drop 10 (cons a v) = drop 9 v := rfl
@[simp] theorem drop_11 (a : α) (v) : drop 11 (cons a v) = drop 10 v := rfl

/-- The valuation seen by `φ.at_ l k`. -/
def look (v : Nat → α) (k : Nat) : List Nat → Nat → α
  | [] => drop k v
  | i :: l => cons (v i) (look v k l)

@[simp] theorem look_nil (v : Nat → α) (k) : look v k [] = drop k v := rfl
@[simp] theorem look_cons (v : Nat → α) (k i l) : look v k (i :: l) = cons (v i) (look v k l) := rfl

theorem pl_look (v : Nat → α) (k) : ∀ l, (fun n => v (pl l k n)) = look v k l
  | [] => rfl
  | i :: l => by
    funext n
    cases n with
    | zero => rfl
    | succ n => exact congrFun (pl_look v k l) n
end

section
variable {V : Type _} {E : V → V → Prop} {v : Nat → V}

@[simp] theorem sat_at (φ : Fml) (l k) : Sat E v (φ.ren (pl l k)) ↔ Sat E (look v k l) φ := by
  rw [sat_ren, pl_look]
@[simp] theorem sat_mem (i j) : Sat E v (.mem i j) ↔ E (v i) (v j) := Iff.rfl
@[simp] theorem sat_eq (i j) : Sat E v (.eq i j) ↔ v i = v j := Iff.rfl
@[simp] theorem sat_bot : ¬ Sat E v .bot := id
@[simp] theorem sat_and (φ ψ) : Sat E v (.and φ ψ) ↔ Sat E v φ ∧ Sat E v ψ := by
  unfold Fml.and Fml.neg; simp [Sat, Classical.not_imp]
@[simp] theorem sat_or (φ ψ) : Sat E v (.or φ ψ) ↔ Sat E v φ ∨ Sat E v ψ := by
  unfold Fml.or Fml.neg; simp only [Sat]
  exact ⟨fun h => (Classical.em _).imp id h, fun h h' => h.resolve_left h'⟩
@[simp] theorem sat_neg (φ) : Sat E v (.neg φ) ↔ ¬ Sat E v φ := Iff.rfl
@[simp] theorem sat_iff (φ ψ) : Sat E v (.iff φ ψ) ↔ (Sat E v φ ↔ Sat E v ψ) := by
  rw [Fml.iff, sat_and]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
@[simp] theorem sat_ex (φ) : Sat E v (.ex φ) ↔ ∃ x, Sat E (cons x v) φ := by
  unfold Fml.ex Fml.neg; simp [Sat]
@[simp] theorem sat_all (φ) : Sat E v (.all φ) ↔ ∀ x, Sat E (cons x v) φ := Iff.rfl
@[simp] theorem sat_imp (φ ψ) : Sat E v (.imp φ ψ) ↔ (Sat E v φ → Sat E v ψ) := Iff.rfl
end

/-! ### The language of sets -/

/-- `∀ x ∈ i, φ` and `∃ x ∈ i, φ`; `i` is read outside the binder. -/
abbrev ball (i : Nat) (φ : Fml) : Fml := .all (.imp (.mem 0 (i + 1)) φ)
abbrev bex (i : Nat) (φ : Fml) : Fml := .ex (.and (.mem 0 (i + 1)) φ)

/-- `0 = ∅`, `0 = {1,2}`, `0 = ⟨1,2⟩` (Kuratowski), `0 = 1 ∪ {1}`. -/
def fEmp : Fml := .all (.neg (.mem 0 1))
def fUp : Fml := .all (.iff (.mem 0 1) (.or (.eq 0 2) (.eq 0 3)))
def fPair : Fml :=
  .all (.iff (.mem 0 1) (.or (fUp.at_ [0, 2, 2] 0) (fUp.at_ [0, 2, 3] 0)))
def fSuc : Fml := .all (.iff (.mem 0 1) (.or (.mem 0 2) (.eq 0 2)))

/-- The class of sets satisfying `φ(z, params)`, as the graph `0 = {z | φ}`. -/
def setOf (φ : Fml) : Fml := .all (.iff (.mem 0 1) φ)

inductive ZFC : Fml → Prop
  | ext : ZFC (.imp (.all (.iff (.mem 0 1) (.mem 0 2))) (.eq 0 1))
  | pair : ZFC (.ex (.all (.iff (.mem 0 1) (.or (.eq 0 2) (.eq 0 3)))))
  | union : ZFC (.ex (.all (.iff (.mem 0 1) (bex 2 (.mem 1 0)))))
  | power : ZFC (.ex (.all (.iff (.mem 0 1) (ball 0 (.mem 0 3)))))
  | inf : ZFC (.ex (.and (bex 0 (fEmp.at_ [0] 0)) (ball 0 (bex 1 (fSuc.at_ [0, 1] 0)))))
  | found : ZFC (.imp (.ex (.mem 0 1)) (bex 0 (ball 0 (.neg (.mem 0 2)))))
  /-- `{z ∈ a | φ(z, params)}` exists. -/
  | sep (φ : Fml) : ZFC (.ex (.all (.iff (.mem 0 1) (.and (.mem 0 2) (φ.at_ [0] 3)))))
  /-- If `φ(y, x, params)` is functional on `a`, its image exists. -/
  | repl (φ : Fml) : ZFC (.imp
      (ball 0 (.ex (.all (.iff (φ.at_ [0, 2] 4) (.eq 0 1)))))
      (.ex (.all (.iff (.mem 0 1) (bex 2 (φ.at_ [1, 0] 4))))))
  /-- A set of nonempty pairwise disjoint sets has a transversal. -/
  | choice : ZFC (.imp
      (.and (ball 0 (.ex (.mem 0 1)))
        (ball 0 (ball 1 (.imp (.ex (.and (.mem 0 1) (.mem 0 2))) (.eq 0 1)))))
      (.ex (ball 1 (.ex (.all (.iff (.and (.mem 0 2) (.mem 0 3)) (.eq 0 1)))))))

/-- `0` is a Grothendieck universe with an infinite element. -/
def fGU : Fml :=
  .and (ball 0 (ball 0 (.mem 0 2))) <|
  .and (ball 0 (ball 1 (bex 2 (fUp.at_ [0, 1, 2] 0)))) <|
  .and (ball 0 (bex 1 (.all (.iff (.mem 0 1) (ball 0 (.mem 0 3)))))) <|
  .and (bex 0 (.and (bex 0 (fEmp.at_ [0] 0)) (ball 0 (bex 1 (fSuc.at_ [0, 1] 0))))) <|
  -- for `I ∈ U` and a function `F : I → U`, the union of the `F i` is in `U`
  ball 0 (.all (.imp
    (ball 1 (bex 3 (.all (.iff (.ex (.and (fPair.at_ [0, 3, 1] 0) (.mem 0 4))) (.eq 0 1)))))
    (bex 2 (.all (.iff (.mem 0 1)
      (bex 3 (.ex (.and (.ex (.and (fPair.at_ [0, 2, 1] 0) (.mem 0 5))) (.mem 2 0)))))))))

/-! ### The meaning of the axioms and of `fGU`

For the reader only: these theorems check that the formulas say what they should. -/

section
variable {V : Type _} (E : V → V → Prop)

def IsEmp (e : V) := ∀ x, ¬ E x e
def IsUp (p a b : V) := ∀ x, E x p ↔ x = a ∨ x = b
def IsPair (p a b : V) := ∀ x, E x p ↔ IsUp E x a a ∨ IsUp E x a b
def IsSuc (s a : V) := ∀ x, E x s ↔ E x a ∨ x = a
/-- `⟨x,y⟩ ∈ f`. -/
def InG (f x y : V) := ∃ p, IsPair E p x y ∧ E p f

variable {E}
@[simp] theorem sat_fEmp (v) : Sat E v fEmp ↔ IsEmp E (v 0) := by simp [fEmp, IsEmp, Sat]
@[simp] theorem sat_fUp (v) : Sat E v fUp ↔ IsUp E (v 0) (v 1) (v 2) := by simp [fUp, IsUp]
@[simp] theorem sat_fPair (v) : Sat E v fPair ↔ IsPair E (v 0) (v 1) (v 2) := by
  simp [fPair, IsPair]
@[simp] theorem sat_fSuc (v) : Sat E v fSuc ↔ IsSuc E (v 0) (v 1) := by simp [fSuc, IsSuc]

variable (E)
/-- `a` contains `∅` and is closed under successor. -/
def Inductive (w : V) := (∃ e, E e w ∧ IsEmp E e) ∧ ∀ x, E x w → ∃ s, E s w ∧ IsSuc E s x

/-- The meaning of `fGU`. -/
structure GU (u : V) : Prop where
  trans : ∀ x, E x u → ∀ y, E y x → E y u
  up : ∀ a, E a u → ∀ b, E b u → ∃ p, E p u ∧ IsUp E p b a
  pow : ∀ a, E a u → ∃ p, E p u ∧ ∀ z, E z p ↔ ∀ w, E w z → E w a
  inf : ∃ w, E w u ∧ Inductive E w
  sUn : ∀ I, E I u → ∀ F, (∀ i, E i I → ∃ s, E s u ∧ ∀ s', InG E F i s' ↔ s' = s) →
    ∃ y, E y u ∧ ∀ z, E z y ↔ ∃ i, E i I ∧ ∃ s, InG E F i s ∧ E z s

theorem sat_fGU (v) : Sat E v fGU ↔ GU E (v 0) := by
  simp only [fGU, sat_and, sat_all, sat_imp, sat_ex, sat_mem, sat_iff, sat_eq, sat_at, look_nil,
    look_cons, cons_zero, cons_succ, sat_fEmp, sat_fUp, sat_fSuc, sat_fPair]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- The meaning of `ZFC` in a structure, with schemas read over definable classes. -/
structure ZF' : Prop where
  ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  pair : ∀ a b, ∃ p, ∀ z, E z p ↔ z = a ∨ z = b
  union : ∀ a, ∃ p, ∀ z, E z p ↔ ∃ w, E w a ∧ E z w
  power : ∀ a, ∃ p, ∀ z, E z p ↔ ∀ w, E w z → E w a
  inf : ∃ w, Inductive E w
  found : ∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a
  sep : ∀ φ v a, ∃ p, ∀ z, E z p ↔ E z a ∧ Sat E (cons z v) φ
  repl : ∀ φ v a, (∀ x, E x a → ∃ y, ∀ y', Sat E (cons y' (cons x v)) φ ↔ y' = y) →
    ∃ p, ∀ z, E z p ↔ ∃ x, E x a ∧ Sat E (cons z (cons x v)) φ
  choice : ∀ a, (∀ x, E x a → ∃ y, E y x) →
    (∀ x, E x a → ∀ y, E y a → ∀ z, E z y → E z x → y = x) →
    ∃ c, ∀ x, E x a → ∃ y, ∀ z, (E z x ∧ E z c) ↔ z = y

theorem zfc_iff [Nonempty V] : Models E ZFC ↔ ZF' E := by
  constructor
  · intro M
    exact {
      ext := fun x y h => by simpa using M _ .ext (cons x (cons y fun _ => x)) (by simpa using h)
      pair := fun a b => by simpa using M _ .pair (cons a (cons b fun _ => a))
      union := fun a => by simpa using M _ .union (cons a fun _ => a)
      power := fun a => by simpa using M _ .power (cons a fun _ => a)
      inf := by
        obtain ⟨a⟩ := ‹Nonempty V›
        simpa [Inductive] using M _ .inf fun _ => a
      found := fun a h => by simpa using M _ .found (cons a fun _ => a) (by simpa using h)
      sep := fun φ v a => by simpa using M _ (.sep φ) (cons a v)
      repl := fun φ v a h => by simpa using M _ (.repl φ) (cons a v) (by simpa using h)
      choice := fun a h h' => by
        simpa using M _ .choice (cons a fun _ => a) (by simpa using ⟨h, h'⟩) }
  · intro Z φ h v
    cases h with
    | ext => simpa using Z.ext (v 0) (v 1)
    | pair => simpa using Z.pair (v 0) (v 1)
    | union => simpa using Z.union (v 0)
    | power => simpa using Z.power (v 0)
    | inf => simpa [Inductive] using Z.inf
    | found => simpa using Z.found (v 0)
    | sep φ => simpa using Z.sep φ (drop 1 v) (v 0)
    | repl φ => simpa using Z.repl φ (drop 1 v) (v 0)
    | choice => simpa using Z.choice (v 0)
end
end TTinZFC
