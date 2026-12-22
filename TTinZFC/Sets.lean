import TTinZFC.ZFC
/-!
# The set constructions, inside an arbitrary model of ZFC

`mk P` is the set `{z | P z}` when that is a set. Each construction is `mk` of a class; that the
class is a set is proved where definability is available.
-/

namespace TTinZFC
open Fml Classical

variable {V : Type _} [Nonempty V] (E : V → V → Prop)

noncomputable def mk (P : V → Prop) : V := epsilon fun y => ∀ z, E z y ↔ P z

/-- `P` is (the class of members of) a set. -/
def IsSet (P : V → Prop) : Prop := ∃ y, ∀ z, E z y ↔ P z

theorem mem_mk {E : V → V → Prop} {P : V → Prop} (h : IsSet E P) (z) : E z (mk E P) ↔ P z :=
  epsilon_spec h z

def Inh (a : V) := ∃ w, E w a

def PiP (a : V) (F : V → V) (f : V) : Prop :=
  (∀ z, E z f → ∃ x, E x a ∧ ∃ y, E y (F x) ∧ IsPair E z x y) ∧
    ∀ x, E x a → ∃ y, ∀ y', InG E f x y' ↔ y' = y
def SigP (a : V) (F : V → V) (z : V) : Prop := ∃ x, E x a ∧ ∃ y, E y (F x) ∧ IsPair E z x y
def LamP (a : V) (F : V → V) (z : V) : Prop := ∃ x, E x a ∧ IsPair E z x (F x)
def AppP (f a z : V) : Prop := ∃ y, InG E f a y ∧ E z y
def PairP (a b z : V) : Prop := IsUp E z a a ∨ IsUp E z a b
def FstP (p z : V) : Prop := ∃ x y, IsPair E p x y ∧ E z x
def SndP (p z : V) : Prop := ∃ x y, IsPair E p x y ∧ E z y
def IteP (c t e z : V) : Prop := (Inh E c ∧ E z t) ∨ (¬ Inh E c ∧ E z e)
def IdP (a b z : V) : Prop := IsEmp E z ∧ a = b
def AllP (a : V) (F : V → V) (z : V) : Prop := IsEmp E z ∧ ∀ x, E x a → Inh E (F x)
def TwoP (z : V) : Prop := ∀ w, E w z → IsEmp E w

/-- `F` is definable with parameters. -/
def DefF (F : V → V) : Prop := ∃ φ v, ∀ x y, Sat E (cons y (cons x v)) φ ↔ y = F x

/-- A class of sets closed enough to bound the constructions: all sets, or a universe. -/
structure Clo (K : V → Prop) : Prop where
  sub : ∀ a, K a → ∀ x, (∀ z, E z x → E z a) → K x
  up : ∀ a b, K a → K b → ∃ p, K p ∧ E a p ∧ E b p ∧ ∀ z, E z p → K z
  pow : ∀ a, K a → ∃ p, K p ∧ ∀ z, E z p ↔ ∀ w, E w z → E w a
  inf : ∃ w, K w ∧ Inductive E w
  fam : ∀ a F, DefF E F → K a → (∀ x, E x a → K (F x)) → ∃ b, K b ∧ ∀ x, E x a → ∀ y, E y (F x) → E y b

variable {E} (Z : ZF' E)
include Z

theorem isSet_of {P : V → Prop} (s : V) (hs : ∀ z, P z → E z s) (φ v)
    (h : ∀ z, Sat E (cons z v) φ ↔ P z) : IsSet E P := by
  obtain ⟨p, hp⟩ := Z.sep φ v s
  exact ⟨p, fun z => by rw [hp, h]; exact ⟨And.right, fun h => ⟨hs z h, h⟩⟩⟩

theorem emp_isSet : IsSet E fun _ => False := by
  obtain ⟨a⟩ := ‹Nonempty V›
  exact isSet_of Z a (fun _ h => h.elim) .bot (fun _ => a) fun _ => Iff.rfl

omit Z in
variable (E) in
noncomputable def emp : V := mk E fun _ => False

theorem not_mem_emp (z) : ¬ E z (emp E) := (mem_mk (emp_isSet Z) z).1
theorem emp_isEmp : IsEmp E (emp E) := not_mem_emp Z
theorem isEmp_iff {e} : IsEmp E e ↔ e = emp E :=
  ⟨fun h => Z.ext _ _ fun z => ⟨fun h' => (h z h').elim, fun h' => (not_mem_emp Z z h').elim⟩,
    fun h => h ▸ emp_isEmp Z⟩

theorem up_isSet (a b) : IsSet E fun z => z = a ∨ z = b := Z.pair a b

theorem pair_isSet (a b) : IsSet E (PairP E a b) := by
  obtain ⟨p, hp⟩ := Z.pair a a
  obtain ⟨q, hq⟩ := Z.pair a b
  obtain ⟨r, hr⟩ := Z.pair p q
  refine ⟨r, fun z => ?_⟩
  rw [hr]
  have : ∀ {c d s}, (∀ z, E z s ↔ z = c ∨ z = d) → (z = s ↔ IsUp E z c d) := fun h =>
    ⟨fun e => e ▸ h, fun h' => Z.ext _ _ fun w => (h' w).trans (h w).symm⟩
  rw [this hp, this hq]; rfl

omit Z in
variable (E) in
noncomputable def Pr (a b : V) : V := mk E (PairP E a b)

theorem isPair_iff {p a b} : IsPair E p a b ↔ p = Pr E a b :=
  ⟨fun h => Z.ext _ _ fun z => (h z).trans (mem_mk (pair_isSet Z a b) z).symm,
    fun h => h ▸ mem_mk (pair_isSet Z a b)⟩

omit [Nonempty V] in
theorem isUp_inj {s a b c d} (h : IsUp E s a b) (h' : IsUp E s c d) (e : a = c) : b = d := by
  subst e
  have h1 := (h' b).1 ((h b).2 (.inr rfl))
  have h2 := (h d).1 ((h' d).2 (.inr rfl))
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · rw [h1, h2]
    · exact h2.symm
  · exact h1

theorem isPair_inj {p a b c d} (h : IsPair E p a b) (h' : IsPair E p c d) : a = c ∧ b = d := by
  obtain ⟨s, hs⟩ := Z.pair a a
  obtain ⟨t, ht⟩ := Z.pair a b
  obtain ⟨t', ht'⟩ := Z.pair c d
  have ac : a = c := by
    rcases (h' s).1 ((h s).2 (.inl hs)) with k | k
    · exact ((hs c).1 ((k c).2 (.inl rfl))).elim Eq.symm Eq.symm
    · exact ((hs c).1 ((k c).2 (.inl rfl))).elim Eq.symm Eq.symm
  refine ⟨ac, ?_⟩
  subst ac
  rcases (h' t).1 ((h t).2 (.inr ht)) with k | k
  · -- `b = a`, so every member of `p` is `{a}`
    have hb : b = a := ((k b).1 ((ht b).2 (.inr rfl))).elim id id
    rcases (h t').1 ((h' t').2 (.inr ht')) with k' | k'
    · exact hb.trans (((k' d).1 ((ht' d).2 (.inr rfl))).elim Eq.symm Eq.symm)
    · exact isUp_inj Z k' ht' rfl
  · exact isUp_inj Z ht k rfl

theorem Pr_inj {a b c d} (h : Pr E a b = Pr E c d) : a = c ∧ b = d :=
  isPair_inj Z ((isPair_iff Z).2 rfl) ((isPair_iff Z).2 h)

theorem inG_iff {f x y} : InG E f x y ↔ E (Pr E x y) f := by
  simp only [InG, isPair_iff Z, exists_eq_left]

/-! ### Bounds -/

theorem clo_all : Clo E fun _ : V => True where
  sub := fun _ _ _ _ => trivial
  up := fun a b _ _ => by
    obtain ⟨p, hp⟩ := Z.pair a b
    exact ⟨p, trivial, (hp a).2 (.inl rfl), (hp b).2 (.inr rfl), fun _ _ => trivial⟩
  pow := fun a _ => by
    obtain ⟨p, hp⟩ := Z.power a
    exact ⟨p, trivial, hp⟩
  inf := Z.inf.imp fun _ h => ⟨trivial, h⟩
  fam := fun a F ⟨φ, v, h⟩ _ _ => by
    obtain ⟨i, hi⟩ := Z.repl φ v a fun x _ => ⟨F x, fun y => h x y⟩
    obtain ⟨b, hb⟩ := Z.union i
    exact ⟨b, trivial, fun x hx y hy => (hb y).2 ⟨F x, (hi _).2 ⟨x, hx, (h _ _).2 rfl⟩, hy⟩⟩

theorem lam_isSet (a : V) (F : V → V) (hF : DefF E F) : IsSet E (LamP E a F) := by
  obtain ⟨φ, v, h⟩ := hF
  obtain ⟨p, hp⟩ := Z.repl (.ex (.and (φ.at_ [0, 2] 3) (fPair.at_ [1, 2, 0] 0))) v a fun x _ =>
    ⟨Pr E x (F x), fun y => by simp [h, isPair_iff Z]⟩
  exact ⟨p, fun z => by rw [hp]; simp [h, LamP]⟩

theorem clo_univ {u : V} (U : GU E u) : Clo E fun x => E x u where
  sub := fun a ha x hx => by
    obtain ⟨p, hp, h⟩ := U.pow a ha
    exact U.trans p hp x ((h x).2 hx)
  up := fun a b ha hb => by
    obtain ⟨p, hp, h⟩ := U.up a ha b hb
    exact ⟨p, hp, (h a).2 (.inr rfl), (h b).2 (.inl rfl), fun z hz => U.trans p hp z hz⟩
  pow := U.pow
  inf := U.inf
  fam := fun a F hF ha hK => by
    have L := mem_mk (lam_isSet Z a F hF)
    have key : ∀ i, E i a → ∀ s, InG E (mk E (LamP E a F)) i s ↔ s = F i := fun i hi s => by
      rw [inG_iff Z, L]
      constructor
      · rintro ⟨x, _, h⟩
        have := Pr_inj Z ((isPair_iff Z).1 h)
        rw [this.1]; exact this.2
      · rintro rfl; exact ⟨i, hi, (isPair_iff Z).2 rfl⟩
    obtain ⟨y, hy, h⟩ := U.sUn a ha (mk E (LamP E a F)) fun i hi => ⟨F i, hK i hi, key i hi⟩
    exact ⟨y, hy, fun x hx z hz => (h z).2 ⟨x, hx, F x, (key x hx _).2 rfl, hz⟩⟩

variable {K : V → Prop} (C : Clo E K)
include C

theorem bd_union {a b} (ha : K a) (hb : K b) : ∃ s, K s ∧ ∀ z, (E z a ∨ E z b) → E z s := by
  obtain ⟨p, hp, h1, h2, h3⟩ := C.up a b ha hb
  obtain ⟨s, hs, h⟩ := C.fam p (fun x => x) ⟨.eq 0 1, fun _ => a, fun _ _ => Iff.rfl⟩ hp h3
  exact ⟨s, hs, fun z hz => hz.elim (h a h1 z) (h b h2 z)⟩

theorem bd_pairs {a b} (ha : K a) (hb : K b) :
    ∃ s, K s ∧ ∀ x, E x a → ∀ y, E y b → ∀ p, IsPair E p x y → E p s := by
  obtain ⟨c, hc, h⟩ := bd_union Z C ha hb
  obtain ⟨d, hd, h'⟩ := C.pow c hc
  obtain ⟨s, hs, h''⟩ := C.pow d hd
  refine ⟨s, hs, fun x hx y hy p hp => (h'' _).2 fun q hq => (h' _).2 fun w hw => h _ ?_⟩
  rcases (hp q).1 hq with k | k <;> rcases (k w).1 hw with rfl | rfl
  · exact .inl hx
  · exact .inl hx
  · exact .inl hx
  · exact .inr hy

variable {a : V} {F : V → V} (hF : DefF E F) (ha : K a) (hK : ∀ x, E x a → K (F x))
include hF ha hK

theorem bd_sig : ∃ s, K s ∧ ∀ z, SigP E a F z → E z s := by
  obtain ⟨b, hb, h⟩ := C.fam a F hF ha hK
  obtain ⟨s, hs, h'⟩ := bd_pairs Z C ha hb
  exact ⟨s, hs, fun z ⟨x, hx, y, hy, hz⟩ => h' x hx y (h x hx y hy) z hz⟩

theorem bd_pi : ∃ s, K s ∧ ∀ f, PiP E a F f → E f s := by
  obtain ⟨s, hs, h⟩ := bd_sig Z C hF ha hK
  obtain ⟨p, hp, h'⟩ := C.pow s hs
  exact ⟨p, hp, fun f hf => (h' f).2 fun z hz => h z (hf.1 z hz)⟩

end TTinZFC
