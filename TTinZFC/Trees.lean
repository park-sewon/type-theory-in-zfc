import TTinZFC.Sets
/-!
# Well-founded trees in a model of ZFC

A path is a set of pairs `⟨n, y⟩`, with `n` a natural number. A tree is a set of paths:
`sup a f` has the path `{⟨1, a⟩}`, and for each path `p` of `f b` the path `b :: p`, which is
`{⟨0, b⟩} ∪ {⟨n+1, y⟩ | ⟨n, y⟩ ∈ p}`. So all trees lie in `P (P (ω × M))`, which bounds `W`
without ordinals. `W` is the least set closed under `sup`.
-/

namespace TTinZFC
open Classical

section
variable {V : Type _} (E : V → V → Prop)

def LabP (a z : V) : Prop := ∃ e m, IsEmp E e ∧ IsSuc E m e ∧ IsPair E z m a
def ConsP (b p z : V) : Prop :=
  (∃ e, IsEmp E e ∧ IsPair E z e b) ∨ ∃ n y m, InG E p n y ∧ IsSuc E m n ∧ IsPair E z m y
def SupP (a f q : V) : Prop :=
  (∀ z, E z q ↔ LabP E a z) ∨ ∃ b t p, InG E f b t ∧ E p t ∧ ∀ z, E z q ↔ ConsP E b p z
def IsSup (s a f : V) : Prop := ∀ q, E q s ↔ SupP E a f q
/-- `f` is a function from `d` to `X`. -/
def FnP (d X f : V) : Prop := PiP E d (fun _ => X) f
/-- `X` is closed under `sup`. -/
def ClP (A : V) (B : V → V) (X : V) : Prop :=
  ∀ a, E a A → ∀ f, FnP E (B a) X f → ∃ s, IsSup E s a f ∧ E s X
def WP (A : V) (B : V → V) (w : V) : Prop := ∀ X, ClP E A B X → E w X

/-- `h` is a function on `d`. -/
def FunP (d h : V) : Prop :=
  (∀ z, E z h → ∃ b, E b d ∧ ∃ v, IsPair E z b v) ∧ ∀ b, E b d → ∃ v, ∀ v', InG E h b v' ↔ v' = v
/-- `g` is a set of correct values of the recursion with step `F`. -/
def AttP (A : V) (B : V → V) (W : V) (F : V → V → V → V) (g : V) : Prop :=
  ∀ w y, InG E g w y → ∃ a f h, E a A ∧ (FnP E (B a) W f ∧ FunP E (B a) h) ∧ IsSup E w a f ∧
    (∀ b v, InG E h b v → ∃ t, InG E f b t ∧ InG E g t v) ∧ y = F a f h
/-- The recursion has value `y` at `w`. -/
def ValP (A : V) (B : V → V) (W : V) (F : V → V → V → V) (w y : V) : Prop :=
  ∃ g, AttP E A B W F g ∧ InG E g w y
def RecP (A : V) (B : V → V) (W : V) (F : V → V → V → V) (w z : V) : Prop :=
  ∃ y, ValP E A B W F w y ∧ E z y
end

variable {V : Type _} [Nonempty V] {E : V → V → Prop} (Z : ZF' E)
include Z

/-! ### Successor -/

theorem suc_ex (a : V) : ∃ s, IsSuc E s a := by
  obtain ⟨p, hp⟩ := Z.pair a a
  obtain ⟨q, hq⟩ := Z.pair a p
  obtain ⟨s, hs⟩ := Z.union q
  refine ⟨s, fun x => (hs x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, hx⟩
    rcases (hq w).1 hw with rfl | rfl
    · exact .inl hx
    · exact .inr (((hp x).1 hx).elim id id)
  · rintro (h | rfl)
    · exact ⟨a, (hq a).2 (.inl rfl), h⟩
    · exact ⟨p, (hq p).2 (.inr rfl), (hp x).2 (.inl rfl)⟩

omit [Nonempty V] in
theorem suc_inj {m a b : V} (h : IsSuc E m a) (h' : IsSuc E m b) : a = b := by
  refine byContradiction fun ne => ?_
  have ab : E a b := ((h' a).1 ((h a).2 (.inr rfl))).resolve_right ne
  have ba : E b a := ((h b).1 ((h' b).2 (.inr rfl))).resolve_right (Ne.symm ne)
  obtain ⟨p, hp⟩ := Z.pair a b
  obtain ⟨x, hx, k⟩ := Z.found p ⟨a, (hp a).2 (.inl rfl)⟩
  rcases (hp x).1 hx with rfl | rfl
  · exact k b ba ((hp b).2 (.inr rfl))
  · exact k a ab ((hp a).2 (.inl rfl))

omit [Nonempty V] Z in
theorem suc_ne {m a : V} (h : IsSuc E m a) : ¬ IsEmp E m := fun k => k a ((h a).2 (.inr rfl))

omit [Nonempty V] in
theorem suc_uniq {m m' a : V} (h : IsSuc E m a) (h' : IsSuc E m' a) : m = m' :=
  Z.ext _ _ fun x => (h x).trans (h' x).symm

theorem inG_pair {f x y p : V} (h : IsPair E p x y) : InG E f x y ↔ E p f := by
  rw [inG_iff Z, (isPair_iff Z).1 h]

theorem pair_ex (x y : V) : ∃ p, IsPair E p x y := ⟨_, (isPair_iff Z).2 rfl⟩

/-! ### Paths and trees are determined by their parts -/

/-- `p` consists of pairs. -/
def Rel (E : V → V → Prop) (p : V) : Prop := ∀ z, E z p → ∃ n y, IsPair E z n y

theorem cons_sub {b p b' p' : V} (hp : Rel E p)
    (h : ∀ z, ConsP E b p z → ConsP E b' p' z) : b = b' ∧ ∀ z, E z p → E z p' := by
  constructor
  · obtain ⟨z, hz⟩ := pair_ex Z (emp E) b
    rcases h z (.inl ⟨_, emp_isEmp Z, hz⟩) with ⟨e, _, k⟩ | ⟨n, y, m, _, hm, k⟩
    · exact (isPair_inj Z hz k).2
    · exact (suc_ne hm ((isPair_inj Z hz k).1 ▸ emp_isEmp Z)).elim
  · intro z hz
    obtain ⟨n, y, hn⟩ := hp z hz
    obtain ⟨m, hm⟩ := suc_ex Z n
    obtain ⟨w, hw⟩ := pair_ex Z m y
    rcases h w (.inr ⟨n, y, m, (inG_pair Z hn).2 hz, hm, hw⟩) with ⟨e, he, k⟩ | ⟨n', y', m', h1, h2, k⟩
    · exact (suc_ne hm ((isPair_inj Z hw k).1 ▸ he)).elim
    · obtain ⟨rfl, rfl⟩ := isPair_inj Z hw k
      cases suc_inj Z hm h2
      exact (inG_pair Z hn).1 h1

theorem lab_ne_cons {a b p : V} (h : ∀ z, LabP E a z ↔ ConsP E b p z) : False := by
  obtain ⟨z, hz⟩ := pair_ex Z (emp E) b
  obtain ⟨e, m, _, hm, k⟩ := (h z).2 (.inl ⟨_, emp_isEmp Z, hz⟩)
  exact suc_ne hm ((isPair_inj Z hz k).1 ▸ emp_isEmp Z)

theorem lab_inj {a a' : V} (h : ∀ z, LabP E a z → LabP E a' z) : a = a' := by
  obtain ⟨m, hm⟩ := suc_ex Z (emp E)
  obtain ⟨z, hz⟩ := pair_ex Z m a
  obtain ⟨_, _, _, _, k⟩ := h z ⟨_, m, emp_isEmp Z, hm, hz⟩
  exact (isPair_inj Z hz k).2

/-! ### `sup a f` is a set -/

theorem bd_graph (g : V) : ∃ s, ∀ x y, InG E g x y → E x s ∧ E y s := by
  obtain ⟨r, hr⟩ := Z.union g
  obtain ⟨s, hs⟩ := Z.union r
  refine ⟨s, fun x y ⟨p, hp, hg⟩ => ?_⟩
  obtain ⟨q, hq⟩ := Z.pair x y
  have := (hr q).2 ⟨p, hg, (hp q).2 (.inr hq)⟩
  exact ⟨(hs x).2 ⟨q, this, (hq x).2 (.inl rfl)⟩, (hs y).2 ⟨q, this, (hq y).2 (.inr rfl)⟩⟩

def fLab : Fml := .ex (.ex (.and (fEmp.at_ [1] 0) (.and (fSuc.at_ [0, 1] 0) (fPair.at_ [2, 0, 3] 0))))
/-- `⟨x,y⟩ ∈ f`. -/
def fInG (f x y : Nat) : Fml := .ex (.and (fPair.at_ [0, x + 1, y + 1] 0) (.mem 0 (f + 1)))
def fCons : Fml := .or (.ex (.and (fEmp.at_ [0] 0) (fPair.at_ [1, 0, 2] 0)))
  (.ex (.ex (.ex (.and (fInG 5 2 1) (.and (fSuc.at_ [0, 2] 0) (fPair.at_ [3, 0, 1] 0))))))
def fSupP : Fml := .or (.all (.iff (.mem 0 1) (fLab.at_ [0, 2] 0)))
  (.ex (.ex (.ex (.and (fInG 5 2 1) (.and (.mem 0 1) (.all (.iff (.mem 0 4) (fCons.at_ [0, 3, 1] 0))))))))
def fSup : Fml := .all (.iff (.mem 0 1) (fSupP.at_ [0, 2, 3] 0))

omit [Nonempty V] Z in
@[simp] theorem sat_fInG (f x y) (w : Nat → V) :
    Sat E w (fInG f x y) ↔ InG E (w f) (w x) (w y) := by simp [fInG, InG]
omit [Nonempty V] Z in
@[simp] theorem sat_fLab (w : Nat → V) : Sat E w fLab ↔ LabP E (w 1) (w 0) := by simp [fLab, LabP]
omit [Nonempty V] Z in
@[simp] theorem sat_fCons (w : Nat → V) : Sat E w fCons ↔ ConsP E (w 1) (w 2) (w 0) := by
  simp [fCons, ConsP]
omit [Nonempty V] Z in
@[simp] theorem sat_fSupP (w : Nat → V) : Sat E w fSupP ↔ SupP E (w 1) (w 2) (w 0) := by
  simp [fSupP, SupP]
omit [Nonempty V] Z in
@[simp] theorem sat_fSup (w : Nat → V) : Sat E w fSup ↔ IsSup E (w 0) (w 1) (w 2) := by
  simp [fSup, IsSup]

theorem sup_isSet (a f : V) : IsSet E (SupP E a f) := by
  have C := clo_all Z
  have T := fun a b => bd_union Z C (a := a) (b := b) trivial trivial
  -- `s₁`: the `b` and `f b`; `s₂`: the entries of the paths; `s₃`: their successors are subsets
  obtain ⟨s1, h1⟩ := bd_graph Z f
  obtain ⟨r, hr⟩ := Z.union s1
  obtain ⟨g, hg⟩ := Z.union r
  obtain ⟨s2, h2⟩ := bd_graph Z g
  obtain ⟨u2, hu⟩ := Z.union s2
  obtain ⟨e, he⟩ := Z.pair (emp E) (emp E)
  obtain ⟨s3', _, h3'⟩ := T s2 u2
  obtain ⟨s3, _, h3⟩ := T s3' e
  obtain ⟨l, hl⟩ := Z.power s3
  obtain ⟨c, hc⟩ := Z.pair a a
  obtain ⟨m', _, hm'⟩ := T s1 s2
  obtain ⟨m, _, hm⟩ := T m' c
  obtain ⟨R, _, hR⟩ := bd_pairs Z C (a := l) (b := m) trivial trivial
  obtain ⟨Q, hQ⟩ := Z.power R
  have he : E (emp E) s3 := h3 _ (.inr ((he _).2 (.inl rfl)))
  refine isSet_of Z Q (fun q hq => (hQ q).2 fun z hz => ?_) fSupP (cons a (cons f fun _ => a))
    fun q => by simp
  rcases hq with hq | ⟨b, t, p, hf, hp, hq⟩
  · obtain ⟨e', n, h, hn, hz⟩ := (hq z).1 hz
    refine hR n ((hl n).2 fun x hx => ?_) a (hm _ (.inr ((hc a).2 (.inl rfl)))) z hz
    exact ((hn x).1 hx).elim (fun k => (h x k).elim) fun k => by rw [k, (isEmp_iff Z).1 h]; exact he
  · rcases (hq z).1 hz with ⟨e', h, hz⟩ | ⟨n, y, k, hn, hk, hz⟩
    · exact hR e' ((hl e').2 fun x hx => (h x hx).elim) b (hm _ (.inl (hm' _ (.inl (h1 b t hf).1)))) z hz
    · obtain ⟨w, hw, hwp⟩ := hn
      have := h2 n y ⟨w, hw, (hg w).2 ⟨p, (hr p).2 ⟨t, (h1 b t hf).2, hp⟩, hwp⟩⟩
      refine hR k ((hl k).2 fun x hx => h3 _ (.inl (h3' _ ?_))) y (hm _ (.inl (hm' _ (.inr this.2)))) z hz
      exact ((hk x).1 hx).elim (fun h => .inr ((hu x).2 ⟨n, this.1, h⟩)) fun h => .inl (h ▸ this.1)

/-! ### A closed set, among all sets or in the universe -/

/-- The paths of the members of `X` consist of pairs. -/
def RelX (E : V → V → Prop) (X : V) : Prop := ∀ t, E t X → ∀ p, E p t → Rel E p

theorem closed_ex {K : V → Prop} (C : Clo E K) {A : V} {B : V → V} (hB : DefF E B) (hA : K A)
    (hK : ∀ x, E x A → K (B x)) : ∃ X, K X ∧ ClP E A B X ∧ RelX E X := by
  obtain ⟨c, hc, hc'⟩ := C.fam A B hB hA hK
  obtain ⟨M, hM, hM'⟩ := bd_union Z C hA hc
  obtain ⟨N, hN, ⟨e, heN, he⟩, hs⟩ := C.inf
  -- `R = N × M`
  have hF : DefF E fun _ => M := ⟨.eq 0 2, fun _ => M, fun _ _ => by simp⟩
  obtain ⟨R', hR', hb⟩ := bd_sig Z C hF hN fun _ _ => hM
  have SR : IsSet E (SigP E N fun _ => M) :=
    isSet_of Z R' hb (bex 1 (bex 3 (fPair.at_ [2, 1, 0] 0))) (cons N (cons M fun _ => M))
      fun z => by simp [SigP]
  have hR := mem_mk SR
  have KR := C.sub R' hR' (mk E (SigP E N fun _ => M)) fun z hz => hb z ((hR z).1 hz)
  obtain ⟨Q, hQ, hQ'⟩ := C.pow _ KR
  obtain ⟨X, hX, hX'⟩ := C.pow Q hQ
  refine ⟨X, hX, fun a ha f hf => ⟨_, mem_mk (sup_isSet Z a f), (hX' _).2 fun q hq => (hQ' q).2 fun z hz =>
    (hR z).2 ?_⟩, fun t ht p hp z hz => ?_⟩
  · have suc : ∀ n m, E n N → IsSuc E m n → E m N := fun n m hn hm => by
      obtain ⟨m', h1, h2⟩ := hs n hn
      exact suc_uniq Z hm h2 ▸ h1
    rcases (mem_mk (sup_isSet Z a f) q).1 hq with hq | ⟨b, t, p, ⟨w, hw, hwf⟩, hp, hq⟩
    · obtain ⟨e', m, h, hm, hz⟩ := (hq z).1 hz
      have : e' = e := ((isEmp_iff Z).1 h).trans ((isEmp_iff Z).1 he).symm
      exact ⟨m, suc _ _ (this ▸ heN) hm, a, hM' _ (.inl ha), hz⟩
    · obtain ⟨b', hb', t', ht', hw'⟩ := hf.1 w hwf
      obtain ⟨rfl, rfl⟩ := isPair_inj Z hw hw'
      rcases (hq z).1 hz with ⟨e', h, hz⟩ | ⟨n, y, m, ⟨w', hn, hn'⟩, hm, hz⟩
      · have : e' = e := ((isEmp_iff Z).1 h).trans ((isEmp_iff Z).1 he).symm
        exact ⟨e', this ▸ heN, b, hM' _ (.inr (hc' a ha b hb')), hz⟩
      · obtain ⟨n', h1, y', h2, h3⟩ := (hR w').1 ((hQ' p).1 ((hX' t).1 ht' p hp) w' hn')
        obtain ⟨rfl, rfl⟩ := isPair_inj Z hn h3
        exact ⟨m, suc _ _ h1 hm, y, h2, hz⟩
  · obtain ⟨n, _, y, _, h⟩ := (hR z).1 ((hQ' p).1 ((hX' t).1 ht p hp) z hz)
    exact ⟨n, y, h⟩

/-! ### Injectivity of `sup` -/

omit Z in
theorem FnP.mem {d X f b t : V} (hf : FnP E d X f) (h : InG E f b t) (Z : ZF' E) : E b d ∧ E t X := by
  obtain ⟨w, hw, hwf⟩ := h
  obtain ⟨b', hb', t', ht', hw'⟩ := hf.1 w hwf
  obtain ⟨rfl, rfl⟩ := isPair_inj Z hw hw'
  exact ⟨hb', ht'⟩

theorem sup_lab {s a f a' f' : V} (h : IsSup E s a f) (h' : IsSup E s a' f') : a = a' := by
  obtain ⟨m, hm⟩ := suc_ex Z (emp E)
  obtain ⟨z, hz⟩ := pair_ex Z m a
  obtain ⟨q, hq⟩ := Z.pair z z
  have hq : ∀ x, E x q ↔ LabP E a x := fun x => (hq x).trans
    ⟨fun k => by rw [k.elim id id]; exact ⟨_, m, emp_isEmp Z, hm, hz⟩, fun ⟨e, m', he, hm', k⟩ => by
      cases (isEmp_iff Z).1 he
      cases suc_uniq Z hm hm'
      exact .inl (((isPair_iff Z).1 k).trans ((isPair_iff Z).1 hz).symm)⟩
  rcases (h' q).1 ((h q).2 (.inl hq)) with k | ⟨b, _, p, _, _, k⟩
  · exact lab_inj Z fun x hx => (k x).1 ((hq x).2 hx)
  · exact (lab_ne_cons Z fun x => (hq x).symm.trans (k x)).elim

theorem cons_isSet (b p : V) : IsSet E (ConsP E b p) := by
  -- `b :: p` is a member of `sup b {⟨b, {p}⟩}`
  obtain ⟨t, ht⟩ := Z.pair p p
  obtain ⟨w, hw⟩ := pair_ex Z b t
  obtain ⟨s, hs⟩ := bd_graph Z p
  obtain ⟨u, hu⟩ := Z.union s
  obtain ⟨s', _, hs'⟩ := bd_union Z (clo_all Z) (a := s) (b := u) trivial trivial
  obtain ⟨l, hl⟩ := Z.power s'
  obtain ⟨c, hc⟩ := Z.pair b b
  obtain ⟨m, _, hm⟩ := bd_union Z (clo_all Z) (a := s) (b := c) trivial trivial
  obtain ⟨R, _, hR⟩ := bd_pairs Z (clo_all Z) (a := l) (b := m) trivial trivial
  refine isSet_of Z R (fun z hz => ?_) fCons (cons b (cons p fun _ => b)) fun z => by simp
  rcases hz with ⟨e, he, hz⟩ | ⟨n, y, k, hn, hk, hz⟩
  · exact hR e ((hl e).2 fun x hx => (he x hx).elim) b (hm _ (.inr ((hc b).2 (.inl rfl)))) z hz
  · have := hs n y hn
    refine hR k ((hl k).2 fun x hx => hs' _ ?_) y (hm _ (.inl this.2)) z hz
    exact ((hk x).1 hx).elim (fun h => .inr ((hu x).2 ⟨n, this.1, h⟩)) fun h => .inl (h ▸ this.1)

theorem sup_val {s a f a' f' d d' X b t t' : V} (h : IsSup E s a f) (h' : IsSup E s a' f')
    (hf : FnP E d X f) (hf' : FnP E d' X f') (R : RelX E X) (hb : InG E f b t) (hb' : InG E f' b t') :
    ∀ p, E p t → E p t' := by
  intro p hp
  have hq := mem_mk (cons_isSet Z b p)
  rcases (h' _).1 ((h _).2 (.inr ⟨b, t, p, hb, hp, hq⟩)) with k | ⟨b2, t2, p2, hb2, hp2, k⟩
  · exact (lab_ne_cons Z fun x => (k x).symm.trans (hq x)).elim
  · have r1 := R t (hf.mem hb Z).2 p hp
    have r2 := R t2 (hf'.mem hb2 Z).2 p2 hp2
    obtain ⟨rfl, i⟩ := cons_sub Z r1 fun x hx => (k x).1 ((hq x).2 hx)
    obtain ⟨_, j⟩ := cons_sub Z r2 fun x hx => (hq x).1 ((k x).2 hx)
    have : p = p2 := Z.ext _ _ fun x => ⟨i x, j x⟩
    obtain ⟨t0, h0⟩ := hf'.2 b (hf'.mem hb' Z).1
    rw [(h0 t').1 hb', ← (h0 t2).1 hb2, this]; exact hp2

theorem sup_inj {s a f a' f' X : V} {B : V → V} (h : IsSup E s a f) (h' : IsSup E s a' f')
    (hf : FnP E (B a) X f) (hf' : FnP E (B a') X f') (R : RelX E X) : a = a' ∧ f = f' := by
  cases sup_lab Z h h'
  refine ⟨rfl, ?_⟩
  have half : ∀ {f f'}, IsSup E s a f → IsSup E s a f' → FnP E (B a) X f → FnP E (B a) X f' →
      ∀ z, E z f → E z f' := fun {f f'} h h' hf hf' z hz => by
    obtain ⟨b, hb, t, _, hp⟩ := hf.1 z hz
    obtain ⟨t', ht'⟩ := hf'.2 b hb
    have i := (inG_pair Z hp).2 hz
    have j := (ht' t').2 rfl
    have : t = t' := Z.ext _ _ fun x =>
      ⟨sup_val Z h h' hf hf' R i j x, sup_val Z h' h hf' hf R j i x⟩
    exact (inG_pair Z hp).1 (this ▸ j)
  exact Z.ext _ _ fun z => ⟨half h h' hf hf' z, half h' h hf' hf z⟩

/-! ### Induction and recursion -/

section
variable {A : V} {B : V → V} (hB : DefF E B) {W : V} (hW : ∀ w, E w W ↔ WP E A B w)

omit [Nonempty V] Z in
theorem FnP.mono {d X Y f : V} (h : FnP E d X f) (k : ∀ x, E x X → E x Y) : FnP E d Y f :=
  ⟨fun z hz => by obtain ⟨x, hx, y, hy, p⟩ := h.1 z hz; exact ⟨x, hx, y, k y hy, p⟩, h.2⟩

include hW

theorem W_sup {a f s : V} (ha : E a A) (hf : FnP E (B a) W f) (hs : IsSup E s a f) : E s W := by
  rw [hW]
  intro X hX
  obtain ⟨s', h1, h2⟩ := hX a ha f (hf.mono fun x hx => (hW x).1 hx X hX)
  rwa [Z.ext s s' fun q => (hs q).trans (h1 q).symm]

theorem W_ind {P : V → Prop} (hP : ∃ φ v, ∀ w, Sat E (cons w v) φ ↔ P w)
    (step : ∀ a, E a A → ∀ f, FnP E (B a) W f → (∀ b t, InG E f b t → P t) →
      ∀ s, IsSup E s a f → P s) : ∀ w, E w W → P w := by
  obtain ⟨φ, v, h⟩ := hP
  obtain ⟨X, hX⟩ := Z.sep φ v W
  intro w hw
  have := (hW w).1 hw X fun a ha f hf => by
    have hf' := hf.mono (Y := W) fun x hx => ((hX x).1 hx).1
    have hs := mem_mk (sup_isSet Z a f)
    exact ⟨_, hs, (hX _).2 ⟨W_sup Z hW ha hf' hs, (h _).2 (step a ha f hf'
      (fun b t hbt => (h t).1 ((hX t).1 (hf.mem hbt Z).2).2) _ hs)⟩⟩
  exact (h w).1 ((hX w).1 this).2

include hB
theorem W_rel : RelX E W := by
  obtain ⟨X, _, hX, R⟩ := closed_ex Z (clo_all Z) (A := A) hB trivial fun _ _ => trivial
  exact fun t ht => R t ((hW t).1 ht X hX)

variable {F : V → V → V → V}
  (hV : ∃ φ v, ∀ w y, Sat E (cons y (cons w v)) φ ↔ ValP E A B W F w y)

omit [Nonempty V] Z hB hW in
theorem AttP.mono_val {g w y} (hg : AttP E A B W F g) (h : InG E g w y) : ValP E A B W F w y :=
  ⟨g, hg, h⟩

/-- Unfolding a value. -/
theorem val_inv {s a f y : V} (hf : FnP E (B a) W f) (hs : IsSup E s a f)
    (h : ValP E A B W F s y) : ∃ h, FunP E (B a) h ∧
      (∀ b v, InG E h b v → ∃ t, InG E f b t ∧ ValP E A B W F t v) ∧ y = F a f h := by
  obtain ⟨g, hg, hy⟩ := h
  obtain ⟨a', f', h, _, ⟨hf', hh⟩, hs', hc, rfl⟩ := hg s y hy
  obtain ⟨rfl, rfl⟩ := sup_inj Z hs hs' hf hf' (W_rel Z hB hW)
  exact ⟨h, hh, fun b v hb => by obtain ⟨t, h1, h2⟩ := hc b v hb; exact ⟨t, h1, g, hg, h2⟩, rfl⟩

omit hB hW in
/-- A function on `d` is determined by its values. -/
theorem FunP.ext {d h h' : V} (H : FunP E d h) (H' : FunP E d h')
    (k : ∀ b v v', InG E h b v → InG E h' b v' → v = v') : h = h' := by
  have half : ∀ {h h'}, FunP E d h → FunP E d h' →
      (∀ b v v', InG E h b v → InG E h' b v' → v = v') → ∀ z, E z h → E z h' :=
    fun {h h'} H H' k z hz => by
      obtain ⟨b, hb, v, hp⟩ := H.1 z hz
      obtain ⟨v', hv'⟩ := H'.2 b hb
      have j := (hv' v').2 rfl
      exact (inG_pair Z hp).1 (k b v v' ((inG_pair Z hp).2 hz) j ▸ j)
  exact Z.ext _ _ fun z => ⟨half H H' k z, half H' H (fun b v v' i j => (k b v' v j i).symm) z⟩

include hV

theorem val_uniq : ∀ w, E w W → ∀ y y', ValP E A B W F w y → ValP E A B W F w y' → y = y' := by
  obtain ⟨φ, v, hφ⟩ := hV
  refine W_ind Z hW ⟨.all (.all (.imp (φ.at_ [1, 2] 3) (.imp (φ.at_ [0, 2] 3) (.eq 1 0)))), v,
    fun w => by simp [hφ]⟩ fun a ha f hf ih s hs y y' hy hy' => ?_
  obtain ⟨h, H, c, rfl⟩ := val_inv Z hB hW hf hs hy
  obtain ⟨h', H', c', rfl⟩ := val_inv Z hB hW hf hs hy'
  rw [FunP.ext Z H H' fun b v v' i j => ?_]
  obtain ⟨t, h1, h2⟩ := c b v i
  obtain ⟨t', h1', h2'⟩ := c' b v' j
  obtain ⟨t0, h0⟩ := hf.2 b (hf.mem h1 Z).1
  cases ((h0 t).1 h1).trans ((h0 t').1 h1').symm
  exact ih b t h1 v v' h2 h2'

/-- The recursion equation: given the values `h` on the subtrees, the value at `sup a f`. -/
theorem val_sup {a f s h : V} (ha : E a A) (hf : FnP E (B a) W f) (hs : IsSup E s a f)
    (hh : FunP E (B a) h) (hc : ∀ b v, InG E h b v → ∃ t, InG E f b t ∧ ValP E A B W F t v) :
    ValP E A B W F s (F a f h) := by
  have uq := val_uniq Z hB hW hV
  obtain ⟨φ, v, hφ⟩ := hV
  -- `D`: where a value exists; `G`: the graph of the values
  obtain ⟨D, hD⟩ := Z.sep (.ex φ) v W
  simp only [sat_ex, hφ] at hD
  obtain ⟨G, hG⟩ := Z.repl (.ex (.and (φ.at_ [0, 2] 3) (fPair.at_ [1, 2, 0] 0))) v D fun w hw => by
    obtain ⟨y, hy⟩ := ((hD w).1 hw).2
    refine ⟨Pr E w y, fun p => ?_⟩
    simp only [sat_ex, sat_and, sat_at, look_cons, look_nil, cons_zero, cons_succ, cons_1, cons_2,
      drop_3, drop_2, drop_1, hφ, sat_fPair, isPair_iff Z]
    exact ⟨fun ⟨y', h1, h2⟩ => uq w ((hD w).1 hw).1 y y' hy h1 ▸ h2, fun h => ⟨y, hy, h⟩⟩
  obtain ⟨p, hp⟩ := pair_ex Z s (F a f h)
  obtain ⟨q, hq⟩ := Z.pair p p
  obtain ⟨g', _, hg'⟩ := bd_union Z (clo_all Z) (a := G) (b := q) trivial trivial
  obtain ⟨g, hg⟩ := Z.sep (.or (.mem 0 1) (.mem 0 2)) (cons G (cons q fun _ => q)) g'
  have hg : ∀ z, E z g ↔ E z G ∨ z = p := fun z => (hg z).trans (by
    have : E z q ↔ z = p := (hq z).trans (or_self_iff)
    simp only [sat_or, sat_mem, cons_zero, cons_1, cons_2, this]
    exact ⟨And.right, fun k => ⟨hg' z (k.imp_right this.2), k⟩⟩)
  have G_iff : ∀ w y, InG E G w y ↔ E w W ∧ ValP E A B W F w y := fun w y => by
    obtain ⟨r, hr⟩ := pair_ex Z w y
    rw [inG_pair Z hr, hG]
    simp only [sat_ex, sat_and, sat_at, look_cons, look_nil, cons_zero, cons_succ, cons_1, cons_2,
      drop_3, drop_2, drop_1, hφ, sat_fPair]
    constructor
    · rintro ⟨w', hw', y', hy', k⟩
      obtain ⟨rfl, rfl⟩ := isPair_inj Z hr k
      exact ⟨((hD w).1 hw').1, hy'⟩
    · exact fun ⟨h1, h2⟩ => ⟨w, (hD w).2 ⟨h1, y, h2⟩, y, h2, hr⟩
  have sub : ∀ {w y}, E w W → ValP E A B W F w y → InG E g w y := fun {w y} h1 h2 => by
    obtain ⟨r, hr, k⟩ := (G_iff w y).2 ⟨h1, h2⟩
    exact ⟨r, hr, (hg r).2 (.inl k)⟩
  refine ⟨g, fun w y hwy => ?_, p, hp, (hg p).2 (.inr rfl)⟩
  obtain ⟨r, hr, k⟩ := hwy
  rcases (hg r).1 k with k | rfl
  · obtain ⟨_, g0, hg0, hy⟩ := (G_iff w y).1 ⟨r, hr, k⟩
    obtain ⟨a1, f1, h1, i1, ⟨i2, i2'⟩, i3, i4, i5⟩ := hg0 w y hy
    refine ⟨a1, f1, h1, i1, ⟨i2, i2'⟩, i3, fun b v hb => ?_, i5⟩
    obtain ⟨t, j1, j2⟩ := i4 b v hb
    exact ⟨t, j1, sub (i2.mem j1 Z).2 ⟨g0, hg0, j2⟩⟩
  · obtain ⟨rfl, rfl⟩ := isPair_inj Z hp hr
    refine ⟨a, f, h, ha, ⟨hf, hh⟩, hs, fun b v hb => ?_, rfl⟩
    obtain ⟨t, j1, j2⟩ := hc b v hb
    exact ⟨t, j1, sub (hf.mem j1 Z).2 j2⟩

/-- The values on the subtrees form a set. -/
theorem vals_ex {a f : V} (hf : FnP E (B a) W f)
    (ih : ∀ b t, InG E f b t → ∃ v, ValP E A B W F t v) : ∃ h, FunP E (B a) h ∧
      ∀ b v, InG E h b v ↔ E b (B a) ∧ ∃ t, InG E f b t ∧ ValP E A B W F t v := by
  have uq := val_uniq Z hB hW hV
  obtain ⟨φ, v, hφ⟩ := hV
  have key : ∀ b, E b (B a) → ∃ y, ∀ y', (∃ t, InG E f b t ∧ ValP E A B W F t y') ↔ y' = y :=
    fun b hb => by
      obtain ⟨t, ht⟩ := hf.2 b hb
      have ht' := (ht t).2 rfl
      obtain ⟨y, hy⟩ := ih b t ht'
      exact ⟨y, fun y' => ⟨fun ⟨t', h1, h2⟩ => by
        cases (ht t').1 h1; exact uq t (hf.mem ht' Z).2 _ _ h2 hy, fun h => ⟨t, ht', h ▸ hy⟩⟩⟩
  obtain ⟨h, hh0⟩ := Z.repl
    (.ex (.and (.ex (.and (fInG 4 3 0) (φ.at_ [1, 0] 5))) (fPair.at_ [1, 2, 0] 0))) (cons f v) (B a)
    fun b hb => by
      obtain ⟨y, hy⟩ := key b hb
      exact ⟨Pr E b y, fun p => by simp [hφ, isPair_iff Z, hy]⟩
  have hh : ∀ b y, InG E h b y ↔ E b (B a) ∧ ∃ t, InG E f b t ∧ ValP E A B W F t y := fun b y => by
    obtain ⟨r, hr⟩ := pair_ex Z b y
    rw [inG_pair Z hr, hh0]
    simp only [sat_ex, sat_and, sat_at, look_cons, look_nil, cons_zero, cons_succ, cons_1, cons_2,
      cons_3, cons_4, drop_5, drop_4, drop_3, drop_2, drop_1, hφ, sat_fPair, sat_fInG]
    constructor
    · rintro ⟨b', hb', y', h1, k⟩
      obtain ⟨rfl, rfl⟩ := isPair_inj Z hr k
      exact ⟨hb', h1⟩
    · exact fun ⟨h1, h2⟩ => ⟨b, h1, y, h2, hr⟩
  refine ⟨h, ⟨fun z hz => ?_, fun b hb => ?_⟩, hh⟩
  · obtain ⟨b, hb, k⟩ := (hh0 z).1 hz
    simp only [sat_ex, sat_and, sat_at, look_cons, look_nil, cons_zero, cons_succ, cons_1, cons_2,
      sat_fPair] at k
    obtain ⟨y, _, k⟩ := k
    exact ⟨b, hb, y, k⟩
  · obtain ⟨y, hy⟩ := key b hb
    exact ⟨y, fun y' => (hh b y').trans ((and_iff_right hb).trans (hy y'))⟩

theorem val_ex : ∀ w, E w W → ∃ y, ValP E A B W F w y := by
  have hV' := hV
  obtain ⟨φ, v, hφ⟩ := hV'
  refine W_ind Z hW ⟨.ex φ, v, fun w => by simp [hφ]⟩ fun a ha f hf ih s hs => ?_
  obtain ⟨h, H, hh⟩ := vals_ex Z hB hW hV hf ih
  exact ⟨_, val_sup Z hB hW hV ha hf hs H fun b v hb => ((hh b v).1 hb).2⟩

omit hV hB hW Z in
theorem val_mem {w y : V} (Z : ZF' E) (hW : ∀ w, E w W ↔ WP E A B w) (h : ValP E A B W F w y) :
    E w W := by
  obtain ⟨g, hg, hy⟩ := h
  obtain ⟨a, f, _, ha, ⟨hf, _⟩, hs, _⟩ := hg w y hy
  exact W_sup Z hW ha hf hs

theorem rec_bd (w : V) : ∃ s, ∀ z, RecP E A B W F w z → E z s := by
  by_cases h : ∃ y, ValP E A B W F w y
  · obtain ⟨y, hy⟩ := h
    exact ⟨y, fun z ⟨y', h1, h2⟩ => val_uniq Z hB hW hV w (val_mem Z hW hy) y' y h1 hy ▸ h2⟩
  · exact ⟨w, fun z ⟨y, h1, _⟩ => (h ⟨y, h1⟩).elim⟩

theorem rec_eq {w y : V} (S : IsSet E (RecP E A B W F w)) (h : ValP E A B W F w y) :
    mk E (RecP E A B W F w) = y :=
  Z.ext _ _ fun z => (mem_mk S z).trans
    ⟨fun ⟨y', h1, h2⟩ => val_uniq Z hB hW hV w (val_mem Z hW h) y' y h1 h ▸ h2, fun k => ⟨y, h, k⟩⟩
end
end TTinZFC
