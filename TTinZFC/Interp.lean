import TTinZFC.TT
import TTinZFC.Trees
/-!
# The translation

`tr t` is a formula of set theory defining the set denoted by the raw term `t`. Its variables are
`0`: the value, `1`: the universe, `i + 2`: the value of the variable `i`.

`interp u ρ t` is that set in a model, and `spec` says that `tr t` defines it.
-/

namespace TTinZFC
open Fml Classical

/-- `v ∈ ⟦A⟧`, where the variables of `A` sit at `l` (starting with the universe), then from `k`. -/
def inT (A : Fml) (v : Nat) (l : List Nat) (k : Nat) : Fml :=
  .ex (.and (A.at_ (0 :: l.map Nat.succ) (k + 1)) (.mem (v + 1) 0))
/-- `⟦A⟧` is inhabited. -/
def inhT (A : Fml) (l : List Nat) (k : Nat) : Fml :=
  .ex (.and (A.at_ (0 :: l.map Nat.succ) (k + 1)) (.ex (.mem 0 1)))

/-! For `W`, the arguments `A`, `B`, `d` are the translations of the subterms. -/

/-- `0` is a function on `1`; `0` is a function from `1` to `2`. -/
def fFun : Fml := .and (ball 0 (bex 2 (.ex (fPair.at_ [2, 1, 0] 0))))
  (ball 1 (.ex (.all (.iff (fInG 3 2 0) (.eq 0 1)))))
def fFn : Fml := .and (ball 0 (bex 2 (bex 4 (fPair.at_ [2, 1, 0] 0))))
  (ball 1 (.ex (.all (.iff (fInG 3 2 0) (.eq 0 1)))))
/-- `0` is closed under `sup`; the universe is at `3`, the context from `4`. -/
def fCl (A B : Fml) : Fml :=
  .all (.imp (inT A 0 [4] 5) (.ex (.and (B.at_ [0, 5, 1] 6)
    (.all (.imp (fFn.at_ [0, 1, 3] 0) (.ex (.and (fSup.at_ [0, 3, 1] 0) (.mem 0 4))))))))
def fW (A B : Fml) : Fml := setOf (.all (.imp (fCl A B) (.mem 1 0)))
/-- The recursion has value `0` at `1`; the universe is at `2`, the context from `3`. -/
def fVal (A B d : Fml) : Fml :=
  .ex (.and (.all (.all (.imp (fInG 2 1 0) (.ex (.ex (.ex
    (.and (inT A 2 [8] 9)
    (.and (.ex (.and (B.at_ [0, 9, 3] 10) (.and
      (.ex (.and ((fW A B).at_ [0, 10] 11) (fFn.at_ [3, 1, 0] 0))) (fFun.at_ [1, 0] 0))))
    (.and (fSup.at_ [4, 2, 1] 0)
    (.and (.all (.all (.imp (fInG 2 1 0) (.ex (.and (fInG 4 2 0) (fInG 8 0 1))))))
      (d.at_ [3, 8, 0, 1, 2] 9))))))))))) (fInG 0 2 1))

/-- **The explicit interpretation**, a computable function from terms to formulas. -/
def tr : Tm → Fml
  | .var i => .eq 0 (i + 2)
  | .univ => .eq 0 1
  | .prop | .bool => setOf (ball 0 (fEmp.at_ [0] 0))
  | .unit | .tt => setOf fEmp
  | .empty | .ff | .star | .refl | .abort _ | .allI _ | .allE _ _ | .exf _ => setOf .bot
  | .pi A B => setOf <| .and
      (ball 0 (.ex (.and (inT (tr A) 0 [4] 5)
        (.ex (.and (inT (tr B) 0 [5, 1] 6) (fPair.at_ [2, 1, 0] 0))))))
      (.all (.imp (inT (tr A) 0 [3] 4) (.ex (.all (.iff (fInG 3 2 0) (.eq 0 1))))))
  | .sig A B => setOf <| .ex (.and (inT (tr A) 0 [3] 4)
      (.ex (.and (inT (tr B) 0 [4, 1] 5) (fPair.at_ [2, 1, 0] 0))))
  | .lam A t => setOf <| .ex (.and (inT (tr A) 0 [3] 4)
      (.ex (.and ((tr t).at_ [0, 4, 1] 5) (fPair.at_ [2, 1, 0] 0))))
  | .app f a => setOf <| .ex (.and ((tr f).at_ [0, 3] 4) (.ex (.and ((tr a).at_ [0, 4] 5)
      (.ex (.and (fInG 2 1 0) (.mem 3 0))))))
  | .pair a b => setOf <| .ex (.and ((tr a).at_ [0, 3] 4) (.ex (.and ((tr b).at_ [0, 4] 5)
      (.or (fUp.at_ [2, 1, 1] 0) (fUp.at_ [2, 1, 0] 0)))))
  | .fst p => setOf <| .ex (.and ((tr p).at_ [0, 3] 4)
      (.ex (.ex (.and (fPair.at_ [2, 1, 0] 0) (.mem 3 1)))))
  | .snd p => setOf <| .ex (.and ((tr p).at_ [0, 3] 4)
      (.ex (.ex (.and (fPair.at_ [2, 1, 0] 0) (.mem 3 0)))))
  | .ite c t e => setOf <| .or (.and (inhT (tr c) [2] 3) (inT (tr t) 0 [2] 3))
      (.and (.neg (inhT (tr c) [2] 3)) (inT (tr e) 0 [2] 3))
  | .id _ a b => setOf <| .and (fEmp.at_ [0] 0)
      (.ex (.and ((tr a).at_ [0, 3] 4) ((tr b).at_ [0, 3] 4)))
  | .plift p => tr p
  | .all A P => setOf <| .and (fEmp.at_ [0] 0)
      (.all (.imp (inT (tr A) 0 [3] 4) (inhT (tr P) [3, 0] 4)))
  | .W A B => fW (tr A) (tr B)
  | .sup a f => setOf <| .ex (.and ((tr a).at_ [0, 3] 4) (.ex (.and ((tr f).at_ [0, 4] 5)
      (fSupP.at_ [2, 1, 0] 0))))
  | .wrec A B d w => setOf <| .ex (.and ((tr w).at_ [0, 3] 4)
      (.ex (.and ((fVal (tr A) (tr B) (tr d)).at_ [0, 1, 4] 5) (.mem 2 0))))

section
variable {V : Type _} [Nonempty V] (E : V → V → Prop) (u : V)

noncomputable def interp : (Nat → V) → Tm → V
  | ρ, .var i => ρ i
  | _, .univ => u
  | _, .prop | _, .bool => mk E (TwoP E)
  | _, .unit | _, .tt => mk E (IsEmp E)
  | _, .empty | _, .ff | _, .star | _, .refl | _, .abort _ | _, .allI _ | _, .allE _ _
  | _, .exf _ => emp E
  | ρ, .pi A B => mk E (PiP E (interp ρ A) fun x => interp (cons x ρ) B)
  | ρ, .sig A B => mk E (SigP E (interp ρ A) fun x => interp (cons x ρ) B)
  | ρ, .lam A t => mk E (LamP E (interp ρ A) fun x => interp (cons x ρ) t)
  | ρ, .app f a => mk E (AppP E (interp ρ f) (interp ρ a))
  | ρ, .pair a b => mk E (PairP E (interp ρ a) (interp ρ b))
  | ρ, .fst p => mk E (FstP E (interp ρ p))
  | ρ, .snd p => mk E (SndP E (interp ρ p))
  | ρ, .ite c t e => mk E (IteP E (interp ρ c) (interp ρ t) (interp ρ e))
  | ρ, .id _ a b => mk E (IdP E (interp ρ a) (interp ρ b))
  | ρ, .plift p => interp ρ p
  | ρ, .all A P => mk E (AllP E (interp ρ A) fun x => interp (cons x ρ) P)
  | ρ, .W A B => mk E (WP E (interp ρ A) fun x => interp (cons x ρ) B)
  | ρ, .sup a f => mk E (SupP E (interp ρ a) (interp ρ f))
  | ρ, .wrec A B d w =>
    let B' := fun x => interp (cons x ρ) B
    mk E (RecP E (interp ρ A) B' (mk E (WP E (interp ρ A) B'))
      (fun a f h => interp (cons h (cons f (cons a ρ))) d) (interp ρ w))

/-- `tr t` defines `interp u ρ t`. -/
def Spec (t : Tm) : Prop :=
  ∀ ρ y, Sat E (cons y (cons u ρ)) (tr t) ↔ y = interp E u ρ t

variable {E u} (Z : ZF' E)

theorem Spec.defF {B : Tm} (h : Spec E u B) (ρ : Nat → V) :
    DefF E fun x => interp E u (cons x ρ) B :=
  ⟨(tr B).at_ [0, 2, 1] 3, cons u ρ, fun x y => by simpa using h (cons x ρ) y⟩

omit [Nonempty V] in
theorem sat_inT (A v l k) (w : Nat → V) : Sat E w (inT A v l k) ↔
    ∃ b, Sat E (cons b (look w k l)) A ∧ E (w v) b := by
  have : ∀ b, look (cons b w) (k + 1) (l.map Nat.succ) = look w k l := fun b => by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map, look_cons, ih]; rfl
  simp [inT, this]

omit [Nonempty V] in
theorem sat_inhT (A l k) (w : Nat → V) : Sat E w (inhT A l k) ↔
    ∃ b, Sat E (cons b (look w k l)) A ∧ Inh E b := by
  have : ∀ b, look (cons b w) (k + 1) (l.map Nat.succ) = look w k l := fun b => by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map, look_cons, ih]; rfl
  simp [inhT, this, Inh]

include Z

/-- What is to be proved for a term interpreted by `setOf φ` and `mk P`. -/
theorem setOf_ok {P : V → Prop} {φ : Fml} {ρ : Nat → V} (s : V) (hs : ∀ z, P z → E z s)
    (h : ∀ z y, Sat E (cons z (cons y (cons u ρ))) φ ↔ P z) :
    IsSet E P ∧ ∀ y, Sat E (cons y (cons u ρ)) (setOf φ) ↔ y = mk E P := by
  have S := isSet_of Z s hs φ (cons u (cons u ρ)) fun z => h z u
  refine ⟨S, fun y => ?_⟩
  simp only [setOf, sat_all, sat_iff, sat_mem, cons_zero, cons_1, h]
  exact ⟨fun k => Z.ext _ _ fun z => (k z).trans (mem_mk S z).symm, fun k => k ▸ mem_mk S⟩

theorem bd_un (a : V) : ∃ s, ∀ w, E w a → ∀ z, E z w → E z s := by
  obtain ⟨s, h⟩ := Z.union a
  exact ⟨s, fun w hw z hz => (h z).2 ⟨w, hw, hz⟩⟩

theorem bd_snd (p : V) : ∃ s, ∀ x y, IsPair E p x y → ∀ z, (E z x ∨ E z y) → E z s := by
  obtain ⟨s, h⟩ := bd_un Z p
  obtain ⟨t, h'⟩ := bd_un Z s
  refine ⟨t, fun x y hp z hz => ?_⟩
  obtain ⟨q, hq⟩ := Z.pair x y
  have := h q ((hp q).2 (.inr hq))
  exact hz.elim (h' x (this x ((hq x).2 (.inl rfl))) z) (h' y (this y ((hq y).2 (.inr rfl))) z)

theorem bd_emp : ∃ s, ∀ z, IsEmp E z → E z s := by
  obtain ⟨s, h⟩ := Z.pair (emp E) (emp E)
  exact ⟨s, fun z hz => (h z).2 (.inl ((isEmp_iff Z).1 hz))⟩

/-- For each construction: the class is a set, and `tr` defines it. -/
theorem ok_app (f a ρ) (hf : Spec E u f) (ha : Spec E u a) :
    IsSet E (AppP E (interp E u ρ f) (interp E u ρ a)) ∧
    ∀ y, Sat E (cons y (cons u ρ)) (tr (.app f a)) ↔ y = interp E u ρ (.app f a) := by
  obtain ⟨s, h⟩ := bd_un Z (interp E u ρ f)
  obtain ⟨t, h'⟩ := bd_un Z s
  obtain ⟨r, h''⟩ := bd_un Z t
  refine setOf_ok Z r (fun z ⟨y, ⟨p, hp, hpf⟩, hz⟩ => ?_) fun z y => by simp [hf _ _, ha _ _, AppP]
  obtain ⟨q, hq⟩ := Z.pair (interp E u ρ a) y
  exact h'' y (h' q (h p hpf q ((hp q).2 (.inr hq))) y ((hq y).2 (.inr rfl))) z hz

theorem ok_two (ρ) : IsSet E (TwoP E) ∧
    ∀ y, Sat E (cons y (cons u ρ)) (tr .bool) ↔ y = interp E u ρ .bool := by
  obtain ⟨s, h⟩ := bd_emp Z
  obtain ⟨p, hp⟩ := Z.power s
  exact setOf_ok Z p (fun z hz => (hp z).2 fun w hw => h w (hz w hw)) fun z y => by simp [TwoP]

theorem ok_one (ρ) : IsSet E (IsEmp E) ∧
    ∀ y, Sat E (cons y (cons u ρ)) (tr .unit) ↔ y = interp E u ρ .unit := by
  obtain ⟨s, h⟩ := bd_emp Z
  exact setOf_ok Z s h fun z y => by simp

theorem ok_emp (ρ) : ∀ y, Sat E (cons y (cons u ρ)) (tr .empty) ↔ y = interp E u ρ .empty :=
  (setOf_ok Z u (fun _ h => h.elim) fun z y => by simp).2

theorem ok_pi (A B ρ) (hA : Spec E u A) (hB : Spec E u B) :
    IsSet E (PiP E (interp E u ρ A) fun x => interp E u (cons x ρ) B) ∧
    ∀ y, Sat E (cons y (cons u ρ)) (tr (.pi A B)) ↔ y = interp E u ρ (.pi A B) := by
  obtain ⟨s, _, h⟩ := bd_pi Z (clo_all Z) (hB.defF ρ) (a := interp E u ρ A) trivial fun _ _ => trivial
  exact setOf_ok Z s h fun z y => by simp [sat_inT, hA _ _, hB _ _, PiP]

theorem ok_sig (A B ρ) (hA : Spec E u A) (hB : Spec E u B) :
    IsSet E (SigP E (interp E u ρ A) fun x => interp E u (cons x ρ) B) ∧
    ∀ y, Sat E (cons y (cons u ρ)) (tr (.sig A B)) ↔ y = interp E u ρ (.sig A B) := by
  obtain ⟨s, _, h⟩ := bd_sig Z (clo_all Z) (hB.defF ρ) (a := interp E u ρ A) trivial fun _ _ => trivial
  exact setOf_ok Z s h fun z y => by simp [sat_inT, hA _ _, hB _ _, SigP]

theorem ok_lam (A t ρ) (hA : Spec E u A) (ht : Spec E u t) :
    IsSet E (LamP E (interp E u ρ A) fun x => interp E u (cons x ρ) t) ∧
    ∀ y, Sat E (cons y (cons u ρ)) (tr (.lam A t)) ↔ y = interp E u ρ (.lam A t) := by
  have S := lam_isSet Z (interp E u ρ A) _ (ht.defF ρ)
  exact setOf_ok Z _ (fun z => (mem_mk S z).2) fun z y => by
    simp [sat_inT, hA _ _, ht _ _, LamP]

theorem ok_pair (a b ρ) (ha : Spec E u a) (hb : Spec E u b) :
    ∀ y, Sat E (cons y (cons u ρ)) (tr (.pair a b)) ↔ y = interp E u ρ (.pair a b) := by
  have S := pair_isSet Z (interp E u ρ a) (interp E u ρ b)
  exact (setOf_ok Z _ (fun z => (mem_mk S z).2) fun z y => by simp [ha _ _, hb _ _, PairP]).2

theorem ok_fst (p ρ) (hp : Spec E u p) : IsSet E (FstP E (interp E u ρ p)) ∧
    ∀ y, Sat E (cons y (cons u ρ)) (tr (.fst p)) ↔ y = interp E u ρ (.fst p) := by
  obtain ⟨s, h⟩ := bd_snd Z (interp E u ρ p)
  exact setOf_ok Z s (fun z ⟨x, y, h1, h2⟩ => h x y h1 z (.inl h2)) fun z y => by simp [hp _ _, FstP]

theorem ok_snd (p ρ) (hp : Spec E u p) : IsSet E (SndP E (interp E u ρ p)) ∧
    ∀ y, Sat E (cons y (cons u ρ)) (tr (.snd p)) ↔ y = interp E u ρ (.snd p) := by
  obtain ⟨s, h⟩ := bd_snd Z (interp E u ρ p)
  exact setOf_ok Z s (fun z ⟨x, y, h1, h2⟩ => h x y h1 z (.inr h2)) fun z y => by simp [hp _ _, SndP]

theorem ok_ite (c t e ρ) (hc : Spec E u c) (ht : Spec E u t) (he : Spec E u e) :
    IsSet E (IteP E (interp E u ρ c) (interp E u ρ t) (interp E u ρ e)) ∧
    ∀ y, Sat E (cons y (cons u ρ)) (tr (.ite c t e)) ↔ y = interp E u ρ (.ite c t e) := by
  obtain ⟨s, _, h⟩ := bd_union Z (clo_all Z) (a := interp E u ρ t) (b := interp E u ρ e) trivial trivial
  exact setOf_ok Z s (fun z hz => h z (hz.imp And.right And.right)) fun z y => by
    simp [sat_inT, sat_inhT, hc _ _, ht _ _, he _ _, IteP]

theorem ok_id (A a b ρ) (ha : Spec E u a) (hb : Spec E u b) :
    IsSet E (IdP E (interp E u ρ a) (interp E u ρ b)) ∧
    ∀ y, Sat E (cons y (cons u ρ)) (tr (.id A a b)) ↔ y = interp E u ρ (.id A a b) := by
  obtain ⟨s, h⟩ := bd_emp Z
  exact setOf_ok Z s (fun z hz => h z hz.1) fun z y => by simp [ha _ _, hb _ _, IdP]

theorem ok_all (A P ρ) (hA : Spec E u A) (hP : Spec E u P) :
    IsSet E (AllP E (interp E u ρ A) fun x => interp E u (cons x ρ) P) ∧
    ∀ y, Sat E (cons y (cons u ρ)) (tr (.all A P)) ↔ y = interp E u ρ (.all A P) := by
  obtain ⟨s, h⟩ := bd_emp Z
  exact setOf_ok Z s (fun z hz => h z hz.1) fun z y => by
    simp [sat_inT, sat_inhT, hA _ _, hP _ _, AllP]

omit Z [Nonempty V] in
@[simp] theorem sat_fFun (w : Nat → V) : Sat E w fFun ↔ FunP E (w 1) (w 0) := by simp [fFun, FunP]
omit Z [Nonempty V] in
@[simp] theorem sat_fFn (w : Nat → V) : Sat E w fFn ↔ FnP E (w 1) (w 2) (w 0) := by
  simp [fFn, FnP, PiP]

omit Z in
theorem sat_fCl {A B ρ} (hA : Spec E u A) (hB : Spec E u B) (X w y) :
    Sat E (cons X (cons w (cons y (cons u ρ)))) (fCl (tr A) (tr B)) ↔
      ClP E (interp E u ρ A) (fun x => interp E u (cons x ρ) B) X := by
  simp [fCl, sat_inT, hA _ _, hB _ _, ClP]

theorem ok_W (A B ρ) (hA : Spec E u A) (hB : Spec E u B) :
    IsSet E (WP E (interp E u ρ A) fun x => interp E u (cons x ρ) B) ∧
    ∀ y, Sat E (cons y (cons u ρ)) (tr (.W A B)) ↔ y = interp E u ρ (.W A B) := by
  obtain ⟨X, _, hX, _⟩ := closed_ex Z (clo_all Z) (A := interp E u ρ A) (hB.defF ρ) trivial
    fun _ _ => trivial
  exact setOf_ok Z X (fun z hz => hz X hX) fun z y => by simp [sat_fCl hA hB, WP]

theorem ok_sup (a f ρ) (ha : Spec E u a) (hf : Spec E u f) :
    ∀ y, Sat E (cons y (cons u ρ)) (tr (.sup a f)) ↔ y = interp E u ρ (.sup a f) := by
  have S := sup_isSet Z (interp E u ρ a) (interp E u ρ f)
  exact (setOf_ok Z _ (fun z => (mem_mk S z).2) fun z y => by simp [ha _ _, hf _ _]).2

/-- The values of the recursion `wrec A B d`. -/
abbrev Val' (E : V → V → Prop) (u : V) (A B d : Tm) (ρ : Nat → V) : V → V → Prop :=
  ValP E (interp E u ρ A) (fun x => interp E u (cons x ρ) B) (interp E u ρ (.W A B))
    fun a f h => interp E u (cons h (cons f (cons a ρ))) d

theorem sat_fVal {A B d ρ} (hA : Spec E u A) (hB : Spec E u B) (hd : Spec E u d) (y w) :
    Sat E (cons y (cons w (cons u ρ))) (fVal (tr A) (tr B) (tr d)) ↔ Val' E u A B d ρ w y := by
  have hW : ∀ y, Sat E (cons y (cons u ρ)) (fW (tr A) (tr B)) ↔ _ := (ok_W Z A B ρ hA hB).2
  simp [fVal, sat_inT, hA _ _, hB _ _, hd _ _, hW, ValP, AttP]

theorem val_def {A B d ρ} (hA : Spec E u A) (hB : Spec E u B) (hd : Spec E u d) :
    ∃ φ v, ∀ w y, Sat E (cons y (cons w v)) φ ↔ Val' E u A B d ρ w y :=
  ⟨_, cons u ρ, fun w y => sat_fVal Z hA hB hd y w⟩

theorem ok_wrec (A B d w ρ) (hA : Spec E u A) (hB : Spec E u B) (hd : Spec E u d) (hw : Spec E u w) :
    IsSet E (RecP E (interp E u ρ A) (fun x => interp E u (cons x ρ) B) (interp E u ρ (.W A B))
      (fun a f h => interp E u (cons h (cons f (cons a ρ))) d) (interp E u ρ w)) ∧
    ∀ y, Sat E (cons y (cons u ρ)) (tr (.wrec A B d w)) ↔ y = interp E u ρ (.wrec A B d w) := by
  obtain ⟨s, hs⟩ := rec_bd Z (hB.defF ρ) (mem_mk (ok_W Z A B ρ hA hB).1) (val_def Z hA hB hd)
    (interp E u ρ w)
  exact setOf_ok Z s hs fun z y => by simp [hw _ _, sat_fVal Z hA hB hd, RecP]

/-- **The translation defines the interpretation**, uniformly in the model. -/
theorem spec : ∀ t : Tm, Spec E u t
  | .var _ => fun _ _ => Iff.rfl
  | .univ => fun _ _ => Iff.rfl
  | .prop | .bool => fun ρ => (ok_two Z ρ).2
  | .unit | .tt => fun ρ => (ok_one Z ρ).2
  | .empty | .ff | .star | .refl | .abort _ | .allI _ | .allE _ _ | .exf _ => fun ρ => ok_emp Z ρ
  | .pi A B => fun ρ => (ok_pi Z A B ρ (spec A) (spec B)).2
  | .sig A B => fun ρ => (ok_sig Z A B ρ (spec A) (spec B)).2
  | .lam A t => fun ρ => (ok_lam Z A t ρ (spec A) (spec t)).2
  | .app f a => fun ρ => (ok_app Z f a ρ (spec f) (spec a)).2
  | .pair a b => fun ρ => ok_pair Z a b ρ (spec a) (spec b)
  | .fst p => fun ρ => (ok_fst Z p ρ (spec p)).2
  | .snd p => fun ρ => (ok_snd Z p ρ (spec p)).2
  | .ite c t e => fun ρ => (ok_ite Z c t e ρ (spec c) (spec t) (spec e)).2
  | .id A a b => fun ρ => (ok_id Z A a b ρ (spec a) (spec b)).2
  | .plift p => spec p
  | .all A P => fun ρ => (ok_all Z A P ρ (spec A) (spec P)).2
  | .W A B => fun ρ => (ok_W Z A B ρ (spec A) (spec B)).2
  | .sup a f => fun ρ => ok_sup Z a f ρ (spec a) (spec f)
  | .wrec A B d w => fun ρ => (ok_wrec Z A B d w ρ (spec A) (spec B) (spec d) (spec w)).2

end
end TTinZFC
