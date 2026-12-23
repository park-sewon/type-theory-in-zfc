import TTinZFC.Interp
/-!
# Soundness in a model

Every derivable judgement holds in every model of ZFC with a Grothendieck universe `u`.
-/

namespace TTinZFC
open Fml Classical Tm

variable {V : Type _} [Nonempty V] {E : V → V → Prop} {u : V}

/-! ### Substitution -/

section
variable (E u)

omit [Nonempty V] in
theorem cons_up (x : V) (ρ : Nat → V) (r) :
    (fun n => cons x ρ (up r n)) = cons x fun n => ρ (r n) := by funext n; cases n <;> rfl

theorem interp_ren (t : Tm) (ρ r) : interp E u ρ (t.ren r) = interp E u (fun n => ρ (r n)) t := by
  induction t generalizing ρ r <;> simp_all [Tm.ren, interp, cons_up]

theorem cons_ups (x : V) (ρ : Nat → V) (s) :
    (fun n => interp E u (cons x ρ) (ups s n)) = cons x fun n => interp E u ρ (s n) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => exact interp_ren E u _ _ _

theorem interp_sub (t : Tm) (ρ s) :
    interp E u ρ (t.sub s) = interp E u (fun n => interp E u ρ (s n)) t := by
  induction t generalizing ρ s <;> simp_all [Tm.sub, interp, cons_ups]

@[simp] theorem interp_wk (t : Tm) (ρ x) : interp E u (cons x ρ) t.wk = interp E u ρ t :=
  interp_ren E u _ _ _

@[simp] theorem interp_inst (t a : Tm) (ρ) :
    interp E u ρ (t.inst a) = interp E u (cons (interp E u ρ a) ρ) t := by
  rw [interp_sub]; congr 1; funext n; cases n <;> rfl
end

/-! ### Judgements -/

variable (E u) in
/-- `ρ` satisfies the context. -/
def Env : (Nat → V) → List Tm → Prop
  | _, [] => True
  | ρ, A :: Γ => E (ρ 0) (interp E u (drop 1 ρ) A) ∧ Env (drop 1 ρ) Γ

variable (E u) in
def Val (ρ : Nat → V) : J → Prop
  | .ty _ => True
  | .tm t A => E (interp E u ρ t) (interp E u ρ A)
  | .eqty A B => interp E u ρ A = interp E u ρ B
  | .eqtm t s _ => interp E u ρ t = interp E u ρ s

omit [Nonempty V] in
theorem eta_cons (ρ : Nat → V) : cons (ρ 0) (drop 1 ρ) = ρ := by funext n; cases n <;> rfl

theorem val_wk (j : J) (ρ) (x : V) : Val E u (cons x ρ) (j.map .wk) ↔ Val E u ρ j := by
  cases j <;> simp only [J.map, Val, interp_wk]
theorem val_inst (j : J) (ρ) (a) :
    Val E u ρ (j.map (.inst · a)) ↔ Val E u (cons (interp E u ρ a) ρ) j := by
  cases j <;> simp only [J.map, Val, interp_inst]

/-! ### Facts about the constructions -/

variable (Z : ZF' E)
include Z

theorem LamP_iff {a : V} {F : V → V} {z} : LamP E a F z ↔ ∃ x, E x a ∧ z = Pr E x (F x) := by
  simp only [LamP, isPair_iff Z]

theorem inG_lam {a : V} {F : V → V} (S : IsSet E (LamP E a F)) {x y} :
    InG E (mk E (LamP E a F)) x y ↔ E x a ∧ y = F x := by
  rw [inG_iff Z, mem_mk S, LamP_iff Z]
  constructor
  · rintro ⟨x', hx, h⟩
    obtain ⟨rfl, rfl⟩ := Pr_inj Z h
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl⟩

/-- A function applied: if `⟨x, ·⟩ ∈ f` exactly at `y`, then `f x = y`. -/
theorem app_eq {f x y : V} (S : IsSet E (AppP E f x)) (h : ∀ y', InG E f x y' ↔ y' = y) :
    mk E (AppP E f x) = y :=
  Z.ext _ _ fun z => by
    rw [mem_mk S]
    exact ⟨fun ⟨y', h1, h2⟩ => (h y').1 h1 ▸ h2, fun hz => ⟨y, (h y).2 rfl, hz⟩⟩

theorem fst_eq {x y : V} (S : IsSet E (FstP E (Pr E x y))) : mk E (FstP E (Pr E x y)) = x :=
  Z.ext _ _ fun z => by
    rw [mem_mk S]
    constructor
    · rintro ⟨x', y', h, hz⟩; exact (Pr_inj Z ((isPair_iff Z).1 h)).1 ▸ hz
    · exact fun hz => ⟨x, y, (isPair_iff Z).2 rfl, hz⟩

theorem snd_eq {x y : V} (S : IsSet E (SndP E (Pr E x y))) : mk E (SndP E (Pr E x y)) = y :=
  Z.ext _ _ fun z => by
    rw [mem_mk S]
    constructor
    · rintro ⟨x', y', h, hz⟩; exact (Pr_inj Z ((isPair_iff Z).1 h)).2 ▸ hz
    · exact fun hz => ⟨x, y, (isPair_iff Z).2 rfl, hz⟩

theorem mem_one {z} : E z (mk E (IsEmp E)) ↔ z = emp E := by
  rw [mem_mk (ok_one (u := z) Z fun _ => z).1, isEmp_iff Z]
theorem mem_two {z} : E z (mk E (TwoP E)) ↔ ∀ w, E w z → w = emp E := by
  rw [mem_mk (ok_two (u := z) Z fun _ => z).1]; simp only [TwoP, isEmp_iff Z]
theorem emp_two : E (emp E) (mk E (TwoP E)) := (mem_two Z).2 fun w h => (not_mem_emp Z w h).elim
theorem one_two : E (mk E (IsEmp E)) (mk E (TwoP E)) := (mem_two Z).2 fun _ => (mem_one Z).1
theorem inh_one : Inh E (mk E (IsEmp E)) := ⟨_, (mem_one Z).2 rfl⟩
theorem not_inh_emp : ¬ Inh E (emp E) := fun ⟨w, h⟩ => not_mem_emp Z w h

/-- Truth values are `∅` and `{∅}`. -/
theorem two_cases {c} (h : E c (mk E (TwoP E))) :
    (Inh E c ∧ c = mk E (IsEmp E)) ∨ (¬ Inh E c ∧ c = emp E) := by
  rw [mem_two Z] at h
  by_cases k : Inh E c
  · refine .inl ⟨k, Z.ext _ _ fun z => ?_⟩
    obtain ⟨w, hw⟩ := k
    rw [mem_one Z]
    exact ⟨h z, fun e => by rw [e, ← h w hw]; exact hw⟩
  · exact .inr ⟨k, (isEmp_iff Z).1 fun z hz => k ⟨z, hz⟩⟩

theorem ite_t {c t e : V} (S : IsSet E (IteP E c t e)) (h : Inh E c) : mk E (IteP E c t e) = t :=
  Z.ext _ _ fun z => by rw [mem_mk S]; simp [IteP, h]
theorem ite_f {c t e : V} (S : IsSet E (IteP E c t e)) (h : ¬ Inh E c) : mk E (IteP E c t e) = e :=
  Z.ext _ _ fun z => by rw [mem_mk S]; simp [IteP, h]

section
variable {a : V} {F G : V → V}
omit [Nonempty V]
omit Z in
theorem PiP_congr (h : ∀ x, E x a → F x = G x) : PiP E a F = PiP E a G := by
  funext f
  have : ∀ z, (∃ x, E x a ∧ ∃ y, E y (F x) ∧ IsPair E z x y) ↔
      (∃ x, E x a ∧ ∃ y, E y (G x) ∧ IsPair E z x y) := fun z =>
    exists_congr fun x => and_congr_right fun hx => by rw [h x hx]
  simp only [PiP, this]
omit Z in
theorem SigP_congr (h : ∀ x, E x a → F x = G x) : SigP E a F = SigP E a G := by
  funext z; exact propext (exists_congr fun x => and_congr_right fun hx => by rw [h x hx])
omit Z in
theorem LamP_congr (h : ∀ x, E x a → F x = G x) : LamP E a F = LamP E a G := by
  funext z; exact propext (exists_congr fun x => and_congr_right fun hx => by rw [h x hx])
omit Z in
theorem AllP_congr (h : ∀ x, E x a → F x = G x) : AllP E a F = AllP E a G := by
  funext z
  exact propext (and_congr_right fun _ => forall_congr' fun x => forall_congr' fun hx => by rw [h x hx])
end

/-! ### The universe is closed -/

section
variable (U : GU E u)
include U

theorem emp_u : E (emp E) u := by
  obtain ⟨w, hw, ⟨e, he, h⟩, _⟩ := U.inf
  exact (isEmp_iff Z).1 h ▸ U.trans w hw e he

theorem one_u : E (mk E (IsEmp E)) u := by
  obtain ⟨p, hp, _, _, _⟩ := (clo_univ Z U).up _ _ (emp_u Z U) (emp_u Z U)
  exact (clo_univ Z U).sub p hp _ fun z hz => by rw [(mem_one Z).1 hz]; assumption

/-- A subset of `{∅}` is in the universe. -/
theorem sub_one_u {a} (h : ∀ z, E z a → IsEmp E z) : E a u :=
  (clo_univ Z U).sub _ (one_u Z U) a fun z hz => (mem_one Z).2 ((isEmp_iff Z).1 (h z hz))

theorem two_u : E (mk E (TwoP E)) u := by
  obtain ⟨p, hp, h⟩ := (clo_univ Z U).pow _ (one_u Z U)
  exact (clo_univ Z U).sub p hp _ fun z hz =>
    (h z).2 fun w hw => (mem_one Z).2 ((mem_two Z).1 hz w hw)
end

/-! ### Trees -/

omit [Nonempty V] Z in
theorem WP_congr {a : V} {F G : V → V} (h : ∀ x, E x a → F x = G x) : WP E a F = WP E a G := by
  funext w
  have : ∀ X, ClP E a F X ↔ ClP E a G X := fun X =>
    forall_congr' fun x => forall_congr' fun hx => by rw [h x hx]
  simp only [WP, this]

/-- A function `B(a) → W` of the type theory is one of the model. -/
theorem fn_of {A B a f : Tm} {ρ : Nat → V}
    (h : E (interp E u ρ f) (interp E u ρ (.pi (B.inst a) (Tm.W A B).wk))) :
    FnP E (interp E u (cons (interp E u ρ a) ρ) B) (interp E u ρ (.W A B)) (interp E u ρ f) := by
  have := (mem_mk (ok_pi Z (B.inst a) (Tm.W A B).wk ρ (spec Z _) (spec Z _)).1 _).1 h
  simp only [interp_inst, interp_wk] at this
  exact this

/-- The step of a recursion is applied to arguments that satisfy its context: if the values `h`
on the subtrees of `sup a f` lie in `C`, then `(h, f, a, ρ)` satisfies `stepCtx A B C Γ`. -/
theorem env_step {A B C : Tm} {Γ : List Tm} {ρ : Nat → V} (S : ∀ t, Spec E u t)
    (hρ : Env E u ρ Γ) {a f h : V} (ha : E a (interp E u ρ A))
    (hf : FnP E (interp E u (cons a ρ) B) (interp E u ρ (.W A B)) f)
    (H : FunP E (interp E u (cons a ρ) B) h)
    (c : ∀ b v, InG E h b v → ∃ t, InG E f b t ∧ E v (interp E u (cons t ρ) C)) :
    Env E u (cons h (cons f (cons a ρ))) (stepCtx A B C Γ) := by
  have ef : E f (interp E u (cons a ρ) (.pi B (Tm.W A B).wk.wk)) := by
    refine (mem_mk (ok_pi Z B (Tm.W A B).wk.wk (cons a ρ) (S _) (S _)).1 _).2 ?_
    simp only [interp_wk]
    exact hf
  have eh : E h (interp E u (cons f (cons a ρ)) (.pi B.wk (atSub C))) := by
    refine (mem_mk (ok_pi Z B.wk (atSub C) (cons f (cons a ρ)) (S _) (S _)).1 _).2 ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨b, hb, v, hp⟩ := H.1 z hz
      obtain ⟨t, h1, h2⟩ := c b v ((inG_pair Z hp).2 hz)
      refine ⟨b, by rw [interp_wk]; exact hb, v, ?_, hp⟩
      obtain ⟨t0, h0⟩ := hf.2 b hb
      have ap : interp E u (cons b (cons f (cons a ρ))) (.app (.var 1) (.var 0)) = t :=
        app_eq Z (ok_app Z (.var 1) (.var 0) _ (S _) (S _)).1 fun y' =>
          (h0 y').trans (by rw [(h0 t).1 h1])
      have e : (fun n => interp E u (cons b (cons f (cons a ρ)))
          (cons (Tm.app (.var 1) (.var 0)) (fun n => .var (n + 3)) n)) = cons t ρ := by
        funext n
        cases n with
        | zero => exact ap
        | succ n => rfl
      show E v (interp E u (cons b (cons f (cons a ρ))) (atSub C))
      rw [interp_sub, e]; exact h2
    · rw [interp_wk]; exact H.2
  exact ⟨eh, ef, ha, hρ⟩

/-- The values of a well-typed recursion have the right type. -/
theorem val_ty {A B C d : Tm} {Γ : List Tm} {ρ : Nat → V} (S : ∀ t, Spec E u t)
    (hd : ∀ ρ, Env E u ρ (stepCtx A B C Γ) → E (interp E u ρ d) (interp E u ρ (atSup C)))
    (hρ : Env E u ρ Γ) : ∀ w, E w (interp E u ρ (.W A B)) → ∀ y, Val' E u A B d ρ w y →
      E y (interp E u (cons w ρ) C) := by
  have hB := (S B).defF ρ
  have hW := mem_mk (ok_W Z A B ρ (S _) (S _)).1
  refine W_ind Z hW ⟨.all (.imp ((fVal (tr A) (tr B) (tr d)).at_ [0, 1, 2] 3)
    (.ex (.and ((tr C).at_ [0, 3, 2] 4) (.mem 1 0)))), cons u ρ, fun w => by
      simp [sat_fVal Z (S A) (S B) (S d), S C _ _]⟩ fun a ha f hf ih s hs y hy => ?_
  obtain ⟨h, H, c, rfl⟩ := val_inv Z hB hW hf hs hy
  have := hd (cons h (cons f (cons a ρ))) (env_step Z S hρ ha hf H fun b v hb => by
    obtain ⟨t, h1, h2⟩ := c b v hb
    exact ⟨t, h1, ih b t h1 v h2⟩)
  have es : (fun n => interp E u (cons h (cons f (cons a ρ)))
      (cons (Tm.sup (.var 2) (.var 1)) (fun n => .var (n + 3)) n)) = cons s ρ := by
    funext n
    cases n with
    | zero => exact Z.ext _ _ fun q => (mem_mk (sup_isSet Z a f) q).trans (hs q).symm
    | succ n => rfl
  rwa [interp_sub, es] at this

/-! ### The fundamental theorem -/

/-- **Soundness.** -/
theorem sound (U : GU E u) {Γ j} (h : Der Γ j) : ∀ ρ, Env E u ρ Γ → Val E u ρ j := by
  have S := spec (u := u) Z
  have K := clo_univ Z U
  -- instantiating a judgement in an extended context
  have ext : ∀ {ρ x A Γ}, Env E u ρ Γ → E x (interp E u ρ A) → Env E u (cons x ρ) (A :: Γ) :=
    fun h hx => ⟨hx, h⟩
  induction h with
  | @var Γ A _ _ =>
    intro ρ hρ
    have := hρ.1
    rw [← eta_cons ρ]; simpa [Val, interp] using this
  | wk _ _ _ ih => intro ρ hρ; rw [← eta_cons ρ, val_wk]; exact ih _ hρ.2
  | sub _ _ h1 h2 => intro ρ hρ; rw [val_inst]; exact h1 _ (ext hρ (h2 ρ hρ))
  | rflTy | rfl => exact fun _ _ => Eq.refl _
  | symTy _ ih | sym _ ih => exact fun ρ hρ => (ih ρ hρ).symm
  | trTy _ _ h1 h2 | tr _ _ h1 h2 => exact fun ρ hρ => (h1 ρ hρ).trans (h2 ρ hρ)
  | conv _ _ h1 h2 =>
    intro ρ hρ
    have e : interp E u ρ _ = interp E u ρ _ := h2 ρ hρ
    simp only [Val, ← e]; exact h1 ρ hρ
  | convEq _ _ h1 _ => exact h1
  | congTy _ _ _ _ _ _ _ h | cong _ _ _ _ _ _ _ h =>
    intro ρ hρ
    have e : interp E u ρ _ = interp E u ρ _ := h ρ hρ
    simp only [Val, interp_inst, e]
  | univ | el | pi | sig | id => exact fun _ _ => trivial
  | elEq _ ih => exact ih
  | empty => exact fun _ _ => emp_u Z U
  | abort _ _ _ ih => exact fun ρ hρ => (not_mem_emp Z _ (ih ρ hρ)).elim
  | exf _ ih =>
    intro ρ hρ
    have := (mem_mk (ok_all Z .prop (.var 0) ρ (S _) (S _)).1 _).1 (ih ρ hρ)
    exact (not_inh_emp Z (this.2 _ (emp_two Z))).elim
  | unit => exact fun _ _ => one_u Z U
  | star => exact fun _ _ => (mem_one Z).2 rfl
  | unitEta _ ih => exact fun ρ hρ => (mem_one Z).1 (ih ρ hρ)
  | bool | prop => exact fun _ _ => two_u Z U
  | tt => exact fun _ _ => one_two Z
  | ff => exact fun _ _ => emp_two Z
  | @ite Γ C c t e _ _ _ _ _ hc ht he =>
    intro ρ hρ
    have Si := (ok_ite Z c t e ρ (S _) (S _) (S _)).1
    have ht := ht ρ hρ
    have he := he ρ hρ
    simp only [Val, interp_inst, interp] at ht he ⊢
    rcases two_cases Z (hc ρ hρ) with ⟨i, k⟩ | ⟨i, k⟩
    · rw [ite_t Z Si i, k]; exact ht
    · rw [ite_f Z Si i, k]; exact he
  | @iteT Γ C t e => exact fun ρ _ => ite_t Z (ok_ite Z .tt t e ρ (S _) (S _) (S _)).1 (inh_one Z)
  | @iteF Γ C t e => exact fun ρ _ => ite_f Z (ok_ite Z .ff t e ρ (S _) (S _) (S _)).1 (not_inh_emp Z)
  | @piU Γ A B _ _ h1 h2 =>
    intro ρ hρ
    obtain ⟨s, hs, h⟩ := bd_pi Z K ((S B).defF ρ) (h1 ρ hρ) fun x hx => h2 _ (ext hρ hx)
    exact K.sub s hs _ fun z hz => h z ((mem_mk (ok_pi Z A B ρ (S _) (S _)).1 z).1 hz)
  | piEq _ _ h1 h2 =>
    intro ρ hρ
    simp only [Val, interp]
    rw [← show interp E u ρ _ = interp E u ρ _ from h1 ρ hρ, PiP_congr fun x hx => h2 _ (ext hρ hx)]
  | @lam Γ A B t _ _ _ ih =>
    intro ρ hρ
    have L := (ok_lam Z A t ρ (S _) (S _)).1
    refine (mem_mk (ok_pi Z A B ρ (S _) (S _)).1 _).2 ⟨fun z hz => ?_, fun x hx => ?_⟩
    · obtain ⟨x, hx, h⟩ := (mem_mk L z).1 hz
      exact ⟨x, hx, _, ih _ (ext hρ hx), h⟩
    · exact ⟨_, fun y' => (inG_lam Z L).trans (and_iff_right hx)⟩
  | lamEq _ _ h1 h2 =>
    intro ρ hρ
    simp only [Val, interp]
    rw [← show interp E u ρ _ = interp E u ρ _ from h1 ρ hρ, LamP_congr fun x hx => h2 _ (ext hρ hx)]
  | @app Γ A B f a _ _ _ _ _ _ h1 h2 =>
    intro ρ hρ
    obtain ⟨p1, p2⟩ := (mem_mk (ok_pi Z A B ρ (S _) (S _)).1 _).1 (h1 ρ hρ)
    obtain ⟨y, hy⟩ := p2 _ (h2 ρ hρ)
    simp only [Val, interp_inst, interp]
    rw [app_eq Z (ok_app Z f a ρ (S _) (S _)).1 hy]
    obtain ⟨x', _, y', hy', hp⟩ := p1 _ ((inG_iff Z).1 ((hy y).2 rfl))
    obtain ⟨e1, e2⟩ := Pr_inj Z ((isPair_iff Z).1 hp)
    rw [e1, e2]; exact hy'
  | @beta Γ A B t a _ _ _ h2 =>
    intro ρ hρ
    simp only [Val, interp_inst]
    exact app_eq Z (ok_app Z (.lam A t) a ρ (S _) (S _)).1 fun y' =>
      (inG_lam Z (ok_lam Z A t ρ (S _) (S _)).1).trans (and_iff_right (h2 ρ hρ))
  | @eta Γ A B f _ _ _ _ _ h1 =>
    intro ρ hρ
    obtain ⟨p1, p2⟩ := (mem_mk (ok_pi Z A B ρ (S _) (S _)).1 _).1 (h1 ρ hρ)
    have L := (ok_lam Z A (.app f.wk (.var 0)) ρ (S _) (S _)).1
    have val : ∀ x y, E x (interp E u ρ A) → InG E (interp E u ρ f) x y →
        interp E u (cons x ρ) (.app f.wk (.var 0)) = y := fun x y hx hy => by
      obtain ⟨y0, h0⟩ := p2 x hx
      have k := app_eq Z (ok_app Z f.wk (.var 0) (cons x ρ) (S _) (S _)).1
        (y := y0) (by simpa [interp] using h0)
      exact k.trans ((h0 y).1 hy).symm
    refine Z.ext _ _ fun z => (mem_mk L z).trans ?_
    rw [LamP_iff Z]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y0, h0⟩ := p2 x hx
      have := (h0 y0).2 rfl
      rw [val x y0 hx this]; exact (inG_iff Z).1 this
    · intro hz
      obtain ⟨x, hx, y, _, hp⟩ := p1 z hz
      have hp := (isPair_iff Z).1 hp
      refine ⟨x, hx, ?_⟩
      rw [val x y hx ((inG_iff Z).2 (hp ▸ hz))]; exact hp
  | @sigU Γ A B _ _ h1 h2 =>
    intro ρ hρ
    obtain ⟨s, hs, h⟩ := bd_sig Z K ((S B).defF ρ) (h1 ρ hρ) fun x hx => h2 _ (ext hρ hx)
    exact K.sub s hs _ fun z hz => h z ((mem_mk (ok_sig Z A B ρ (S _) (S _)).1 z).1 hz)
  | sigEq _ _ h1 h2 =>
    intro ρ hρ
    simp only [Val, interp]
    rw [← show interp E u ρ _ = interp E u ρ _ from h1 ρ hρ, SigP_congr fun x hx => h2 _ (ext hρ hx)]
  | @pair Γ A B a b _ _ _ _ h1 h2 =>
    intro ρ hρ
    have h2 := h2 ρ hρ
    simp only [Val, interp_inst] at h2
    exact (mem_mk (ok_sig Z A B ρ (S _) (S _)).1 _).2 ⟨_, h1 ρ hρ, _, h2, (isPair_iff Z).2 rfl⟩
  | @fst Γ A B p _ ih =>
    intro ρ hρ
    obtain ⟨x, hx, y, _, hp⟩ := (mem_mk (ok_sig Z A B ρ (S _) (S _)).1 _).1 (ih ρ hρ)
    have F := (ok_fst Z p ρ (S _)).1
    have hp := (isPair_iff Z).1 hp
    simp only [Val, interp]; rw [hp] at F ⊢; rw [fst_eq Z F]; exact hx
  | @snd Γ A B p _ ih =>
    intro ρ hρ
    obtain ⟨x, hx, y, hy, hp⟩ := (mem_mk (ok_sig Z A B ρ (S _) (S _)).1 _).1 (ih ρ hρ)
    have F := (ok_fst Z p ρ (S _)).1
    have G := (ok_snd Z p ρ (S _)).1
    have hp := (isPair_iff Z).1 hp
    simp only [Val, interp_inst, interp]
    rw [hp] at F G ⊢; rw [fst_eq Z F, snd_eq Z G]; exact hy
  | @fstB Γ A B a b => exact fun ρ _ => fst_eq Z (ok_fst Z (.pair a b) ρ (S _)).1
  | @sndB Γ A B a b => exact fun ρ _ => snd_eq Z (ok_snd Z (.pair a b) ρ (S _)).1
  | @sigEta Γ A B p _ ih =>
    intro ρ hρ
    obtain ⟨x, hx, y, hy, hp⟩ := (mem_mk (ok_sig Z A B ρ (S _) (S _)).1 _).1 (ih ρ hρ)
    have F := (ok_fst Z p ρ (S _)).1
    have G := (ok_snd Z p ρ (S _)).1
    have hp := (isPair_iff Z).1 hp
    simp only [Val, interp]
    rw [hp] at F G ⊢; rw [fst_eq Z F, snd_eq Z G]; rfl
  | W => exact fun _ _ => trivial
  | @WU Γ A B _ _ h1 h2 =>
    intro ρ hρ
    obtain ⟨X, hX, k, _⟩ := closed_ex Z K ((S B).defF ρ) (h1 ρ hρ) fun x hx => h2 _ (ext hρ hx)
    exact K.sub X hX _ fun z hz => (mem_mk (ok_W Z A B ρ (S _) (S _)).1 z).1 hz X k
  | WEq _ _ h1 h2 =>
    intro ρ hρ
    simp only [Val, interp]
    rw [← show interp E u ρ _ = interp E u ρ _ from h1 ρ hρ, WP_congr fun x hx => h2 _ (ext hρ hx)]
  | @sup Γ A B a f _ _ _ _ h1 h2 =>
    intro ρ hρ
    exact W_sup Z (mem_mk (ok_W Z A B ρ (S _) (S _)).1) (h1 ρ hρ) (fn_of Z (h2 ρ hρ))
      (mem_mk (sup_isSet Z _ _))
  | @wrec Γ A B C d w _ _ _ _ h1 h2 =>
    intro ρ hρ
    have hB := (S B).defF ρ
    have hW := mem_mk (ok_W Z A B ρ (S _) (S _)).1
    have hV := val_def (ρ := ρ) Z (S A) (S B) (S d)
    obtain ⟨y, hy⟩ := val_ex Z hB hW hV _ (h2 ρ hρ)
    simp only [Val, interp_inst]
    have e : interp E u ρ (.wrec A B d w) = y :=
      rec_eq Z hB hW hV (ok_wrec Z A B d w ρ (S _) (S _) (S _) (S _)).1 hy
    rw [e]
    exact val_ty Z S h1 hρ _ (h2 ρ hρ) y hy
  | @wrecEq Γ A A' B B' C d d' w _ _ _ _ _ _ _ hA hB hd hdd hw =>
    intro ρ hρ
    have hB1 := (S B).defF ρ
    have hB2 := (S B').defF ρ
    have hW1 := mem_mk (ok_W Z A B ρ (S _) (S _)).1
    have hW2 := mem_mk (ok_W Z A' B' ρ (S _) (S _)).1
    have hV1 := val_def (ρ := ρ) Z (S A) (S B) (S d)
    have hV2 := val_def (ρ := ρ) Z (S A') (S B') (S d')
    have eA : interp E u ρ A = interp E u ρ A' := hA ρ hρ
    have eB : ∀ x, E x (interp E u ρ A) → interp E u (cons x ρ) B = interp E u (cons x ρ) B' :=
      fun x hx => hB _ (ext hρ hx)
    have eW : interp E u ρ (.W A B) = interp E u ρ (.W A' B') := by
      simp only [interp]; rw [← eA, WP_congr eB]
    -- the two recursions have the same values, by induction on the tree
    have agree : ∀ w, E w (interp E u ρ (.W A B)) → ∀ y y', Val' E u A B d ρ w y →
        Val' E u A' B' d' ρ w y' → y = y' := by
      refine W_ind Z hW1 ⟨.all (.all (.imp ((fVal (tr A) (tr B) (tr d)).at_ [1, 2] 3)
        (.imp ((fVal (tr A') (tr B') (tr d')).at_ [0, 2] 3) (.eq 1 0)))), cons u ρ, fun w => by
          simp [sat_fVal Z (S _) (S _) (S _)]⟩ fun a ha f hf ih s hs y y' hy hy' => ?_
      obtain ⟨h, H, c, rfl⟩ := val_inv Z hB1 hW1 hf hs hy
      have hf' : FnP E (interp E u (cons a ρ) B') (interp E u ρ (.W A' B')) f := by
        rw [← eB a ha, ← eW]; exact hf
      obtain ⟨h', H', c', rfl⟩ := val_inv Z hB2 hW2 hf' hs hy'
      have e : h = h' := FunP.ext Z H (by rw [eB a ha]; exact H') fun b v v' i j => by
        obtain ⟨t, h1, h2⟩ := c b v i
        obtain ⟨t', h1', h2'⟩ := c' b v' j
        obtain ⟨t0, h0⟩ := hf.2 b (hf.mem h1 Z).1
        cases ((h0 t).1 h1).trans ((h0 t').1 h1').symm
        exact ih b t h1 v v' h2 h2'
      subst e
      -- the step is applied to arguments in its context, where `d ≡ d'`
      exact hdd _ (env_step Z S hρ ha hf H fun b v hb => by
        obtain ⟨t, h1, h2⟩ := c b v hb
        exact ⟨t, h1, val_ty Z S hd hρ t (hf.mem h1 Z).2 v h2⟩)
    have hw : E (interp E u ρ w) (interp E u ρ (.W A B)) := hw ρ hρ
    obtain ⟨y, hy⟩ := val_ex Z hB1 hW1 hV1 _ hw
    obtain ⟨y', hy'⟩ := val_ex Z hB2 hW2 hV2 _ (eW ▸ hw)
    have e1 : interp E u ρ (.wrec A B d w) = y :=
      rec_eq Z hB1 hW1 hV1 (ok_wrec Z A B d w ρ (S _) (S _) (S _) (S _)).1 hy
    have e2 : interp E u ρ (.wrec A' B' d' w) = y' :=
      rec_eq Z hB2 hW2 hV2 (ok_wrec Z A' B' d' w ρ (S _) (S _) (S _) (S _)).1 hy'
    exact e1.trans ((agree _ hw y y' hy hy').trans e2.symm)
  | @wrecB Γ A B C d a f _ _ _ _ _ h1 h2 h3 =>
    intro ρ hρ
    have hB := (S B).defF ρ
    have hW := mem_mk (ok_W Z A B ρ (S _) (S _)).1
    have hV := val_def (ρ := ρ) Z (S A) (S B) (S d)
    have hf := fn_of Z (h3 ρ hρ)
    have R := fun w y => rec_eq Z hB hW hV (w := w) (y := y)
    have hs := mem_mk (sup_isSet Z (interp E u ρ a) (interp E u ρ f))
    -- the value at a subtree is the value of `wrec A B d (f b)`
    have vr : ∀ b t, InG E (interp E u ρ f) b t → Val' E u A B d ρ t
        (interp E u (cons b ρ) (.wrec A.wk (B.ren (up .succ)) (d.ren (up (up (up .succ))))
          (.app f.wk (.var 0)))) := fun b t hbt => by
      obtain ⟨v, hv⟩ := val_ex Z hB hW hV t (hf.mem hbt Z).2
      obtain ⟨t0, h0⟩ := hf.2 b (hf.mem hbt Z).1
      have ap : interp E u (cons b ρ) (.app f.wk (.var 0)) = t := by
        refine app_eq Z (ok_app Z f.wk (.var 0) (cons b ρ) (S _) (S _)).1 fun y' => ?_
        rw [interp_wk]; exact (h0 y').trans (by rw [(h0 t).1 hbt])
      have e : interp E u (cons b ρ) (.wrec A.wk (B.ren (up .succ)) (d.ren (up (up (up .succ))))
          (.app f.wk (.var 0))) = interp E u (cons t ρ) (.wrec A.wk (B.ren (up .succ))
            (d.ren (up (up (up .succ)))) (.var 0)) := by
        have : ∀ x, interp E u (cons x ρ) (.var 0) = x := fun _ => Eq.refl _
        simp only [interp] at ap this ⊢
        rw [ap]
        simp only [interp_ren, cons_up, cons_succ]
        rfl
      have k := R t v (by
        have := (ok_wrec Z A.wk (B.ren (up .succ)) (d.ren (up (up (up .succ)))) (.var 0)
          (cons t ρ) (S _) (S _) (S _) (S _)).1
        simpa [interp, interp_ren, cons_up] using this) hv
      rw [e]
      have : interp E u (cons t ρ) (.wrec A.wk (B.ren (up .succ))
            (d.ren (up (up (up .succ)))) (.var 0)) = v := by
        rw [← k]; simp [interp, interp_ren, cons_up]
      rw [this]; exact hv
    have L := (ok_lam Z (B.inst a) (.wrec A.wk (B.ren (up .succ)) (d.ren (up (up (up .succ))))
      (.app f.wk (.var 0))) ρ (S _) (S _)).1
    have hd := interp_inst E u B a ρ
    have key := val_sup Z hB hW hV (h2 ρ hρ) hf hs (h := interp E u ρ (recs A B d a f))
      ⟨fun z hz => by
        obtain ⟨x, hx, h⟩ := (mem_mk L z).1 hz
        rw [hd] at hx; exact ⟨x, hx, _, h⟩, fun b hb =>
        ⟨_, fun v' => (inG_lam Z L).trans (and_iff_right (by rw [hd]; exact hb))⟩⟩
      fun b v hb => by
        obtain ⟨hb1, rfl⟩ := (inG_lam Z L).1 hb
        rw [hd] at hb1
        obtain ⟨t, ht⟩ := hf.2 b hb1
        exact ⟨t, (ht t).2 rfl, vr b t ((ht t).2 rfl)⟩
    refine (R _ _ (ok_wrec Z A B d (.sup a f) ρ (S _) (S _) (S _) (S _)).1 key).trans ?_
    rw [interp_sub]; congr 1
    funext n
    match n with
    | 0 | 1 | 2 => rfl
    | n + 3 => rfl
  | @idU Γ A a b =>
    exact fun ρ _ =>
      sub_one_u Z U fun z hz => ((mem_mk (ok_id Z A a b ρ (S _) (S _)).1 z).1 hz).1
  | @refl Γ A a =>
    exact fun ρ _ =>
      (mem_mk (ok_id Z A a a ρ (S _) (S _)).1 _).2 ⟨emp_isEmp Z, Eq.refl _⟩
  | @reflect Γ A a b p _ ih =>
    exact fun ρ hρ =>
      ((mem_mk (ok_id Z A a b ρ (S _) (S _)).1 _).1 (ih ρ hρ)).2
  | @uip Γ A a b p _ ih =>
    exact fun ρ hρ =>
      (isEmp_iff Z).1 ((mem_mk (ok_id Z A a b ρ (S _) (S _)).1 _).1 (ih ρ hρ)).1
  | plift _ ih =>
    exact fun ρ hρ => sub_one_u Z U fun z hz =>
      (isEmp_iff Z).2 ((mem_two Z).1 (ih ρ hρ) z hz)
  | @all Γ A P =>
    exact fun ρ _ => (mem_two Z).2 fun z hz =>
      (isEmp_iff Z).1 ((mem_mk (ok_all Z A P ρ (S _) (S _)).1 z).1 hz).1
  | allEq _ _ h1 h2 =>
    intro ρ hρ
    simp only [Val, interp]
    rw [← show interp E u ρ _ = interp E u ρ _ from h1 ρ hρ, AllP_congr fun x hx => h2 _ (ext hρ hx)]
  | @allI Γ A P t _ _ _ _ _ ih =>
    exact fun ρ hρ =>
      (mem_mk (ok_all Z A P ρ (S _) (S _)).1 _).2 ⟨emp_isEmp Z, fun x hx => ⟨_, ih _ (ext hρ hx)⟩⟩
  | @allE Γ A P h a _ _ _ hP h1 h2 =>
    intro ρ hρ
    obtain ⟨w, hw⟩ := ((mem_mk (ok_all Z A P ρ (S _) (S _)).1 _).1 (h1 ρ hρ)).2 _ (h2 ρ hρ)
    have := (mem_two Z).1 (hP _ (ext hρ (h2 ρ hρ))) w hw
    simp only [Val, interp, interp_inst]
    exact this ▸ hw
  | irr _ _ _ hp h1 h2 =>
    exact fun ρ hρ =>
      have k := (mem_two Z).1 (hp ρ hρ)
      (k _ (h1 ρ hρ)).trans (k _ (h2 ρ hρ)).symm

end TTinZFC
