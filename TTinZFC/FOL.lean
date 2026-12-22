/-!
# First-order logic of one binary relation, with equality

Formulas are de Bruijn. The only terms are variables, so substitution is renaming.
Contents: syntax, Tarski semantics, natural deduction, soundness, completeness.
-/

namespace TTinZFC

/-- `cons a v` is the sequence `a, v 0, v 1, …`. -/
def cons {α : Type _} (a : α) (v : Nat → α) : Nat → α
  | 0 => a
  | n + 1 => v n

inductive Fml where
  | mem (i j : Nat)
  | eq (i j : Nat)
  | bot
  | imp (φ ψ : Fml)
  | all (φ : Fml)
  deriving DecidableEq, Repr

namespace Fml

abbrev neg (φ : Fml) := imp φ bot
def and (φ ψ : Fml) := neg (imp φ (neg ψ))
def or (φ ψ : Fml) := imp (neg φ) ψ
def iff (φ ψ : Fml) := and (imp φ ψ) (imp ψ φ)
def ex (φ : Fml) := neg (all (neg φ))

/-- Renaming under a binder. -/
def up (r : Nat → Nat) : Nat → Nat := cons 0 fun n => r n + 1

def ren : (Nat → Nat) → Fml → Fml
  | r, mem i j => mem (r i) (r j)
  | r, eq i j => eq (r i) (r j)
  | _, bot => bot
  | r, imp φ ψ => imp (ren r φ) (ren r ψ)
  | r, all φ => all (ren (up r) φ)

/-- `φ[j]`: variable `0` becomes `j`. -/
abbrev inst (φ : Fml) (j : Nat) : Fml := φ.ren (cons j id)

/-- All free variables are below `bd φ`. -/
def bd : Fml → Nat
  | mem i j => max i j + 1
  | eq i j => max i j + 1
  | bot => 0
  | imp φ ψ => max φ.bd ψ.bd
  | all φ => φ.bd - 1

theorem ren_congr {r s : Nat → Nat} (φ : Fml) (h : ∀ i, i < φ.bd → r i = s i) :
    φ.ren r = φ.ren s := by
  induction φ generalizing r s with
  | mem i j => simp only [bd] at h; simp only [ren]; rw [h i (by omega), h j (by omega)]
  | eq i j => simp only [bd] at h; simp only [ren]; rw [h i (by omega), h j (by omega)]
  | bot => rfl
  | imp φ ψ h1 h2 =>
    simp only [bd] at h
    simp only [ren]; rw [h1 fun i hi => h i (by omega), h2 fun i hi => h i (by omega)]
  | all φ ih =>
    simp only [bd] at h
    simp only [ren]
    rw [ih]
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp only [up, cons]; rw [h i (by omega)]

theorem up_id : up id = id := by funext n; cases n <;> rfl

theorem ren_id (φ : Fml) : φ.ren id = φ := by
  induction φ with
  | all φ ih => simp only [ren, up_id, ih]
  | imp φ ψ h1 h2 => simp only [ren, h1, h2]
  | _ => rfl

theorem ren_ren (φ : Fml) (r s : Nat → Nat) : (φ.ren r).ren s = φ.ren fun n => s (r n) := by
  induction φ generalizing r s with
  | all φ ih =>
    simp only [ren, ih]; congr 2; funext n; cases n <;> rfl
  | imp φ ψ h1 h2 => simp only [ren, h1, h2]
  | _ => rfl

end Fml

open Fml

/-! ### Semantics -/

section
variable {V : Type _} (E : V → V → Prop)

def Sat : (Nat → V) → Fml → Prop
  | v, .mem i j => E (v i) (v j)
  | v, .eq i j => v i = v j
  | _, .bot => False
  | v, .imp φ ψ => Sat v φ → Sat v ψ
  | v, .all φ => ∀ x, Sat (cons x v) φ

theorem sat_ren (v : Nat → V) (r : Nat → Nat) (φ : Fml) :
    Sat E v (φ.ren r) ↔ Sat E (fun n => v (r n)) φ := by
  induction φ generalizing v r with
  | all φ ih =>
    refine forall_congr' fun x => ?_
    rw [ih]
    have : (fun n => cons x v (up r n)) = cons x fun n => v (r n) := by
      funext n; cases n <;> rfl
    rw [this]
  | imp φ ψ h1 h2 => simp only [ren, Sat, h1, h2]
  | _ => exact Iff.rfl

/-- A structure is a model if the axioms hold under every valuation:
free variables of an axiom are read universally. -/
def Models (T : Fml → Prop) : Prop := ∀ φ, T φ → ∀ v, Sat E v φ
end

/-! ### Natural deduction -/

/-- `Prf T Γ φ`: `φ` is derivable from the axioms `T` and the hypotheses `Γ`. -/
inductive Prf (T : Fml → Prop) : List Fml → Fml → Prop where
  | ax {Γ φ} (r : Nat → Nat) : T φ → Prf T Γ (φ.ren r)
  | hyp {Γ φ} : φ ∈ Γ → Prf T Γ φ
  | impI {Γ φ ψ} : Prf T (φ :: Γ) ψ → Prf T Γ (.imp φ ψ)
  | impE {Γ φ ψ} : Prf T Γ (.imp φ ψ) → Prf T Γ φ → Prf T Γ ψ
  | raa {Γ φ} : Prf T (neg φ :: Γ) .bot → Prf T Γ φ
  | allI {Γ φ} : Prf T (Γ.map (ren Nat.succ)) φ → Prf T Γ (.all φ)
  | allE {Γ φ} (j : Nat) : Prf T Γ (.all φ) → Prf T Γ (φ.inst j)
  | eqI {Γ} (i : Nat) : Prf T Γ (.eq i i)
  | eqE {Γ i j} (φ : Fml) : Prf T Γ (.eq i j) → Prf T Γ (φ.inst i) → Prf T Γ (φ.inst j)

theorem sat_inst {V : Type _} (E : V → V → Prop) (v : Nat → V) (φ : Fml) (j : Nat) :
    Sat E v (φ.inst j) ↔ Sat E (cons (v j) v) φ := by
  rw [sat_ren]
  have : (fun n => v (cons j id n)) = cons (v j) v := by funext n; cases n <;> rfl
  rw [this]

theorem Prf.sound {T : Fml → Prop} {Γ φ} (h : Prf T Γ φ) {V : Type _} {E : V → V → Prop}
    (M : Models E T) : ∀ v, (∀ ψ ∈ Γ, Sat E v ψ) → Sat E v φ := by
  induction h with
  | ax r h => intro v _; rw [sat_ren]; exact M _ h _
  | hyp h => intro v hv; exact hv _ h
  | impI _ ih =>
    intro v hv hφ
    exact ih v fun ψ hψ => by
      cases hψ with
      | head => exact hφ
      | tail _ h => exact hv _ h
  | impE _ _ h1 h2 => intro v hv; exact h1 v hv (h2 v hv)
  | raa _ ih =>
    intro v hv
    refine Classical.byContradiction fun hn => ih v fun ψ hψ => ?_
    cases hψ with
    | head => exact hn
    | tail _ h => exact hv _ h
  | allI _ ih =>
    intro v hv x
    refine ih _ fun ψ hψ => ?_
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hψ
    rw [sat_ren]; exact hv _ hχ
  | allE j _ ih => intro v hv; rw [sat_inst]; exact ih v hv _
  | eqI i => intro v _; exact rfl
  | eqE φ _ _ h1 h2 =>
    intro v hv
    have e : v _ = v _ := h1 v hv
    have := h2 v hv
    rw [sat_inst] at this ⊢
    rwa [← e]

/-! ### Completeness, by Henkin's construction with variables as witnesses -/

namespace Prf
variable {T : Fml → Prop}

theorem weak {Γ Δ : List Fml} {φ} (h : Prf T Γ φ) (s : ∀ ψ ∈ Γ, ψ ∈ Δ) : Prf T Δ φ := by
  induction h generalizing Δ with
  | ax r h => exact .ax r h
  | hyp h => exact .hyp (s _ h)
  | impI _ ih => exact .impI (ih fun ψ h => by
      cases h with
      | head => exact .head _
      | tail _ h => exact .tail _ (s _ h))
  | impE _ _ h1 h2 => exact .impE (h1 s) (h2 s)
  | raa _ ih => exact .raa (ih fun ψ h => by
      cases h with
      | head => exact .head _
      | tail _ h => exact .tail _ (s _ h))
  | allI _ ih => exact .allI (ih fun ψ h => by
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 h
      exact List.mem_map.2 ⟨χ, s _ hχ, rfl⟩)
  | allE j _ ih => exact .allE j (ih s)
  | eqI i => exact .eqI i
  | eqE φ _ _ h1 h2 => exact .eqE φ (h1 s) (h2 s)

theorem inst_ren (φ : Fml) (r : Nat → Nat) (j : Nat) :
    (φ.inst j).ren r = (φ.ren (up r)).inst (r j) := by
  show (φ.ren _).ren r = (φ.ren _).ren _
  rw [ren_ren, ren_ren]; congr 1; funext n; cases n <;> rfl

theorem rename {Γ φ} (h : Prf T Γ φ) (r : Nat → Nat) : Prf T (Γ.map (ren r)) (φ.ren r) := by
  induction h generalizing r with
  | ax s h => rw [ren_ren]; exact .ax _ h
  | hyp h => exact .hyp (List.mem_map.2 ⟨_, h, rfl⟩)
  | impI _ ih => exact .impI (ih r)
  | impE _ _ h1 h2 => exact .impE (h1 r) (h2 r)
  | raa _ ih => exact .raa (ih r)
  | @allI Γ φ _ ih =>
    refine .allI ?_
    have := ih (up r)
    rw [List.map_map] at this ⊢
    have e : (ren (up r) ∘ ren Nat.succ) = (ren Nat.succ ∘ ren r) := by
      funext ψ; simp only [Function.comp, ren_ren]; rfl
    rwa [e] at this
  | allE j _ ih => rw [inst_ren]; exact .allE _ (ih r)
  | eqI i => exact .eqI _
  | eqE φ _ _ h1 h2 =>
    have := h2 r
    rw [inst_ren] at this ⊢
    exact .eqE _ (h1 r) this

/-- Generalization on a variable that is fresh for the hypotheses and the formula. -/
theorem gen {Γ : List Fml} {φ : Fml} {c : Nat} (h : Prf T Γ (φ.inst c))
    (hΓ : ∀ ψ ∈ Γ, ψ.bd ≤ c) (hφ : φ.bd ≤ c + 1) : Prf T Γ (.all φ) := by
  refine .allI ?_
  have := h.rename fun n => if n = c then 0 else n + 1
  have e1 : Γ.map (ren fun n => if n = c then 0 else n + 1) = Γ.map (ren Nat.succ) :=
    List.map_congr_left fun ψ hψ => ren_congr ψ fun i hi => by
      have := hΓ ψ hψ
      show (if i = c then 0 else i + 1) = i + 1
      split <;> omega
  have e2 : (φ.inst c).ren (fun n => if n = c then 0 else n + 1) = φ := by
    rw [ren_ren]
    refine (ren_congr (s := id) φ fun i hi => ?_).trans (ren_id φ)
    cases i with
    | zero => simp [cons]
    | succ i =>
      show (if i = c then 0 else i + 1) = i + 1
      split <;> omega
  rwa [e1, e2] at this

theorem exf {Γ φ} (h : Prf T Γ .bot) : Prf T Γ φ := .raa (h.weak fun _ h => .tail _ h)

theorem cut {Γ φ ψ} (h : Prf T (φ :: Γ) ψ) (h' : Prf T Γ φ) : Prf T Γ ψ := .impE (.impI h) h'
end Prf

namespace Henkin
variable (T : Fml → Prop)

/-- A finite list containing every formula of height and variables below `n`, eventually. -/
def forms : Nat → List Fml
  | 0 => []
  | n + 1 =>
    .bot :: ((List.range n).flatMap fun i => (List.range n).flatMap fun j => [.mem i j, .eq i j])
      ++ ((forms n).flatMap fun φ => .all φ :: (forms n).map (.imp φ))

theorem forms_mono {n m} (h : n ≤ m) : ∀ φ ∈ forms n, φ ∈ forms m := by
  have step : ∀ n, ∀ φ ∈ forms n, φ ∈ forms (n + 1) := by
    intro n
    induction n with
    | zero => intro φ h; cases h
    | succ n ih =>
      intro φ h
      rw [forms] at h ⊢
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.mem_range, List.mem_map, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | ⟨i, hi, j, hj, h⟩ | ⟨a, ha, h | ⟨b, hb, h⟩⟩
      · exact .inl h
      · exact .inr (.inl ⟨i, by omega, j, by omega, h⟩)
      · exact .inr (.inr ⟨a, ih _ ha, .inl h⟩)
      · exact .inr (.inr ⟨a, ih _ ha, .inr ⟨b, ih _ hb, h⟩⟩)
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun φ h => step _ _ (ih φ h)

theorem mem_forms (φ : Fml) : ∃ n, φ ∈ forms n := by
  induction φ with
  | bot => exact ⟨1, by simp [forms]⟩
  | mem i j => exact ⟨max i j + 2, by
      simp only [forms, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.mem_range]
      exact .inr (.inl ⟨i, by omega, j, by omega, by simp⟩)⟩
  | eq i j => exact ⟨max i j + 2, by
      simp only [forms, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.mem_range]
      exact .inr (.inl ⟨i, by omega, j, by omega, by simp⟩)⟩
  | all φ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, by simp only [forms, List.mem_append, List.mem_flatMap]; exact .inr ⟨φ, h, by simp⟩⟩
  | imp φ ψ h1 h2 =>
    obtain ⟨n, h1⟩ := h1
    obtain ⟨m, h2⟩ := h2
    refine ⟨max n m + 1, ?_⟩
    simp only [forms, List.mem_append, List.mem_flatMap]
    exact .inr ⟨φ, forms_mono (by omega) _ h1, .tail _ (List.mem_map.2
      ⟨ψ, forms_mono (by omega) _ h2, rfl⟩)⟩

def fresh : List Fml → Nat
  | [] => 0
  | φ :: Γ => max φ.bd (fresh Γ)

theorem le_fresh : ∀ {Γ : List Fml} {φ}, φ ∈ Γ → φ.bd ≤ fresh Γ
  | _ :: Γ, _, .head _ => by simp only [fresh]; omega
  | _ :: Γ, _, .tail _ h => by have := le_fresh h; simp only [fresh]; omega

/-- The witness added with `¬ ∀ χ`. -/
def wit (c : Nat) : Fml → List Fml
  | .imp (.all χ) .bot => [neg (χ.inst c)]
  | _ => []

open Classical in
noncomputable def step (Δ : List Fml) (ψ : Fml) : List Fml :=
  if Prf T (ψ :: Δ) .bot then Δ else wit (fresh (ψ :: Δ)) ψ ++ ψ :: Δ

theorem step_sub (Δ ψ) : ∀ φ ∈ Δ, φ ∈ step T Δ ψ := by
  intro φ h; unfold step; split
  · exact h
  · exact List.mem_append_right _ (.tail _ h)

theorem step_con {Δ ψ} (h : ¬ Prf T Δ .bot) : ¬ Prf T (step T Δ ψ) .bot := by
  unfold step; split
  · exact h
  · rename_i h'
    unfold wit; split
    · rename_i χ
      intro hb
      refine h' (.impE (.hyp (.head _)) (.gen (c := fresh (neg (.all χ) :: Δ)) (.raa hb)
        (fun ψ hψ => le_fresh hψ) ?_))
      have := le_fresh (Γ := neg (.all χ) :: Δ) (.head _)
      simp only [bd] at this
      omega
    · exact h'

variable (Γ₀ : List Fml)

noncomputable def stage : Nat → List Fml
  | 0 => Γ₀
  | n + 1 => (forms n).foldl (step T) (stage n)

theorem foldl_sub : ∀ (l : List Fml) (Δ), ∀ φ ∈ Δ, φ ∈ l.foldl (step T) Δ
  | [], _, _, h => h
  | ψ :: l, Δ, φ, h => foldl_sub l _ φ (step_sub T Δ ψ φ h)

theorem foldl_con : ∀ (l : List Fml) {Δ}, ¬ Prf T Δ .bot → ¬ Prf T (l.foldl (step T) Δ) .bot
  | [], _, h => h
  | _ :: l, _, h => foldl_con l (step_con T h)

theorem foldl_step : ∀ (l : List Fml) (Δ), ∀ ψ ∈ l, ∃ Δ', (∀ φ ∈ Δ', φ ∈ l.foldl (step T) Δ) ∧
    ∀ φ ∈ step T Δ' ψ, φ ∈ l.foldl (step T) Δ
  | ψ :: l, Δ, _, .head _ =>
    ⟨Δ, fun φ h => foldl_sub T l _ φ (step_sub T Δ ψ φ h), fun φ h => foldl_sub T l _ φ h⟩
  | _ :: l, _, _, .tail _ h => foldl_step l _ _ h

theorem stage_mono {n m} (h : n ≤ m) : ∀ φ ∈ stage T Γ₀ n, φ ∈ stage T Γ₀ m := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun φ h => foldl_sub T _ _ φ (ih φ h)

/-- The Henkin theory. -/
def Th (φ : Fml) : Prop := ∃ n, Prf T (stage T Γ₀ n) φ

variable {T Γ₀}

theorem Th.mp {φ ψ} : Th T Γ₀ (.imp φ ψ) → Th T Γ₀ φ → Th T Γ₀ ψ
  | ⟨n, h⟩, ⟨m, h'⟩ => ⟨max n m, .impE (h.weak (stage_mono T Γ₀ (by omega)))
      (h'.weak (stage_mono T Γ₀ (by omega)))⟩

theorem Th.of {φ} (h : ∀ Δ, Prf T Δ φ) : Th T Γ₀ φ := ⟨0, h _⟩

theorem not_bot (h : ¬ Prf T Γ₀ .bot) : ¬ Th T Γ₀ .bot := by
  rintro ⟨n, hn⟩
  induction n with
  | zero => exact h hn
  | succ n ih => exact foldl_con T _ (fun h => ih h) hn

/-- Every formula is decided, and a false universal has a counterexample. -/
theorem decide (ψ : Fml) : Th T Γ₀ (neg ψ) ∨
    (Th T Γ₀ ψ ∧ ∀ χ, ψ = neg (.all χ) → ∃ c, Th T Γ₀ (neg (χ.inst c))) := by
  obtain ⟨n, hn⟩ := mem_forms ψ
  obtain ⟨Δ, h1, h2⟩ := foldl_step T (forms n) (stage T Γ₀ n) ψ hn
  unfold step at h2
  split at h2
  · rename_i h; exact .inl ⟨n + 1, .impI (h.weak fun φ hφ => by
      cases hφ with
      | head => exact .head _
      | tail _ h => exact .tail _ (h1 _ h))⟩
  · refine .inr ⟨⟨n + 1, .hyp (h2 _ (List.mem_append_right _ (.head _)))⟩, ?_⟩
    rintro χ rfl
    exact ⟨_, n + 1, .hyp (h2 _ (List.mem_append_left _ (.head _)))⟩

theorem th_imp {φ ψ} :
    Th T Γ₀ (.imp φ ψ) ↔ (Th T Γ₀ φ → Th T Γ₀ ψ) := by
  refine ⟨Th.mp, fun h => ?_⟩
  rcases decide (T := T) (Γ₀ := Γ₀) φ with ⟨n, hn⟩ | ⟨h1, _⟩
  · exact ⟨n, .impI (.exf (.impE (hn.weak fun _ h => .tail _ h) (.hyp (.head _))))⟩
  · obtain ⟨n, hn⟩ := h h1
    exact ⟨n, .impI (hn.weak fun _ h => .tail _ h)⟩

theorem th_all (hb : ¬ Th T Γ₀ .bot) {φ} :
    Th T Γ₀ (.all φ) ↔ ∀ j, Th T Γ₀ (φ.inst j) := by
  refine ⟨fun ⟨n, h⟩ j => ⟨n, .allE j h⟩, fun h => ?_⟩
  rcases decide (T := T) (Γ₀ := Γ₀) (neg (.all φ)) with ⟨n, hn⟩ | ⟨_, h2⟩
  · exact ⟨n, .raa (.impE (hn.weak fun _ h => .tail _ h) (.hyp (.head _)))⟩
  · obtain ⟨c, hc⟩ := h2 φ rfl
    exact absurd (hc.mp (h c)) hb

theorem th_eqE {i j} (φ : Fml) (h : Th T Γ₀ (.eq i j)) (h' : Th T Γ₀ (φ.inst i)) :
    Th T Γ₀ (φ.inst j) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  exact ⟨max n m, .eqE φ (h.weak (stage_mono T Γ₀ (by omega)))
    (h'.weak (stage_mono T Γ₀ (by omega)))⟩

variable (T Γ₀) in
def setoid : Setoid Nat where
  r i j := Th T Γ₀ (.eq i j)
  iseqv :=
    have symm : ∀ {i j}, Th T Γ₀ (.eq i j) → Th T Γ₀ (.eq j i) := fun {i _} h =>
      th_eqE (.eq 0 (i + 1)) h (.of fun _ => .eqI i)
    ⟨fun i => .of fun _ => .eqI i, symm, fun {i _ _} h h' => th_eqE (.eq (i + 1) 0) h' h⟩

variable (T Γ₀) in
/-- The term model: variables modulo provable equality. -/
abbrev Mdl := Quotient (setoid T Γ₀)

variable (T Γ₀) in
def rel : Mdl T Γ₀ → Mdl T Γ₀ → Prop :=
  Quotient.lift₂ (fun i j => Th T Γ₀ (.mem i j)) fun i j i' j' (hi : Th _ _ _) (hj : Th _ _ _) =>
    propext ⟨fun h => th_eqE (.mem (i' + 1) 0) hj (th_eqE (.mem 0 (j + 1)) hi h),
      fun h => th_eqE (.mem (i + 1) 0) ((setoid T Γ₀).symm hj)
        (th_eqE (.mem 0 (j' + 1)) ((setoid T Γ₀).symm hi) h)⟩

theorem truth (hb : ¬ Th T Γ₀ .bot) (φ : Fml) (r : Nat → Nat) :
    Sat (rel T Γ₀) (fun n => Quotient.mk _ (r n)) φ ↔ Th T Γ₀ (φ.ren r) := by
  induction φ generalizing r with
  | mem i j => exact Iff.rfl
  | eq i j => exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  | bot => exact ⟨False.elim, hb⟩
  | imp φ ψ h1 h2 => simp only [Sat, ren, th_imp, h1, h2]
  | all φ ih =>
    simp only [Sat, ren, th_all hb]
    have key : ∀ j, Sat (rel T Γ₀) (cons (Quotient.mk _ j) fun n => Quotient.mk _ (r n)) φ ↔
        Th T Γ₀ ((φ.ren (up r)).inst j) := fun j => by
      have e1 : (cons (Quotient.mk (setoid T Γ₀) j) fun n => Quotient.mk _ (r n)) =
          fun n => Quotient.mk _ (cons j r n) := by funext n; cases n <;> rfl
      have e2 : (φ.ren (up r)).inst j = φ.ren (cons j r) := by
        show (φ.ren _).ren _ = _
        rw [ren_ren]; congr 1; funext n; cases n <;> rfl
      rw [e1, e2]; exact ih _
    exact ⟨fun h j => (key j).1 (h _), fun h x => Quotient.inductionOn x fun j => (key j).2 (h j)⟩

end Henkin

/-- **Completeness.** Models in `Type` suffice, since the language is countable. -/
theorem Prf.complete {T : Fml → Prop} {Γ : List Fml} {φ : Fml}
    (h : ∀ (V : Type) (E : V → V → Prop), Models E T → ∀ v, (∀ ψ ∈ Γ, Sat E v ψ) → Sat E v φ) :
    Prf T Γ φ := by
  refine Classical.byContradiction fun hn => ?_
  have hb : ¬ Henkin.Th T (neg φ :: Γ) .bot := Henkin.not_bot fun h => hn (.raa h)
  have tr := fun ψ => Henkin.truth hb ψ id
  simp only [ren_id] at tr
  have hφ := h _ (Henkin.rel T (neg φ :: Γ)) (fun ψ hψ v => ?_) _
    fun ψ hψ => (tr ψ).2 ⟨0, .hyp (.tail _ hψ)⟩
  · exact hb (Henkin.Th.mp ⟨0, .hyp (.head _)⟩ ((tr φ).1 hφ))
  · have : ∃ r : Nat → Nat, v = fun n => Quotient.mk _ (r n) :=
      ⟨fun n => (v n).exists_rep.choose, funext fun n => (v n).exists_rep.choose_spec.symm⟩
    obtain ⟨r, rfl⟩ := this
    exact (Henkin.truth hb ψ r).2 (.of fun _ => .ax r hψ)

end TTinZFC
