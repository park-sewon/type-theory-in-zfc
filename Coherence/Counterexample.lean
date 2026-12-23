import Coherence.Soundness
/-!
# Conversion need not commute with reindexing in an `ECwF`

A model of the fields of `ECwF` in which `ConvNat` and `TmHSub` fail. The category is that of Lean
types and functions. A type over `Γ` is a flag `k : Bool`, all types are equal, and a term of any
type is a function `Γ → Bool`; reindexing is composition. Conversion between types with the same
flag is the identity, and between different flags it is `flip`: negation if `Γ` has at most one
element, and the identity otherwise. Every law of `ECwF` converts only between types with the same
flag, so it holds. But `flip` does not commute with reindexing along `Bool → PUnit`.
-/

namespace TTinZFC.Coherence.Counterexample

/-- Lean types and functions. -/
def cat : ECat.{1, 0, 0} where
  Obj := Type
  Hom X Y := X → Y
  Eq f g := PLift (f = g)
  id _ := fun x => x
  comp g f := fun x => g (f x)
  refl _ := ⟨rfl⟩
  symm h := ⟨h.down.symm⟩
  trans h h' := ⟨h.down.trans h'.down⟩
  id_comp _ := ⟨rfl⟩
  comp_id _ := ⟨rfl⟩
  assoc _ _ _ := ⟨rfl⟩
  comp_congr h h' := ⟨by rw [h.down, h'.down]⟩

open Classical in
/-- Negation if `Γ` has at most one element, the identity otherwise. -/
noncomputable def flip (Γ : Type) (t : Γ → Bool) : Γ → Bool :=
  if ∀ x y : Γ, x = y then fun x => !t x else t

theorem flip_flip (Γ : Type) (t : Γ → Bool) : flip Γ (flip Γ t) = t := by
  unfold flip
  by_cases h : ∀ x y : Γ, x = y
  · simp only [iff_true_intro h, ↓reduceIte, Bool.not_not]
  · simp only [iff_false_intro h, ↓reduceIte]

/-- Conversion from flag `k` to flag `k'`. -/
noncomputable def cv {Γ : Type} (k k' : Bool) (t : Γ → Bool) : Γ → Bool :=
  if k = k' then t else flip Γ t

theorem cv_self {Γ : Type} (k : Bool) (t : Γ → Bool) : cv k k t = t := by simp [cv]

theorem cv_cv {Γ : Type} (k k' k'' : Bool) (t : Γ → Bool) : cv k' k'' (cv k k' t) = cv k k'' t := by
  cases k <;> cases k' <;> cases k'' <;> simp [cv, flip_flip]

/-- The model. -/
noncomputable def cwf : ECwF.{1, 0, 0, 0, 0, 0} cat where
  Ty _ := Bool
  TyEq _ _ := PUnit
  Tm Γ _ := Γ → Bool
  TmEq t s := PLift (t = s)
  tyRefl _ := ⟨⟩
  tySymm _ := ⟨⟩
  tyTrans _ _ := ⟨⟩
  tmRefl _ := ⟨rfl⟩
  tmSymm h := ⟨h.down.symm⟩
  tmTrans h h' := ⟨h.down.trans h'.down⟩
  subTy k _ := k
  subTm t σ := fun x => t (σ x)
  conv {_ A B} _ t := cv A B t
  subTy_id _ := ⟨⟩
  subTy_comp _ _ _ := ⟨⟩
  subTm_id t := ⟨cv_self _ t⟩
  subTm_comp t _ _ := ⟨cv_self _ _⟩
  conv_refl _ t := ⟨cv_self _ t⟩
  conv_trans _ _ t := ⟨cv_cv _ _ _ t⟩
  conv_congr _ := fun h => ⟨by rw [h.down]⟩
  subTy_congr _ _ := ⟨⟩
  subTm_congr h eσ := ⟨by obtain ⟨rfl⟩ := h; obtain ⟨rfl⟩ := eσ; exact cv_self _ _⟩
  one := PUnit
  bang _ := fun _ => ⟨⟩
  bang_uniq _ := ⟨rfl⟩
  ext Γ _ := Γ × Bool
  p _ := Prod.fst
  q _ := Prod.snd
  pair σ a := fun x => (σ x, a x)
  p_pair _ _ := ⟨rfl⟩
  q_pair _ a := ⟨cv_self _ a⟩
  pair_pq _ := ⟨rfl⟩
  pair_comp _ _ _ := ⟨by funext x; simp [cat, cv]⟩
  pair_congr eσ h := ⟨by obtain ⟨rfl⟩ := eσ; obtain ⟨h⟩ := h; subst h; funext x; simp [cv]⟩

/-- **Conversion does not commute with reindexing** in this model: for `t := true` over `PUnit`,
converted from flag `false` to `true`, and `σ : Bool → PUnit`. -/
theorem not_convNat : ConvNat cwf → False := fun n => by
  have h := (n (X := PUnit) (Y := Bool) (A := false) (B := true) ⟨⟩ (fun _ => true)
    (fun _ => ⟨⟩)).down
  have hb : ¬ ∀ x y : Bool, x = y := fun h => Bool.noConfusion (h true false)
  have := congrFun h true
  simp [cwf, cat, cv, flip, hb] at this

/-- **Reindexing does not preserve the equality of terms of equal types** in this model. -/
theorem not_tmHSub : TmHSub cwf → False := fun h => not_convNat (convNat_of_tmHSub h)

end TTinZFC.Coherence.Counterexample
