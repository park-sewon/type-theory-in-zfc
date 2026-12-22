import TTinZFC.Sound
/-!
# The interpretation theorem

`Der Γ j → ZFC ⊢ stmt Γ j`, where `stmt Γ j` is the closed formula
`∀ U. GU(U) → ∀ γ ∈ ⟦Γ⟧. ⟦j⟧(U, γ)`.
-/

namespace TTinZFC
open Fml Classical Tm

/-- The formula for a judgement in a context of length `n`: the variables `0, …, n-1` are the
context, and `n` is the universe. -/
def body (n : Nat) : J → Fml
  | .ty A => .ex ((tr A).at_ [0, n + 1] 1)
  | .tm t A => .ex (.and ((tr t).at_ [0, n + 1] 1) (inT (tr A) 0 [n + 1] 1))
  | .eqty A B => .ex (.and ((tr A).at_ [0, n + 1] 1) ((tr B).at_ [0, n + 1] 1))
  | .eqtm t s _ => .ex (.and ((tr t).at_ [0, n + 1] 1) ((tr s).at_ [0, n + 1] 1))

/-- `∀ γ ∈ ⟦Γ⟧. φ`. -/
def close : List Tm → Fml → Fml
  | [], φ => φ
  | A :: Γ, φ => close Γ (.all (.imp (inT (tr A) 0 [Γ.length + 1] 1) φ))

/-- The translation of a judgement. -/
def stmt (Γ : List Tm) (j : J) : Fml := .all (.imp (fGU.at_ [0] 0) (close Γ (body Γ.length j)))

section
variable {V : Type _} [Nonempty V] {E : V → V → Prop} {u : V} (Z : ZF' E)

include Z

/-- At a valuation whose `n`-th entry is the universe, `body n j` says `Val`. -/
theorem sat_body (n) (ρ : Nat → V) (h : ρ n = u) (j : J) : Sat E ρ (body n j) ↔ Val E u ρ j := by
  subst h
  have S := fun t => spec (u := ρ n) Z t ρ
  cases j <;> simp [body, Val, sat_inT, S]

theorem sat_close : ∀ (Γ : List Tm) (φ : Fml) (w : Nat → V), w 0 = u →
    (Sat E w (close Γ φ) ↔ ∀ ρ, drop Γ.length ρ = w → Env E u ρ Γ → Sat E ρ φ)
  | [], φ, w, h => ⟨fun k ρ e _ => by subst e; exact k, fun k => k w rfl trivial⟩
  | A :: Γ, φ, w, h => by
    rw [close, sat_close Γ _ w h]
    have key : ∀ ρ, drop Γ.length ρ = w → ∀ x,
        (Sat E (cons x ρ) (inT (tr A) 0 [Γ.length + 1] 1) ↔ E x (interp E u ρ A)) := fun ρ e x => by
      have : ρ Γ.length = u := by rw [← h, ← e]; simp [drop]
      simp [sat_inT, this, spec (u := u) Z A ρ _]
    constructor
    · intro k ρ e hρ
      have e' : drop Γ.length (drop 1 ρ) = w := by
        rw [← e]; funext i; rfl
      have := k (drop 1 ρ) e' hρ.2 (ρ 0) ((key _ e' _).2 hρ.1)
      rwa [eta_cons] at this
    · intro k ρ e hρ x hx
      refine k (cons x ρ) ?_ ⟨(key ρ e x).1 hx, hρ⟩
      rw [← e]; funext i; simp only [drop, List.length_cons, ← Nat.add_assoc, cons_succ]

/-- What `stmt Γ j` says in a model. -/
theorem sat_stmt (Γ : List Tm) (j : J) (w : Nat → V) :
    Sat E w (stmt Γ j) ↔ ∀ u, GU E u → ∀ ρ, drop Γ.length ρ = cons u w → Env E u ρ Γ → Val E u ρ j := by
  simp only [stmt, sat_all, sat_imp, sat_at, look_cons, look_nil, sat_fGU, cons_zero]
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  rw [sat_close Z Γ _ (cons u w) rfl]
  refine forall_congr' fun ρ => forall_congr' fun e => imp_congr_right fun _ => ?_
  exact sat_body Z _ ρ (by have := congrFun e 0; simpa [drop] using this) j
end

/-- **The explicit interpretation of type theory in ZFC.** If `Γ ⊢ j` is derivable, then ZFC
proves its translation. -/
theorem interpretation {Γ j} (h : Der Γ j) : Prf ZFC [] (stmt Γ j) :=
  Prf.complete fun V E M v _ => by
    haveI : Nonempty V := ⟨v 0⟩
    have Z := (zfc_iff E).1 M
    exact (sat_stmt Z Γ j v).2 fun _ U ρ _ => sound Z U h ρ

/-- ZFC with a Grothendieck universe. -/
def ZFCU (φ : Fml) : Prop := ZFC φ ∨ φ = .ex (fGU.at_ [0] 0)

/-- **Relative consistency.** -/
theorem consistency (h : ¬ Prf ZFCU [] .bot) : ¬ ∃ t, Nonempty (Der [] (.tm t .empty)) := by
  rintro ⟨t, ⟨d⟩⟩
  refine h (Prf.complete fun V E M v _ => ?_)
  haveI : Nonempty V := ⟨v 0⟩
  have Z := (zfc_iff E).1 fun φ hφ => M φ (.inl hφ)
  obtain ⟨u, U⟩ : ∃ u, GU E u := by simpa [sat_fGU] using M _ (.inr rfl) v
  exact not_mem_emp Z _ (sound Z U d v trivial)

end TTinZFC
