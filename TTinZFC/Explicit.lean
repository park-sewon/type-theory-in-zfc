import TTinZFC.Main
import TTinZFC.Build
/-!
# Explicit ZFC proofs from derivations

`translate` turns a derivation of the fragment `InFrag` into a ZFC proof term of `stmt Γ j`,
without completeness and without models. For now the fragment is `⊢ ⋆ : 1` only.

The proof is made of named lemmas:
* for each term `t`, `t.ex : ∃y. ⟦t⟧(y)` and `t.uniq : ∀y y'. ⟦t⟧(y) → ⟦t⟧(y') → y = y'`; the
  universe is variable `0`, and the context starts at `1`;
* for each rule, a lemma whose statement is the rule's `stmt`.
-/

namespace TTinZFC
open Fml B

/-- `∃y. ⟦t⟧(y)`. -/
def fEx (t : Tm) : Fml := .ex (tr t)
/-- `∀y y'. ⟦t⟧(y) → ⟦t⟧(y') → y = y'`. -/
def fUniq (t : Tm) : Fml :=
  .all (.all (.imp ((tr t).at_ [1, 2] 3) (.imp ((tr t).at_ [0, 2] 3) (.eq 1 0))))

/-- `z = ∅`. -/
private abbrev isEmp (z : Nat) : Fml := .all (.neg (.mem 0 (z + 1)))

/-- `⋆ = {z | ⊥}` exists: separation with `⊥`, from any set. -/
def starEx : B :=
  -- `e`: `∀z. z ∈ e ↔ z ∈ x ∧ ⊥`
  exE (ax (.sep .bot) [0]) <|
  exI (tr .star) 0 <| allI <| iffI
    (impI (.mem 0 1) (andR (iffMp (allE 0 (hy 1)) (hy 0))))
    (impI .bot (efq (.mem 0 1) (hy 0)))

/-- `⋆` is unique: extensionality. -/
def starUniq : B :=
  allI <| allI <| impI ((tr .star).at_ [1, 2] 3) <| impI ((tr .star).at_ [0, 2] 3) <|
  impE (ax .ext [1, 0]) <| allI <| iffI
    (impI (.mem 0 2) (efq (.mem 0 1) (iffMp (allE 0 (hy 2)) (hy 0))))
    (impI (.mem 0 1) (efq (.mem 0 2) (iffMp (allE 0 (hy 1)) (hy 0))))

/-- `1 = {z | z = ∅}` exists: it is `{e, e}` for the empty set `e`. -/
def unitEx : B :=
  -- `e`: `∀z. z ∈ e ↔ ⊥`
  exE (use "star.ex" [0]) <|
  -- `o`: `∀z. z ∈ o ↔ z = e ∨ z = e`
  exE (ax .pair [0, 0]) <|
  exI (tr .unit) 0 <| allI <| iffI
    -- `z ∈ o → z = ∅`: `z = e`, and `e = ∅`
    (impI (.mem 0 1) <|
      have zEmp := impI (.eq 0 2) (eqE (isEmp 0) (eqSymm (hy 0))
        (allI (impI (.mem 0 3) (iffMp (allE 0 (hy 4)) (hy 0)))))
      orE (iffMp (allE 0 (hy 1)) (hy 0)) zEmp zEmp)
    -- `z = ∅ → z ∈ o`: `z = e` by extensionality
    (impI (isEmp 0) <| iffMpr (allE 0 (hy 1)) <| orL (.eq 0 2) <| impE (ax .ext [0, 2]) <|
      allI <| iffI
        (impI (.mem 0 1) (efq (.mem 0 3) (impE (allE 0 (hy 1)) (hy 0))))
        (impI (.mem 0 3) (efq (.mem 0 1) (iffMp (allE 0 (hy 3)) (hy 0)))))

/-- `1` is unique: extensionality. -/
def unitUniq : B :=
  allI <| allI <| impI ((tr .unit).at_ [1, 2] 3) <| impI ((tr .unit).at_ [0, 2] 3) <|
  impE (ax .ext [1, 0]) <| allI <| iffI
    (impI (.mem 0 2) (iffMpr (allE 0 (hy 1)) (iffMp (allE 0 (hy 2)) (hy 0))))
    (impI (.mem 0 1) (iffMpr (allE 0 (hy 2)) (iffMp (allE 0 (hy 1)) (hy 0))))

/-- The rule `⊢ ⋆ : 1`. -/
def ruleStar : B :=
  -- `U` and `GU(U)`
  allI <| impI (fGU.at_ [0] 0) <|
  -- `y = ⋆` and `o = 1`
  exE (use "star.ex" [0]) <| exE (use "unit.ex" [0]) <|
  exI (.and (tr .star) (inT (tr .unit) 0 [1] 1)) 1 <| andI (hy 1) <|
  exI (.and (tr .unit) (.mem 2 0)) 0 <| andI (hy 0) <|
  -- `y ∈ o`, since `y = ∅`
  iffMpr (allE 1 (hy 0)) <| allI <| impI (.mem 0 2) <| iffMp (allE 0 (hy 2)) (hy 0)

/-- The library, then `k`. -/
def withLib (k : B) : B :=
  lem "star.ex" (fEx .star) starEx <| lem "star.uniq" (fUniq .star) starUniq <|
  lem "unit.ex" (fEx .unit) unitEx <| lem "unit.uniq" (fUniq .unit) unitUniq <|
  lem "rule.star" (stmt [] (.tm .star .unit)) ruleStar k

/-! ### The fragment, and the translation -/

/-- The derivations that are translated. -/
inductive InFrag : {Γ : List Tm} → {j : J} → Der Γ j → Prop
  | star : InFrag .star

/-- The proof of a derivation, as a builder. -/
def proof {Γ : List Tm} {j : J} : Der Γ j → B
  | .star => use "rule.star" []
  | _ => fun _ _ => throw "not in the fragment"

/-- **The translation of derivations into ZFC proofs.** It is `none` outside the fragment. -/
def translate {Γ : List Tm} {j : J} (d : Der Γ j) : Option Pf :=
  match (withLib (proof d)).run with
  | .ok ⟨_, t⟩ => some t.pf
  | .error _ => none

/-- The builder succeeds on `d`, with conclusion `stmt Γ j`. -/
def translateOk {Γ : List Tm} {j : J} (d : Der Γ j) : Bool :=
  match (withLib (proof d)).run with
  | .ok ⟨φ, _⟩ => decide (φ = stmt Γ j)
  | .error _ => false

theorem translate_of_ok {Γ : List Tm} {j : J} {d : Der Γ j} (h : translateOk d = true) :
    ∃ p, translate d = some p ∧ check p [] (stmt Γ j) = true := by
  unfold translateOk at h
  unfold translate
  split at h
  · rename_i φ t e
    exact ⟨t.pf, rfl, decide_eq_true (of_decide_eq_true h ▸ t.ok)⟩
  · cases h

/-- **The translation of a derivation of the fragment checks.** -/
theorem translate_check {Γ : List Tm} {j : J} {d : Der Γ j} (h : InFrag d) :
    ∃ p, translate d = some p ∧ check p [] (stmt Γ j) = true := by
  cases h
  exact translate_of_ok (by decide +kernel)

/-- So a derivation of the fragment gives a ZFC proof, explicitly. -/
theorem interpretation_explicit {Γ : List Tm} {j : J} {d : Der Γ j} (h : InFrag d) :
    Prf ZFC [] (stmt Γ j) :=
  have ⟨_, _, hc⟩ := translate_check h
  check_sound hc

end TTinZFC
