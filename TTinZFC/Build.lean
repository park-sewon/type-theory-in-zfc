import TTinZFC.Thm
/-!
# A builder for concrete proofs

`B` is a proof under construction: given the lemmas and the hypotheses, it returns a conclusion and
a checked proof of it (a `Thm`), or an error. The context flows down and the conclusions flow up,
so a concrete proof needs a formula only where a hypothesis is introduced (`impI`, `raa`), for the
motive of `eqE`, and for the body of `∃` in `exI`.

Since the result is a `Thm`, a built proof is correct by construction: to know that a closed proof
checks, it suffices that the builder succeeds, with the expected conclusion.

Conclusions are changed with `Thm.cast`, never with `▸`: `▸` would put the proof term under an
`Eq.rec`, and the kernel would have to compare formulas to compute it.
-/

namespace TTinZFC
open Fml

abbrev B := (L : Lib) → (Γ : List Fml) → Except String ((φ : Fml) × Thm L Γ φ)

namespace B

def ax (a : Ax) (l : List Nat) : B := fun _ _ => pure ⟨_, .ax a l⟩
def hy (i : Nat) : B := fun _ Γ =>
  match h : Γ[i]? with
  | some φ => pure ⟨φ, .hyp i h⟩
  | none => throw s!"no hypothesis {i}"
def impI (φ : Fml) (b : B) : B := fun L Γ => do
  let ⟨_, p⟩ ← b L (φ :: Γ); pure ⟨_, .impI p⟩
def impE (b c : B) : B := fun L Γ => do
  let ⟨φ, p⟩ ← b L Γ
  let ⟨ψ, q⟩ ← c L Γ
  match φ, p with
  | .imp a r, p => if h : ψ = a then pure ⟨r, .impE p (.cast h q)⟩ else throw s!"impE: {repr a} ≠ {repr ψ}"
  | φ, _ => throw s!"impE: not an implication: {repr φ}"
def raa (φ : Fml) (b : B) : B := fun L Γ => do
  let ⟨ψ, p⟩ ← b L (neg φ :: Γ)
  if h : ψ = .bot then pure ⟨φ, .raa (.cast h p)⟩ else throw "raa: not ⊥"
def allI (b : B) : B := fun L Γ => do
  let ⟨_, p⟩ ← b L (Γ.map (ren Nat.succ)); pure ⟨_, .allI p⟩
def allE (j : Nat) (b : B) : B := fun L Γ => do
  let ⟨φ, p⟩ ← b L Γ
  match φ, p with
  | .all _, p => pure ⟨_, .allE j p⟩
  | φ, _ => throw s!"allE: not a universal: {repr φ}"
def eqI (i : Nat) : B := fun _ _ => pure ⟨_, .eqI i⟩
def eqE (φ : Fml) (b c : B) : B := fun L Γ => do
  let ⟨e, p⟩ ← b L Γ
  let ⟨ψ, q⟩ ← c L Γ
  match e, p with
  | .eq i _, p => if h : ψ = φ.inst i then pure ⟨_, .eqE φ p (.cast h q)⟩ else throw "eqE: motive"
  | _, _ => throw "eqE: not an equation"
def use (n : String) (l : List Nat) : B := fun L _ =>
  match h : L.lookup n with
  | some _ => pure ⟨_, .use n l h⟩
  | none => throw s!"no lemma {n}"
/-- The lemma `n : φ`, proved by `b`, is available in `k`. -/
def lem (n : String) (φ : Fml) (b k : B) : B := fun L Γ => do
  let ⟨φ', p⟩ ← b L []
  if h : φ' = φ then
    let ⟨_, q⟩ ← k ((n, φ) :: L) Γ
    pure ⟨_, .lem n (.cast h p) q⟩
  else throw s!"lemma {n}: the proof is of another formula"

/-! ### Derived rules -/

def efq (φ : Fml) (b : B) : B := fun L Γ => do
  let ⟨ψ, p⟩ ← b L Γ
  if h : ψ = .bot then pure ⟨φ, .efq (.cast h p)⟩ else throw "efq: not ⊥"
def andI (b c : B) : B := fun L Γ => do
  let ⟨_, p⟩ ← b L Γ
  let ⟨_, q⟩ ← c L Γ
  pure ⟨_, .andI p q⟩
def andL (b : B) : B := fun L Γ => do
  let ⟨φ, p⟩ ← b L Γ
  match φ, p with
  | .imp (.imp φ (.imp ψ .bot)) .bot, p => pure ⟨φ, .andL (ψ := ψ) p⟩
  | _, _ => throw "andL: not a conjunction"
def andR (b : B) : B := fun L Γ => do
  let ⟨φ, p⟩ ← b L Γ
  match φ, p with
  | .imp (.imp φ (.imp ψ .bot)) .bot, p => pure ⟨ψ, .andR (φ := φ) p⟩
  | _, _ => throw "andR: not a conjunction"
def iffI : B → B → B := andI
/-- From `φ ↔ ψ` and `φ`, `ψ`. -/
def iffMp (b c : B) : B := impE (andL b) c
/-- From `φ ↔ ψ` and `ψ`, `φ`. -/
def iffMpr (b c : B) : B := impE (andR b) c
/-- `φ ∨ ψ` from `φ`. -/
def orL (ψ : Fml) (b : B) : B := fun L Γ => do
  let ⟨_, p⟩ ← b L Γ; pure ⟨_, .orL (ψ := ψ) p⟩
/-- `φ ∨ ψ` from `ψ`. -/
def orR (φ : Fml) (b : B) : B := fun L Γ => do
  let ⟨_, p⟩ ← b L Γ; pure ⟨_, .orR (φ := φ) p⟩
/-- Cases: from `φ ∨ ψ`, `φ → χ` and `ψ → χ`, `χ`. -/
def orE (b c d : B) : B := fun L Γ => do
  let ⟨o, p⟩ ← b L Γ
  let ⟨f, q⟩ ← c L Γ
  let ⟨g, r⟩ ← d L Γ
  match f, q with
  | .imp φ' χ, q =>
    match o, p with
    | .imp (.imp φ .bot) ψ, p =>
      if h : φ' = φ ∧ g = .imp ψ χ then
        pure ⟨χ, .orE (φ := φ) (ψ := ψ) p (.cast (by rw [h.1]) q) (.cast h.2 r)⟩
      else throw "orE: the cases do not match"
    | _, _ => throw "orE: not a disjunction"
  | _, _ => throw "orE: not an implication"
/-- `∃x. φ`, from a proof of `φ[j]`. -/
def exI (φ : Fml) (j : Nat) (b : B) : B := fun L Γ => do
  let ⟨ψ, p⟩ ← b L Γ
  if h : ψ = φ.inst j then pure ⟨_, .exI j (.cast h p)⟩ else throw "exI: not an instance"
/-- From `∃x. φ`, and a proof of `ψ` from `φ` for a fresh `x`, `ψ`. -/
def exE (b : B) (k : B) : B := fun L Γ => do
  let ⟨e, p⟩ ← b L Γ
  match e, p with
  | .imp (.all (.imp φ .bot)) .bot, p =>
    let ⟨ψ', q⟩ ← k L (φ :: Γ.map (ren Nat.succ))
    let ψ := ψ'.ren (· - 1)
    if h : ψ' = ψ.ren Nat.succ then pure ⟨ψ, .exE (φ := φ) p (.cast h q)⟩
    else throw "exE: the variable escapes"
  | _, _ => throw "exE: not an existential"
def eqSymm (b : B) : B := fun L Γ => do
  let ⟨e, p⟩ ← b L Γ
  match e, p with
  | .eq _ _, p => pure ⟨_, .eqSymm p⟩
  | _, _ => throw "eqSymm: not an equation"

/-- Run a closed proof. -/
def run (b : B) : Except String ((φ : Fml) × Thm [] [] φ) := b [] []

end B
end TTinZFC
