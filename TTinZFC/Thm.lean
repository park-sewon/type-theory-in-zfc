import TTinZFC.Proof
/-!
# Building checked proofs

`Thm L Γ φ` is a proof term together with the fact that it infers `φ` from the hypotheses `Γ` and
the lemmas `L`. Its rules are those of `Pf`, and derived rules for `∧, ∨, ↔, ∃`. A derived rule
is a closed proof of a tautology, applied by `→`-elimination: so a proof is never re-indexed when
it is put under new hypotheses.

The proof terms are data, and the correctness proofs are erased: building a `Thm` computes a `Pf`.
-/

namespace TTinZFC
open Fml

structure Thm (L : Lib) (Γ : List Fml) (φ : Fml) where
  pf : Pf
  ok : infer L Γ pf = some φ

namespace Thm
variable {L : Lib} {Γ : List Fml} {φ ψ χ : Fml}

/-! ### The rules -/

def ax (a : Ax) (l : List Nat) : Thm L Γ (a.fml.put l) := ⟨.ax a l, rfl⟩
def hyp (i : Nat) (h : Γ[i]? = some φ) : Thm L Γ φ := ⟨.hyp i, h⟩
/-- The hypothesis `i`, with its formula read off the context: for concrete proofs. -/
def hy (i : Nat) (h : i < Γ.length := by decide) : Thm L Γ (Γ.getD i .bot) :=
  ⟨.hyp i, by simp [infer, List.getD, List.getElem?_eq_getElem h]⟩
def impI (p : Thm L (φ :: Γ) ψ) : Thm L Γ (.imp φ ψ) := ⟨.impI φ p.pf, by simp [infer, p.ok]⟩
def impE (p : Thm L Γ (.imp φ ψ)) (q : Thm L Γ φ) : Thm L Γ ψ :=
  ⟨.impE p.pf q.pf, by simp [infer, p.ok, q.ok]⟩
def raa (p : Thm L (neg φ :: Γ) .bot) : Thm L Γ φ := ⟨.raa φ p.pf, by simp [infer, p.ok]⟩
def allI (p : Thm L (Γ.map (ren Nat.succ)) φ) : Thm L Γ (.all φ) :=
  ⟨.allI p.pf, by simp [infer, p.ok]⟩
def allE (j : Nat) (p : Thm L Γ (.all φ)) : Thm L Γ (φ.inst j) :=
  ⟨.allE j p.pf, by simp [infer, p.ok]⟩
def eqI (i : Nat) : Thm L Γ (.eq i i) := ⟨.eqI i, rfl⟩
def eqE {i j : Nat} (φ : Fml) (p : Thm L Γ (.eq i j)) (q : Thm L Γ (φ.inst i)) :
    Thm L Γ (φ.inst j) := ⟨.eqE φ p.pf q.pf, by simp [infer, p.ok, q.ok]⟩
def use (n : String) (l : List Nat) (h : L.lookup n = some φ) : Thm L Γ (φ.put l) :=
  ⟨.use n l, by simp [infer, h]⟩
def lem (n : String) (p : Thm L [] φ) (q : Thm ((n, φ) :: L) Γ ψ) : Thm L Γ ψ :=
  ⟨.lem n φ p.pf q.pf, by simp [infer, p.ok, q.ok]⟩

/-- Change the conclusion to an equal formula. Adds no step. -/
def cast (e : φ = ψ) (p : Thm L Γ φ) : Thm L Γ ψ := ⟨p.pf, e ▸ p.ok⟩

/-! ### Renaming facts used by the derived rules -/

theorem inst0_up_succ (φ : Fml) : (φ.ren (up Nat.succ)).inst 0 = φ := by
  rw [Fml.inst, ren_ren]
  exact (ren_congr (s := id) φ fun i _ => by cases i <;> rfl).trans (ren_id φ)

/-! ### Tautologies

Closed proofs, valid under any hypotheses: their proof terms do not depend on `L` and `Γ`. -/

def tEfq : Thm L Γ (.imp .bot φ) := impI (raa (hyp 1 rfl))
def tAndI : Thm L Γ (.imp φ (.imp ψ (.and φ ψ))) :=
  impI (impI (impI (impE (impE (hyp 0 rfl) (hyp 2 rfl)) (hyp 1 rfl))))
def tAndL : Thm L Γ (.imp (.and φ ψ) φ) :=
  impI (raa (impE (hyp 1 (φ := .and φ ψ) rfl) (impI (impI (impE (hyp 2 rfl) (hyp 1 rfl))))))
def tAndR : Thm L Γ (.imp (.and φ ψ) ψ) :=
  impI (raa (impE (hyp 1 (φ := .and φ ψ) rfl) (impI (hyp 1 rfl))))
def tOrL : Thm L Γ (.imp φ (.or φ ψ)) := impI (impI (impE tEfq (impE (hyp 0 rfl) (hyp 1 rfl))))
def tOrR : Thm L Γ (.imp ψ (.or φ ψ)) := impI (impI (hyp 1 rfl))
/-- Hypotheses, from `0`: `¬χ`, `ψ → χ`, `φ → χ`, `φ ∨ ψ`. -/
def tOrE : Thm L Γ (.imp (.or φ ψ) (.imp (.imp φ χ) (.imp (.imp ψ χ) χ))) :=
  impI (impI (impI (raa (impE (hyp 0 rfl) (impE (hyp 1 rfl)
    (impE (hyp 3 (φ := .or φ ψ) rfl) (impI (impE (hyp 1 rfl) (impE (hyp 3 rfl) (hyp 0 rfl))))))))))
def tExI (j : Nat) : Thm L Γ (.imp (φ.inst j) (.ex φ)) :=
  impI (impI (impE (allE j (hyp 0 (φ := .all (neg φ)) rfl)) (hyp 1 rfl)))
/-- Hypotheses, from `0`: `¬ψ`, `∀x. φ → ψ`, `∃x. φ`. -/
def tExE : Thm L Γ (.imp (.ex φ) (.imp (.all (.imp φ (ψ.ren Nat.succ))) ψ)) :=
  impI (impI (raa (impE (hyp 2 (φ := .ex φ) rfl) (allI (impI
    (impE (hyp 1 (φ := (neg ψ).ren Nat.succ) rfl)
      (impE (cast (by simp only [Fml.inst, ren, inst0_up_succ])
        (allE 0 (hyp 2 (φ := (Fml.all (.imp φ (ψ.ren Nat.succ))).ren Nat.succ) rfl)))
        (hyp 0 rfl))))))))

/-! ### Derived rules -/

def efq (p : Thm L Γ .bot) : Thm L Γ φ := impE tEfq p
def andI (p : Thm L Γ φ) (q : Thm L Γ ψ) : Thm L Γ (.and φ ψ) := impE (impE tAndI p) q
def andL (p : Thm L Γ (.and φ ψ)) : Thm L Γ φ := impE tAndL p
def andR (p : Thm L Γ (.and φ ψ)) : Thm L Γ ψ := impE tAndR p
def iffI (p : Thm L Γ (.imp φ ψ)) (q : Thm L Γ (.imp ψ φ)) : Thm L Γ (.iff φ ψ) := andI p q
/-- From `φ ↔ ψ` and `φ`, `ψ`. -/
def iffMp (p : Thm L Γ (.iff φ ψ)) (q : Thm L Γ φ) : Thm L Γ ψ := impE (andL p) q
/-- From `φ ↔ ψ` and `ψ`, `φ`. -/
def iffMpr (p : Thm L Γ (.iff φ ψ)) (q : Thm L Γ ψ) : Thm L Γ φ := impE (andR p) q
def orL (p : Thm L Γ φ) : Thm L Γ (.or φ ψ) := impE tOrL p
def orR (p : Thm L Γ ψ) : Thm L Γ (.or φ ψ) := impE tOrR p
def orE (p : Thm L Γ (.or φ ψ)) (q : Thm L Γ (.imp φ χ)) (r : Thm L Γ (.imp ψ χ)) : Thm L Γ χ :=
  impE (impE (impE tOrE p) q) r
def exI (j : Nat) (p : Thm L Γ (φ.inst j)) : Thm L Γ (.ex φ) := impE (tExI j) p
/-- From `∃x. φ`, and a proof of `ψ` from `φ` for a fresh `x`, `ψ`. -/
def exE (p : Thm L Γ (.ex φ)) (k : Thm L (φ :: Γ.map (ren Nat.succ)) (ψ.ren Nat.succ)) :
    Thm L Γ ψ := impE (impE tExE p) (allI (impI k))
/-- `i = j → j = i` -/
def eqSymm {i j : Nat} (p : Thm L Γ (.eq i j)) : Thm L Γ (.eq j i) :=
  cast (by simp [Fml.inst, ren, cons])
    (eqE (.eq 0 (i + 1)) p (cast (by simp [Fml.inst, ren, cons]) (eqI i)))

end Thm
end TTinZFC
