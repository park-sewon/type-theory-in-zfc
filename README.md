# type-theory-in-zfc

A Lean 4 formalization of the set-theoretic interpretation of type theory as a theorem about
derivability in ZFC. No dependencies.

Both theories are deeply embedded. For ZFC this means: its axioms are formulas of a syntax defined
in Lean (`Fml`, `ZFC`), proofs are derivations in a natural deduction calculus (`Prf`), and the main
theorem says that a formula is provable from these axioms, not that it holds in Lean's own sets.

The Lean code was written by AI and has not been fully reviewed by a human.

    theorem interpretation : Der Γ j → Prf ZFC [] (stmt Γ j)
    theorem consistency    : ¬ Prf ZFCU [] ⊥ → ¬ ∃ t, Nonempty (Der [] (t : 0))

`stmt Γ j` is the closed formula `∀U. GU(U) → ∀γ∈⟦Γ⟧. ⟦j⟧(U,γ)`, where `GU(U)` says that `U` is a
Grothendieck universe with an infinite element. `ZFCU` is ZFC with `∃U. GU(U)`.

## The type theory

`0, 1, 2, Σ, Π, W, Id` with equality reflection, an impredicative `Prop : Type` with
`PLift : Prop → Type` and definitional proof irrelevance, `PLift ⊥ → 0`, and one universe `Type`,
closed under all of these. `Π`, `Σ` and `W` are also formed over large types.

## Files

| File | Contents |
|---|---|
| `FOL.lean` | formulas, natural deduction, soundness, completeness |
| `ZFC.lean` | the axioms of ZFC, `GU`, and what they mean in a structure (`zfc_iff`, `sat_fGU`) |
| `TT.lean` | raw terms and derivations `Der Γ j` |
| `Sets.lean` | pairs, functions and bounds in a model of ZFC |
| `Trees.lean` | W-types: trees as sets of paths, induction, recursion |
| `Interp.lean` | the translation `tr : Tm → Fml`, computable, and `spec`: it defines `interp` |
| `Sound.lean` | every rule holds in every model |
| `Main.lean` | `stmt`, `interpretation`, `consistency` |
| `Examples.lean` | `Id₂(tt,ff) → 0`, `∀p. p → p`, `PLift ⊥ → 0`, `ℕ` as a W-type, `isZero 0 ≡ tt`; printed formulas; axioms used |
| `Proof.lean` | ZFC proofs as data: proof terms `Pf` with named lemmas, the checker `check`, and `check_sound` |
| `SimpAttr.lean` | the simp set `zsimp` |
| `Thm.lean` | checked proofs `Thm Γ φ`; formulas with parameters `F n`; the notation `fml%` with names; the normal form `zsimp` |
| `Tactic.lean` | tactics that build a `Thm`, with variables and hypotheses bound by name |
| `Lib.lean` | a library of ZFC theorems: `∅`, `{∅}`, pairs and their projections, `A × B`, and the image and the graph of a definable function |
| `Cat.lean` | the category of sets in ZFC: the objects are the ZFC-definable sets, the morphisms the ZFC-definable functions, and the laws hold up to ZFC-provable equality |
| `CwF.lean` | the category with families on it: types and terms as formulas, reindexing, context extension, the laws up to ZFC-provable equality; `Type`, `0`, `1` |
| `Explicit.lean` | the fragment `InFrag`, explicit ZFC proofs for it, and `translate` (for now only `⊢ ⋆ : 1`) |
| `Print.lean` | printing ZFC proofs, with lemmas and abbreviations |
| `ExplicitExamples.lean` | the proof of `⊢ ⋆ : 1`, printed and checked; the library, checked |

To trust the result, read `Prf` and `ZFC`, `Der`, `tr` and `stmt`.

## Remarks

- The metatheory is classical.
- `⟦W⟧` is a set of codes of well-founded trees, and `⟦sup a f⟧` is not the pair `⟨a, f⟩`.
- `ZFC ⊢` in `interpretation` is obtained by completeness. The translation of a term is an explicit
  formula, but this translation of a derivation is not an explicit ZFC proof. For derivations of
  the fragment `InFrag`, `translate` computes an explicit ZFC proof term, and `translate_check`
  says that it checks; for now the fragment contains only `⊢ ⋆ : 1`.
- `stmt` of `Γ ⊢ A type` says only that `⟦A⟧` exists. `stmt` of `Γ ⊢ t ≡ s : A` says that the values
  are equal, and not that they are in `⟦A⟧`.
- Free variables of an axiom are parameters, read universally.

Build with `lake build` (Lean 4.37.0).
