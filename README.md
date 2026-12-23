# type-theory-in-zfc

A Lean 4 formalization of the set-theoretic interpretation of type theory as a theorem about
derivability in ZFC. No dependencies.

Both theories are deeply embedded. For ZFC this means: its axioms are formulas of a syntax defined
in Lean (`Fml`, `ZFC`), proofs are derivations in a natural deduction calculus (`Prf`), and the main
theorem says that a formula is provable from these axioms, not that it holds in Lean's own sets.

The Lean code was written by AI and has not been fully reviewed by a human.

There are two routes.

**The category with families (the interpretation).** The category of sets and a category with
families on it are defined explicitly in ZFC (`Cat.lean`, `CwF.lean`), and a derivation is mapped,
by a computable function, to an explicit ZFC proof (`Model.lean`):

    def     Model.proof       : Der Γ j → Option (Thm [] (judg Γ j))
    theorem Model.proof_check : InFrag d → ∃ t, proof d = some t ∧ check t.pf [] (judg Γ j) = true

For `Γ ⊢ t : A`, `judg Γ j` is the closed formula `∀U. GU(U) → ∀γ∈⟦Γ⟧. ∃!y. ⟦t⟧(γ,y)`, and this `y`
is in `⟦A⟧(γ)`. For `A ≡ B` and `t ≡ s : A`, both sides have exactly one value, and it is the same.
`check` is a computable proof checker, sound for `Prf ZFC` (`check_sound`). For now this route
covers the fragment `InFrag`: the structural and equality rules, `Type`, `0`, `1` and `Π`. It does
not cover `piU` (`Π` in the universe), which needs the universe to be closed under `Π`.

**The semantic proof (older).** For the full theory, by soundness in every model and completeness:

    theorem interpretation : Der Γ j → Prf ZFC [] (stmt Γ j)
    theorem consistency    : ¬ Prf ZFCU [] ⊥ → ¬ ∃ t, Nonempty (Der [] (t : 0))

`stmt Γ j` is the closed formula `∀U. GU(U) → ∀γ∈⟦Γ⟧. ⟦j⟧(U,γ)`, where `GU(U)` says that `U` is a
Grothendieck universe with an infinite element. `ZFCU` is ZFC with `∃U. GU(U)`. This route (`Sets`,
`Trees`, `Interp`, `Sound`, `Main`) is to be removed once the category with families covers all
rules.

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
| `Sets.lean` | (older route) pairs, functions and bounds in a model of ZFC |
| `Trees.lean` | (older route) W-types: trees as sets of paths, induction, recursion |
| `Interp.lean` | (older route) the translation `tr : Tm → Fml`, computable, and `spec`: it defines `interp` |
| `Sound.lean` | (older route) every rule holds in every model |
| `Main.lean` | (older route) `stmt`, `interpretation`, `consistency` |
| `Examples.lean` | `Id₂(tt,ff) → 0`, `∀p. p → p`, `PLift ⊥ → 0`, `ℕ` as a W-type, `isZero 0 ≡ tt`; printed formulas; axioms used |
| `Proof.lean` | ZFC proofs as data: proof terms `Pf` with named lemmas, the checker `check`, and `check_sound` |
| `SimpAttr.lean` | the simp set `zsimp` |
| `Thm.lean` | checked proofs `Thm Γ φ`; formulas with parameters `F n`; the notation `fml%` with names; the normal form `zsimp` |
| `Tactic.lean` | tactics that build a `Thm`, with variables and hypotheses bound by name |
| `Lib.lean` | a library of ZFC theorems: `∅`, `{∅}`, pairs and their projections, `A × B`, the image and the graph of a definable function, and sets of functions |
| `Struct.lean` | categories with families, abstractly (no ZFC): a category whose homs carry an equivalence (`ECat`), and a CwF over it (`ECwF`), with all laws and congruences up to the equivalences |
| `Cat.lean` | the category of sets in ZFC: the objects are the ZFC-definable sets, the morphisms the ZFC-definable functions, and the laws hold up to ZFC-provable equality |
| `CwF.lean` | the category with families on it: types and terms as formulas, reindexing, context extension, the laws up to ZFC-provable equality; `Type`, `0`, `1`; the instances `setsCat : ECat` and `sets : ECwF setsCat` |
| `Pi.lean` | `Π` in the CwF: `Π(γ)` is the set of functions `f` on `A(γ)` with `f(x) ∈ B(⟨γ, x⟩)`, `λ` is a graph, `app` is application; β, η, congruence, stability under reindexing |
| `Model.lean` | the interpretation in the CwF: formulas of raw terms and contexts, the substitution lemma, `translate` (into objects, types and terms of `sets`), `proof`, the fragment `InFrag`, and `proof_check` |
| `ModelExamples.lean` | `⊢ ⋆ : 1`, `x : 1 ⊢ x ≡ ⋆ : 1`, a derivation by `sub` and `wk`, `⊢ λx:1. x : Π x:1. 1`, β and η: translated and checked; the substitution lemma for `(λy:1. x)[⋆/x]`, checked |
| `Explicit.lean` | (older route) an explicit ZFC proof of `stmt` of `⊢ ⋆ : 1` |
| `Print.lean` | printing ZFC proofs, with lemmas and abbreviations |
| `ExplicitExamples.lean` | the proof of `⊢ ⋆ : 1`, printed and checked; the library, checked |

To trust the result, read `Prf` and `ZFC`, `Der`, and `judg` with `den` and `ctx` (or, for the older
route, `tr` and `stmt`); for the checker, `inferL` and `check_sound`.

## Remarks

- The metatheory is classical.
- `⟦W⟧` is a set of codes of well-founded trees, and `⟦sup a f⟧` is not the pair `⟨a, f⟩`.
- `ZFC ⊢` in `interpretation` is obtained by completeness. The translation of a term is an explicit
  formula, but this translation of a derivation is not an explicit ZFC proof. `Model.proof` is.
- In the CwF, the objects are the ZFC-definable sets, the morphisms the ZFC-definable functions,
  types and terms ZFC-definable families; all laws hold up to ZFC-provable equality (a theorem
  that two formulas have the same values). There are no quotients.
- The laws of morphisms are stated over a class `P(x)` (a formula), not only over a set: `FunC P f`,
  `FEqC P f g`, with `Fun X = FunC (In X)` and `FEq X = FEqC (In X)`. Under a binder, `P` becomes
  `upC P`, the pairs `⟨x, a⟩` with `P(x)` and `a` any set, and `σ` becomes `⟨σ∘p, q⟩`. So the
  substitution lemma goes under `λx:A` with no premise about `⟦A⟧`.
- (Older route.) `stmt` of `Γ ⊢ A type` says only that `⟦A⟧` exists. `stmt` of `Γ ⊢ t ≡ s : A` says that the values
  are equal, and not that they are in `⟦A⟧`.
- Free variables of an axiom are parameters, read universally.

Build with `lake build` (Lean 4.37.0).
