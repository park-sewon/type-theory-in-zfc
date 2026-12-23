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
| `ModelExamples.lean` | `⊢ ⋆ : 1`, `x : 1 ⊢ x ≡ ⋆ : 1`, a derivation by `sub` and `wk`, `⊢ λx:1. x : Π x:1. 1`, β and η: translated and checked; the substitution lemma for `(λy:1. x)[⋆/x]`, checked; the printed proofs |
| `Explicit.lean` | (older route) an explicit ZFC proof of `stmt` of `⊢ ⋆ : 1` |
| `Print.lean` | printing ZFC proofs, with lemmas and abbreviations: in full (`full`), or as the lemmas used and the main proof (`summary`) |
| `ExplicitExamples.lean` | the proof of `⊢ ⋆ : 1`, printed and checked; the library, checked |

To trust the result, read `Prf` and `ZFC`, `Der`, and `judg` with `den` and `ctx` (or, for the older
route, `tr` and `stmt`); for the checker, `inferL` and `check_sound`.

## Rules covered

| Rules | CwF interpretation (`Model.proof`, explicit proofs) | Older semantic proof (`interpretation`) |
|---|---|---|
| structural: `var`, `wk`, `sub` | yes | yes |
| equality: `rflTy`, `symTy`, `trTy`, `rfl`, `sym`, `tr`, `conv`, `convEq`, `congTy`, `cong` | yes | yes |
| universe: `univ`, `el`, `elEq` | yes | yes |
| `0`: `empty`, `abort`; `1`: `unit`, `star`, `unitEta` | yes | yes |
| `Π`: `pi`, `piEq`, `lam`, `lamEq`, `app`, `beta`, `eta` | yes | yes |
| `piU` (`Π` in the universe) | no | yes |
| `2`: `bool`, `tt`, `ff`, `ite`, `iteT`, `iteF` | no | yes |
| `Σ`: `sig`, `sigU`, `sigEq`, `pair`, `fst`, `snd`, `fstB`, `sndB`, `sigEta` | no | yes |
| `W`: `W`, `WU`, `WEq`, `sup`, `wrec`, `wrecEq`, `wrecB` | no | yes |
| `Id`: `id`, `idU`, `refl`, `reflect`, `uip` | no | yes |
| `Prop`: `prop`, `plift`, `all`, `allEq`, `allI`, `allE`, `irr`, `exf` | no | yes |

## Printed proofs

`Print.summary` prints a proof as the lemmas it uses, by name and statement (with the lemmas each of
them uses in turn), and then the main proof; `Print.full` prints every lemma with its proof.
`ModelExamples.lean` prints `⊢ ⋆ : 1`, `⊢ λx:1. x : Π x:1. 1` and `⊢ (λx:1. x) ⋆ ≡ ⋆ : 1` and
checks them:

| Derivation | ZFC proof steps | lemmas | main proof (lines) | full expansion (lines) |
|---|---|---|---|---|
| `⊢ ⋆ : 1` | 196 | 9 | 27 | 199 |
| `⊢ λx:1. x : Π x:1. 1` | 2839 | 51 | 27 | 2318 |
| `⊢ (λx:1. x) ⋆ ≡ ⋆ : 1` | 3809 | 69 | 48 | 3052 |

Abbreviations. Variables are `x0, x1, …`; in `judg`, `x0` is the universe `U` and `x1` is `γ`.
- `x = ∅`, `x = {∅}`, `x = {a, b}`, `c = ⟨a, b⟩`, `y = π₁(c)`, `y = π₂(c)` stand for the formulas
  of `Lib` that define these sets; `⟨a, b⟩ ∈ f` stands for `∃p∈f. p = ⟨a, b⟩`; `f fun on a` says
  that `f` is a function with domain `a`.
- `ψ(T)`, for a term `T`, stands for `∃v. v = T ∧ ψ(v)`. So `y = π₂(⟨γ, ∅⟩)` is
  `∃c. c = ⟨γ, ∅⟩ ∧ y = π₂(c)`, the composition of `⟨id, ⋆⟩` and `q`.
- `D(x) uniquely` stands for `D(x) ∧ ∀x'. D(x') → x' = x`, and `∃!x. D(x)` for `∃x. D(x) uniquely`.
  So `T uniquely ∈ S` is `∃y. (y = T ∧ ∀y'. y' = T → y' = y) ∧ y ∈ S`.
- `y = {z | ψ}` stands for `∀z. z ∈ y ↔ ψ`; `y = Π(z∈a). T` for the set of functions `f` on `a` with
  `f(z) ∈ T`; `∃x∈k. ψ` and `∀x∈k. ψ` as usual.
- `y = ⟦t⟧(γ)` stands for `den t` at `(γ, y)`. Its meaning is printed at the head of the proof:

      v1 = ⟦λx:1. x⟧(v0)  :≡  v1 = {x3 | (∃x4. (x4 ∈ {∅} ∧ x3 = ⟨x4, π₂(⟨v0, x4⟩)⟩))}
      v1 = ⟦Π x:1. 1⟧(v0)  :≡  (∃x3. (x3 = {∅} uniquely ∧ ((∀x4∈x3. (∃x5. (x5 = ⟨v0, x4⟩ ∧
          (∃!x6. x6 = {∅})))) ∧ v1 = {x4 | (x4 fun on x3 ∧ (∀x5∈x3. (∀x6. (⟨x5, x6⟩ ∈ x4 →
          (∃x7. (x7 = ⟨v0, x5⟩ ∧ x6 ∈ {∅}))))))})))

  `⟦Π x:1. 1⟧(γ)` is the set of functions on `{∅}` with values in `{∅}`, given that `⟦1⟧` has
  exactly one value at `γ` and at each `⟨γ, x⟩`. (The printer did not recognize this set as
  `Π(z∈x3). {∅}` because the codomain is constant.)

The justification of a line is in brackets: a rule of natural deduction with the lines it uses, the
name of a lemma, or `assume`; `fix x` opens a `∀I`, `fix x with D` an `∃E`.

`⊢ ⋆ : 1`:

    lemmas
      empty.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ∅)))))    (uses emp.ex, emp.uniq)
      star.into : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ∅ → x2 ∈ {∅}))))))    (uses one.ex)

    proof
     1     fix x0
     2       GU(x0)    [assume]
     3         fix x1
     4           x1 ∈ {∅}    [assume]
     5           (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ∅)))))    [empty.fun]
     6           (GU(x0) → (∀x2. (x2 ∈ {∅} → (∃!x3. x3 = ∅))))    [∀E 5 [x0]]
     7           (∀x2. (x2 ∈ {∅} → (∃!x3. x3 = ∅)))    [→E 6, 2]
     8           (x1 ∈ {∅} → (∃!x2. x2 = ∅))    [∀E 7 [x1]]
     9           (∃!x2. x2 = ∅)    [→E 8, 4]
    10             fix x2 with (x2 = ∅ ∧ (∀x3. (x3 = ∅ → x3 = x2)))    [assume]
    11             x2 = ∅    [∧E 10]
    12             (∀x3. (x3 = ∅ → x3 = x2))    [∧E 10]
    13             (x2 = ∅ ∧ (∀x3. (x3 = ∅ → x3 = x2)))    [∧I 11, 12]
    14             (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ∅ → x2 ∈ {∅}))))))    [star.into]
    15             (GU(x0) → (∀x3. (x3 ∈ {∅} → (∀x4. (x4 = ∅ → x4 ∈ {∅})))))    [∀E 14 [x0]]
    16             (∀x3. (x3 ∈ {∅} → (∀x4. (x4 = ∅ → x4 ∈ {∅}))))    [→E 15, 2]
    17             (x1 ∈ {∅} → (∀x3. (x3 = ∅ → x3 ∈ {∅})))    [∀E 16 [x1]]
    18             (∀x3. (x3 = ∅ → x3 ∈ {∅}))    [→E 17, 4]
    19             (x2 = ∅ → x2 ∈ {∅})    [∀E 18 [x2]]
    20             x2 ∈ {∅}    [→E 19, 11]
    21             ((x2 = ∅ ∧ (∀x3. (x3 = ∅ → x3 = x2))) ∧ x2 ∈ {∅})    [∧I 13, 20]
    22             ∅ uniquely ∈ {∅}    [∃I 21 [x2]]
    23           ∅ uniquely ∈ {∅}    [∃E 9, 10–22]
    24         (x1 ∈ {∅} → ∅ uniquely ∈ {∅})    [→I 4–23]
    25       (∀x1. (x1 ∈ {∅} → ∅ uniquely ∈ {∅}))    [∀I 3–24]
    26     (GU(x0) → (∀x1. (x1 ∈ {∅} → ∅ uniquely ∈ {∅})))    [→I 2–25]
    27   (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → ∅ uniquely ∈ {∅}))))    [∀I 1–26]

`⊢ λx:1. x : Π x:1. 1`:

    abbreviations
      v1 = ⟦λx:1. x⟧(v0)  :≡  v1 = {x3 | (∃x4. (x4 ∈ {∅} ∧ x3 = ⟨x4, π₂(⟨v0, x4⟩)⟩))}
      v1 = ⟦Π x:1. 1⟧(v0)  :≡  (∃x3. (x3 = {∅} uniquely ∧ ((∀x4∈x3. (∃x5. (x5 = ⟨v0, x4⟩ ∧ (∃!x6. x6 = {∅})))) ∧ v1 = {x4 | (x4 fun on x3 ∧ (∀x5∈x3. (∀x6. (⟨x5, x6⟩ ∈ x4 → (∃x7. (x7 = ⟨v0, x5⟩ ∧ x6 ∈ {∅}))))))})))

    lemmas
      lam.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ⟦λx:1. x⟧(x1))))))    (uses unit.fun, pair.ex, ext.mem, q.fun, pair.uniq, graph, set.uniq)
      lam.into : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ⟦λx:1. x⟧(x1) → x2 ∈ ⟦Π x:1. 1⟧(x1)))))))    (uses lam.ap, pi.fun, ext.mem, pair.ex, q.fun, pair.uniq, intoT.congrTy)

    proof
     1     fix x0
     2       GU(x0)    [assume]
     3         fix x1
     4           x1 ∈ {∅}    [assume]
     5           (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ⟦λx:1. x⟧(x1))))))    [lam.fun]
     6           (GU(x0) → (∀x2. (x2 ∈ {∅} → (∃!x3. x3 = ⟦λx:1. x⟧(x2)))))    [∀E 5 [x0]]
     7           (∀x2. (x2 ∈ {∅} → (∃!x3. x3 = ⟦λx:1. x⟧(x2))))    [→E 6, 2]
     8           (x1 ∈ {∅} → (∃!x2. x2 = ⟦λx:1. x⟧(x1)))    [∀E 7 [x1]]
     9           (∃!x2. x2 = ⟦λx:1. x⟧(x1))    [→E 8, 4]
    10             fix x2 with (x2 = ⟦λx:1. x⟧(x1) ∧ (∀x3. (x3 = ⟦λx:1. x⟧(x1) → x3 = x2)))    [assume]
    11             x2 = ⟦λx:1. x⟧(x1)    [∧E 10]
    12             (∀x3. (x3 = ⟦λx:1. x⟧(x1) → x3 = x2))    [∧E 10]
    13             (x2 = ⟦λx:1. x⟧(x1) ∧ (∀x3. (x3 = ⟦λx:1. x⟧(x1) → x3 = x2)))    [∧I 11, 12]
    14             (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ⟦λx:1. x⟧(x1) → x2 ∈ ⟦Π x:1. 1⟧(x1)))))))    [lam.into]
    15             (GU(x0) → (∀x3. (x3 ∈ {∅} → (∀x4. (x4 = ⟦λx:1. x⟧(x3) → x4 ∈ ⟦Π x:1. 1⟧(x3))))))    [∀E 14 [x0]]
    16             (∀x3. (x3 ∈ {∅} → (∀x4. (x4 = ⟦λx:1. x⟧(x3) → x4 ∈ ⟦Π x:1. 1⟧(x3)))))    [→E 15, 2]
    17             (x1 ∈ {∅} → (∀x3. (x3 = ⟦λx:1. x⟧(x1) → x3 ∈ ⟦Π x:1. 1⟧(x1))))    [∀E 16 [x1]]
    18             (∀x3. (x3 = ⟦λx:1. x⟧(x1) → x3 ∈ ⟦Π x:1. 1⟧(x1)))    [→E 17, 4]
    19             (x2 = ⟦λx:1. x⟧(x1) → x2 ∈ ⟦Π x:1. 1⟧(x1))    [∀E 18 [x2]]
    20             x2 ∈ ⟦Π x:1. 1⟧(x1)    [→E 19, 11]
    21             ((x2 = ⟦λx:1. x⟧(x1) ∧ (∀x3. (x3 = ⟦λx:1. x⟧(x1) → x3 = x2))) ∧ x2 ∈ ⟦Π x:1. 1⟧(x1))    [∧I 13, 20]
    22             ⟦λx:1. x⟧(x1) uniquely ∈ ⟦Π x:1. 1⟧(x1)    [∃I 21 [x2]]
    23           ⟦λx:1. x⟧(x1) uniquely ∈ ⟦Π x:1. 1⟧(x1)    [∃E 9, 10–22]
    24         (x1 ∈ {∅} → ⟦λx:1. x⟧(x1) uniquely ∈ ⟦Π x:1. 1⟧(x1))    [→I 4–23]
    25       (∀x1. (x1 ∈ {∅} → ⟦λx:1. x⟧(x1) uniquely ∈ ⟦Π x:1. 1⟧(x1)))    [∀I 3–24]
    26     (GU(x0) → (∀x1. (x1 ∈ {∅} → ⟦λx:1. x⟧(x1) uniquely ∈ ⟦Π x:1. 1⟧(x1))))    [→I 2–25]
    27   (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → ⟦λx:1. x⟧(x1) uniquely ∈ ⟦Π x:1. 1⟧(x1)))))    [∀I 1–26]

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
