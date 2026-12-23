# type-theory-in-zfc

A Lean 4 formalization of the set-theoretic interpretation of type theory as a theorem about
derivability in ZFC. No dependencies.

This is a prototype by Sewon Park. Claude (Anthropic) was used to write the Lean code and this
documentation. The code has not been fully reviewed by a human.

What the project does:

1. **Both syntaxes are deeply embedded.** For ZFC: formulas are a syntax defined in Lean (`Fml`),
   the axioms are such formulas (`ZFC`), and proofs are derivations in a natural deduction calculus
   (`Prf`); a theorem says that a formula is provable from these axioms, not that it holds in Lean's
   own sets. For the type theory: raw terms and derivations `Der Γ j` (`TT.lean`).
2. **The category of ZFC-definable sets and a category with families on it are defined
   explicitly** (`Cat.lean`, `CwF.lean`, `Pi.lean`). An object is a formula with a ZFC proof that it
   defines exactly one set, a morphism a formula with a ZFC proof that it defines a function, and
   every law is a ZFC proof that two formulas have the same values. They are instances of the
   abstract structures `ECat` and `ECwF` (`Struct.lean`).
3. **A computable function maps a derivation of the fragment to a ZFC proof** (`Model.lean`).
   `translate` computes, by recursion on the derivation, objects, types and terms of the category
   with families, and `Model.proof d` is the ZFC proof of `judg Γ j` that they give. It is a proof
   term, which the computable checker `check` accepts (`proof_check`).
4. **The theorem:**

       theorem Model.interpretation : InFrag d → Prf ZFC [] (judg Γ j)

   It follows from `proof_check` and the soundness of the checker, `check_sound`. For
   `Γ ⊢ t : A`, `judg Γ j` is the closed formula `∀U. GU(U) → ∀γ∈⟦Γ⟧. ∃!y. ⟦t⟧(γ,y)`, and this `y`
   is in `⟦A⟧(γ)`. For `A ≡ B` and `t ≡ s : A`, both sides have exactly one value, and it is the
   same. `GU(U)` says that `U` is a Grothendieck universe with an infinite element.

**The fragment `InFrag` is `0`, `1`, `Π` and `Type`, without `piU`**: the structural and equality
rules, `Type` (`univ`, `el`, `elEq`), `0`, `1` and `Π`, but not `piU` (`Π` in the universe, which
needs the universe to be closed under `Π`). See the table below.

**The full theory is covered only by the older semantic proof**, by soundness in every model and
completeness:

    theorem interpretation : Der Γ j → Prf ZFC [] (stmt Γ j)
    theorem consistency    : ¬ Prf ZFCU [] .bot → ¬ ∃ t, Nonempty (Der [] (.tm t .empty))

`stmt Γ j` is the closed formula `∀U. GU(U) → ∀γ∈⟦Γ⟧. ⟦j⟧(U,γ)`, and `ZFCU` is ZFC with
`∃U. GU(U)`. Here `ZFC ⊢` is obtained by completeness, so this is not an explicit ZFC proof. This
route (`Sets`, `Trees`, `Interp`, `Sound`, `Main`) is to be removed once the category with families
covers all rules.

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
| `Model.lean` | the interpretation in the CwF: formulas of raw terms and contexts, the substitution lemma, `translate` (into objects, types and terms of `sets`), `proof`, the fragment `InFrag`, `proof_check`, and `interpretation` |
| `ModelExamples.lean` | `⊢ ⋆ : 1`, `x : 1 ⊢ x ≡ ⋆ : 1`, a derivation by `sub` and `wk`, `⊢ λx:1. x : Π x:1. 1`, β and η: translated and checked; the substitution lemma for `(λy:1. x)[⋆/x]`, checked; the printed proofs |
| `Explicit.lean` | (older route) an explicit ZFC proof of `stmt` of `⊢ ⋆ : 1` |
| `Print.lean` | printing ZFC proofs, with lemmas and abbreviations: in full (`full`), as the lemmas used and the main proof (`summary`), or with chains of eliminations collapsed and chosen lemmas proved (`readable`) |
| `ExplicitExamples.lean` | (older route) the proof of `⊢ ⋆ : 1` from `Explicit.lean`, printed and checked; the library and laws of the CwF on examples, checked |

To trust the result, read `Prf` and `ZFC`, `Der`, and `judg` with `den` and `ctx` (or, for the older
route, `tr` and `stmt`); for the checker, `inferL` and `check_sound`.

## Rules covered

| Rules | CwF interpretation (`Model.interpretation`, explicit proofs) | Older semantic proof (`interpretation`) |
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

## Related work

The set-theoretic model of type theory is classical. This project adds no new mathematics. It
formalizes the interpretation as a function from typing derivations to ZFC proofs.

[Rabe and Iancu](https://kwarc.info/frabe/Research/RI_isabelle_10.pdf) translate Isabelle/HOL to
ZFC in the logical framework LF. Both theories are represented in LF, and the translation is sound
by the typing of LF. [Krauss and Schropp](https://link.springer.com/doi/10.1007/978-3-642-14052-5_23)
translate Isabelle/HOL proof terms to Isabelle/ZF, whose kernel checks the results. The source of
both translations is simple type theory, while the source here is a dependent type theory.

[Yang, Guilloud and Kunčak](https://arxiv.org/abs/2603.12827) embed dependent function types with
universes in Tarski–Grothendieck set theory in the proof assistant Lisa. A tactic produces a
set-theoretic proof for each typing judgement. The type theory has no formal syntax or derivations
in their system, so there is no theorem about all derivations.

The tool [tenet-zfc](https://github.com/keithadler/tenet-zfc) translates Lean proofs to Metamath
proofs from ZFC with universes. External verifiers check each output, and no theorem about the
translation is claimed. It covers a much larger part of Lean than the fragment here.

[Barras](https://jfr.unibo.it/article/view/1695) proves in Coq the soundness of set-theoretic
models of the Calculus of Constructions with universes, over an axiomatized set theory. The project
[lean4-zfc-embed](https://github.com/kbr-/lean4-zfc-embed) proves in Lean that the type theory of
Lean4Lean has a set-theoretic model. These theorems are about truth in a model, while the theorem
here is about provability from the axioms of ZFC.

We do not know of another formalized translation from the derivations of a dependent type theory
to ZFC proofs. We have not made a systematic search.

## Printed proofs

`Print.summary` prints a proof as the lemmas it uses, by name and statement (with the lemmas each of
them uses in turn), and then the main proof; `Print.full` prints every lemma with its proof.
`Print.readable` prints chosen lemmas with their proofs, and collapses each chain of `∀E`, `→E`,
`∧E`, `∧I`, `↔E`, `∃I` and `=E` into one line, `[by L from 3, 5]`: the lemmas `L` and the lines that
the chain uses. `ModelExamples.lean` prints `⊢ ⋆ : 1`, `⊢ λx:1. x : Π x:1. 1` and
`⊢ (λx:1. x) ⋆ ≡ ⋆ : 1` and checks them. The two proofs below are in the readable mode. The number
of lines of the main proof, without the lemmas it uses, in each mode:

| Derivation | ZFC proof steps | lemmas | readable | summary | full expansion, with all lemmas |
|---|---|---|---|---|---|
| `⊢ ⋆ : 1` | 196 | 9 | 5 | 27 | 199 |
| `⊢ λx:1. x : Π x:1. 1` | 2932 | 58 | 5 | 27 | 2448 |
| `⊢ (λx:1. x) ⋆ ≡ ⋆ : 1` | 3918 | 76 | 9 | 48 | 3195 |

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
      v1 = ⟦Π x:1. 1⟧(v0)  :≡  (∃x3. (x3 = {∅} ∧ v1 = {x4 | (x4 fun on x3 ∧ (∀x5∈x3. (∀x6.
          (⟨x5, x6⟩ ∈ x4 → (∃x7. (x7 = ⟨v0, x5⟩ ∧ x6 ∈ {∅}))))))}))

  `⟦Π x:1. 1⟧(γ)` is the set of functions on `{∅}` with values in `{∅}`. (The printer did not
  recognize this set as `Π(z∈x3). {∅}` because the codomain is constant.)

The justification of a line is in brackets: a rule of natural deduction with the lines it uses, or
`by` the lemmas `from` the lines that a chain of eliminations uses. `fix x, assume D` opens `∀I` and
`→I` together, and `fix x with D  [∃E k]` opens an `∃E` whose conclusion is the last line of the
block. A lemma used inside a proof can have free variables, those of the place where it is used.

`⊢ ⋆ : 1`: `⟦⋆⟧(γ) = ∅` has exactly one value (2), and it is in `⟦1⟧(γ) = {∅}` (4).

    lemmas used
      empty.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ∅)))))
      star.into : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ∅ → x2 ∈ {∅}))))))

    proof
     1   fix x0, x1, assume GU(x0), x1 ∈ {∅}
     2   (∃!x2. x2 = ∅)    [by empty.fun from 1]
     3     fix x2 with (x2 = ∅ ∧ (∀x3. (x3 = ∅ → x3 = x2)))    [∃E 2]
     4     ∅ uniquely ∈ {∅}    [by star.into from 1, 3]
     5 (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → ∅ uniquely ∈ {∅}))))    [∀I, →I 1–4]

`⊢ λx:1. x : Π x:1. 1`, with the lemmas `lam.fun` and `lam.into` and their proofs. `lam.fun`: the
value of `1` is `{∅}` (2), the graph of `x ↦ π₂(⟨γ, x⟩)` on it exists (4), and it is `⟦λx:1. x⟧(γ)`
(6), the only one (10). `lam.into`: `⟦Π x:1. 1⟧(γ)` is the set of functions on `{∅}` with values in
`{∅}` (5); the graph is a function on `{∅}` (6), its values are in `{∅}` (12), so it is in that set
(13). In `graph`, `x1` is `γ`.

    abbreviations
      v1 = ⟦λx:1. x⟧(v0)  :≡  v1 = {x3 | (∃x4. (x4 ∈ {∅} ∧ x3 = ⟨x4, π₂(⟨v0, x4⟩)⟩))}
      v1 = ⟦Π x:1. 1⟧(v0)  :≡  (∃x3. (x3 = {∅} ∧ v1 = {x4 | (x4 fun on x3 ∧ (∀x5∈x3. (∀x6. (⟨x5, x6⟩ ∈ x4 → (∃x7. (x7 = ⟨v0, x5⟩ ∧ x6 ∈ {∅}))))))}))
      v0 ∈ ⟦x:1⟧  :≡  v0 ∈ {x3 | (∃x4. (x4 ∈ {∅} ∧ (∃x5. (x5 ∈ {∅} ∧ x3 = ⟨x4, x5⟩))))}

    lemmas used
      unit.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = {∅})))))
      graph : (∀x2. ((∀x3∈x2. (∃!x4. x4 = π₂(⟨x1, x3⟩))) → (∃x3. x3 = {x4 | (∃x5∈x2. x4 = ⟨x5, π₂(⟨x1, x5⟩)⟩)})))
      body.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = {∅} → (∀x3∈x2. (∃!x4. x4 = π₂(⟨x1, x3⟩)))))))))
      lam.graph : (∀x0. (∀x1. (∀x2. ((∀x3. (x3 ∈ {∅} ↔ x3 ∈ x2)) → (∀x3. (x3 = {x4 | (∃x5∈x2. x4 = ⟨x5, π₂(⟨x1, x5⟩)⟩)} → x3 = ⟦λx:1. x⟧(x1)))))))
      val.mem : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = {∅} → (∀x3. (x3 ∈ {∅} ↔ x3 ∈ x2))))))))
      set.uniq : (∀x2. (∀x3. (x2 = ⟦λx:1. x⟧(x1) → (x3 = ⟦λx:1. x⟧(x1) → x2 = x3))))
      pi.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ⟦Π x:1. 1⟧(x1))))))
      lam.fn : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ⟦λx:1. x⟧(x1) → (∀x3. (x3 = {∅} → x2 fun on x3))))))))
      lam.ap : (∀x0. (∀x1. (∀x2. (x2 = ⟦λx:1. x⟧(x1) → (∀x3. (∀x4. (⟨x3, x4⟩ ∈ x2 ↔ (x3 ∈ {∅} ∧ x4 = π₂(⟨x1, x3⟩)))))))))
      intoT.congrTy : (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦x:1⟧ → (∀x2. (x2 = π₂(x1) → x2 ∈ {∅}))))))
      ext.pair : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 ∈ {∅} → (∀x3. (x3 = ⟨x1, x2⟩ → x3 ∈ ⟦x:1⟧))))))))

    lemma lam.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ⟦λx:1. x⟧(x1))))))
     1   fix x0, x1, assume GU(x0), x1 ∈ {∅}
     2   (∃!x2. x2 = {∅})    [by unit.fun from 1]
     3     fix x2 with (x2 = {∅} ∧ (∀x3. (x3 = {∅} → x3 = x2)))    [∃E 2]
     4     (∃x3. x3 = {x4 | (∃x5∈x2. x4 = ⟨x5, π₂(⟨x1, x5⟩)⟩)})    [by graph, body.fun from 1, 3]
     5       fix x3 with x3 = {x4 | (∃x5∈x2. x4 = ⟨x5, π₂(⟨x1, x5⟩)⟩)}    [∃E 4]
     6       x3 = ⟦λx:1. x⟧(x1)    [by lam.graph, val.mem from 1, 3, 5]
     7         fix x4, assume x4 = ⟦λx:1. x⟧(x1)
     8         x4 = x3    [by set.uniq from 6, 7]
     9       (∀x4. (x4 = ⟦λx:1. x⟧(x1) → x4 = x3))    [∀I, →I 7–8]
    10       (∃!x4. x4 = ⟦λx:1. x⟧(x1))    [from 6, 9]
    11 (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ⟦λx:1. x⟧(x1))))))    [∀I, →I 1–10]

    lemma lam.into : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ⟦λx:1. x⟧(x1) → x2 ∈ ⟦Π x:1. 1⟧(x1)))))))
     1   fix x0, x1, x2, assume GU(x0), x1 ∈ {∅}, x2 = ⟦λx:1. x⟧(x1)
     2   (∃!x3. x3 = ⟦Π x:1. 1⟧(x1))    [by pi.fun from 1]
     3     fix x3 with (x3 = ⟦Π x:1. 1⟧(x1) ∧ (∀x4. (x4 = ⟦Π x:1. 1⟧(x1) → x4 = x3)))    [∃E 2]
     4     x3 = ⟦Π x:1. 1⟧(x1)    [from 3]
     5       fix x4 with (x4 = {∅} ∧ x3 = {x5 | (x5 fun on x4 ∧ (∀x6∈x4. (∀x7. (⟨x6, x7⟩ ∈ x5 → (∃x8. (x8 = ⟨x1, x6⟩ ∧ x7 ∈ {∅}))))))})    [∃E 4]
     6       x2 fun on x4    [by lam.fn from 1, 5]
     7         fix x5, x6, assume x5 ∈ x4, ⟨x5, x6⟩ ∈ x2
     8         (x5 ∈ {∅} ∧ x6 = π₂(⟨x1, x5⟩))    [by lam.ap from 1, 7]
     9         x6 = π₂(⟨x1, x5⟩)    [from 8]
    10           fix x7 with (x7 = ⟨x1, x5⟩ ∧ x6 = π₂(x7))    [∃E 9]
    11           (∃x8. (x8 = ⟨x1, x5⟩ ∧ x6 ∈ {∅}))    [by intoT.congrTy, ext.pair from 1, 8, 10]
    12       (∀x5∈x4. (∀x6. (⟨x5, x6⟩ ∈ x2 → (∃x7. (x7 = ⟨x1, x5⟩ ∧ x6 ∈ {∅})))))    [∀I, →I 7–11]
    13       x2 ∈ x3    [from 5, 6, 12]
    14     x2 ∈ ⟦Π x:1. 1⟧(x1)    [from 3, 13]
    15 (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ⟦λx:1. x⟧(x1) → x2 ∈ ⟦Π x:1. 1⟧(x1)))))))    [∀I, →I 1–14]

    proof
     1   fix x0, x1, assume GU(x0), x1 ∈ {∅}
     2   (∃!x2. x2 = ⟦λx:1. x⟧(x1))    [by lam.fun from 1]
     3     fix x2 with (x2 = ⟦λx:1. x⟧(x1) ∧ (∀x3. (x3 = ⟦λx:1. x⟧(x1) → x3 = x2)))    [∃E 2]
     4     ⟦λx:1. x⟧(x1) uniquely ∈ ⟦Π x:1. 1⟧(x1)    [by lam.into from 1, 3]
     5 (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → ⟦λx:1. x⟧(x1) uniquely ∈ ⟦Π x:1. 1⟧(x1)))))    [∀I, →I 1–4]

## Remarks

- The metatheory is classical.
- `⟦W⟧` is a set of codes of well-founded trees, and `⟦sup a f⟧` is not the pair `⟨a, f⟩`.
- `ZFC ⊢` in the older `interpretation` is obtained by completeness. The translation of a term is an explicit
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
- The rules `app` and `eta` have the premises that `A` and `B` are types, because the
  interpretation needs them. The rules `fst`, `snd`, `sigEta`, `wrec` and `wrecB` would need such
  premises too, once the category with families covers `Σ` and `W`.

Build with `lake build` (Lean 4.37.0).

Licence: MIT No Attribution (MIT-0); see `LICENSE`.
