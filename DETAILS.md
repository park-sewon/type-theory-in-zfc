# Details

This file complements the [README](README.md). It lists the definitions to read, the source files,
the rules of the type theory, and the printed proofs.

## What to read

Lean checks the proofs, so to trust the theorem one reads only the definitions in its statement,

    theorem Model.interpretation (d : Der Γ j) : Prf ZFC [] (judg Γ j)

ZFC and its proofs:

- [`Fml`](TTinZFC/FOL.lean#L15), the formulas, with de Bruijn variables;
- [`Prf`](TTinZFC/FOL.lean#L121), natural deduction;
- [`ZFC`](TTinZFC/ZFC.lean#L110), the axioms;
- [`fGU`](TTinZFC/ZFC.lean#L130), the formula `GU(U)`: `U` is a Grothendieck universe with an
  infinite element. The formula `judg` writes it [`GUf`](TTinZFC/Lib.lean#L26)`⟨u⟩`, which is
  `fGU` with its variable at `u`.

To check that the axioms and `GU` say what they should, read
[`zfc_iff`](TTinZFC/ZFC.lean#L195) and [`sat_fGU`](TTinZFC/ZFC.lean#L175), which
state what the axioms and `fGU` mean in a structure, and the soundness of natural deduction,
[`Prf.sound`](TTinZFC/FOL.lean#L138). They are not an interpretation of the type theory,
and nothing else uses them.

The type theory:

- [`Tm`](TTinZFC/TT.lean#L11), the raw terms;
- [`J`](TTinZFC/TT.lean#L48), the judgements;
- [`Der`](TTinZFC/TT.lean#L59), the derivations.

The formula of a judgement:

- [`judg`](TTinZFC/Model.lean#L430), the closed formula of a judgement;
- [`ctx`](TTinZFC/Model.lean#L51) and [`den`](TTinZFC/Model.lean#L39), the formulas of a
  context and of a raw term;
- [`In`](TTinZFC/Cat.lean#L24) and [`InT`](TTinZFC/CwF.lean#L24), membership in a set and in a
  family of sets given by formulas;
- the formulas from which `den` and `ctx` are built: [`compF`](TTinZFC/Cat.lean#L53),
  [`extF`](TTinZFC/CwF.lean#L96), [`pF`](TTinZFC/CwF.lean#L161),
  [`qF`](TTinZFC/CwF.lean#L163), [`constF`](TTinZFC/CwF.lean#L535),
  [`UF`](TTinZFC/CwF.lean#L553), [`EmpF`](TTinZFC/CwF.lean#L555),
  [`OneF`](TTinZFC/CwF.lean#L557), [`BotF`](TTinZFC/CwF.lean#L559),
  [`lamF`](TTinZFC/CwF.lean#L433), [`piF`](TTinZFC/Pi.lean#L22) and
  [`appF`](TTinZFC/Pi.lean#L26), and the formulas of the library that they use:
  [`Emp`](TTinZFC/Lib.lean#L49), [`One`](TTinZFC/Lib.lean#L55),
  [`Up`](TTinZFC/Lib.lean#L51), [`Pair`](TTinZFC/Lib.lean#L53),
  [`Fst`](TTinZFC/Lib.lean#L65), [`Snd`](TTinZFC/Lib.lean#L67),
  [`Ap`](TTinZFC/Lib.lean#L69) and [`Fn`](TTinZFC/Lib.lean#L71).

For [`consistency`](TTinZFC/Model.lean#L536), read also
[`ZFCU`](TTinZFC/Model.lean#L533), ZFC with the axiom `∃U. GU(U)`.

To trust that [`Model.proof`](TTinZFC/Model.lean#L494) computes a ZFC proof, and not only that
one exists, read the proof terms [`Pf`](TTinZFC/Proof.lean#L112) and the checker
[`check`](TTinZFC/Proof.lean#L450) with [`inferL`](TTinZFC/Proof.lean#L154). The theorem
[`proof_check`](TTinZFC/Model.lean#L497) says that `check` accepts `Model.proof d`, and
[`check_sound`](TTinZFC/Proof.lean#L454) that what `check` accepts is a proof in `Prf`.

## Files

The source files are in the directory `TTinZFC`, and each comes after the files it imports.
[`TTinZFC.lean`](TTinZFC.lean) imports them all.

| File | Contents |
|---|---|
| [`FOL.lean`](TTinZFC/FOL.lean) | formulas, natural deduction, its soundness, and admissible rules |
| [`ZFC.lean`](TTinZFC/ZFC.lean) | the axioms of ZFC, `GU`, and what they mean in a structure (`zfc_iff`, `sat_fGU`) |
| [`TT.lean`](TTinZFC/TT.lean) | raw terms and derivations `Der Γ j` |
| [`Proof.lean`](TTinZFC/Proof.lean) | ZFC proofs as data: proof terms `Pf` with named lemmas, the checker `check`, and `check_sound` |
| [`SimpAttr.lean`](TTinZFC/SimpAttr.lean) | the simp set `zsimp` |
| [`Thm.lean`](TTinZFC/Thm.lean) | checked proofs `Thm Γ φ`; formulas with parameters `F n`; the notation `fml%` with names; the normal form `zsimp` |
| [`Tactic.lean`](TTinZFC/Tactic.lean) | tactics that build a `Thm`, with variables and hypotheses bound by name |
| [`Lib.lean`](TTinZFC/Lib.lean) | a library of ZFC theorems: `∅`, `{∅}`, pairs and their projections, `A × B`, the image and the graph of a definable function, and sets of functions |
| [`Struct.lean`](TTinZFC/Struct.lean) | categories with families, abstractly (no ZFC): a category whose homs carry an equivalence (`ECat`), and a CwF over it (`ECwF`), with all laws and congruences up to the equivalences |
| [`Cat.lean`](TTinZFC/Cat.lean) | the category of sets in ZFC: the objects are the ZFC-definable sets, the morphisms the ZFC-definable functions, and the laws hold up to ZFC-provable equality |
| [`CwF.lean`](TTinZFC/CwF.lean) | the CwF on it: types and terms as formulas, reindexing, context extension, the laws up to ZFC-provable equality; `Type`, `0`, `1`; the instances `setsCat : ECat` and `sets : ECwF setsCat` |
| [`Pi.lean`](TTinZFC/Pi.lean) | `Π` in the CwF: `Π(γ)` is the set of functions `f` on `A(γ)` with `f(x) ∈ B(⟨γ, x⟩)`, `λ` is a graph, `app` is application; β, η, congruence, stability under reindexing |
| [`Model.lean`](TTinZFC/Model.lean) | the interpretation in the CwF: formulas of raw terms and contexts, the substitution lemma, `translate` (into objects, types and terms of `sets`), `judg`, `proof`, `proof_check`, `interpretation`, `noUniverse` and `consistency` |
| [`Print.lean`](TTinZFC/Print.lean) | printing ZFC proofs, with lemmas and abbreviations: in full (`full`), as the lemmas used and the main proof (`summary`), or with chains of eliminations collapsed and chosen lemmas proved (`readable`) |
| [`ModelExamples.lean`](TTinZFC/ModelExamples.lean) | `⊢ ⋆ : 1`, `x : 1 ⊢ x ≡ ⋆ : 1`, a derivation by `sub` and `wk`, `⊢ λx:1. x : Π x:1. 1`, β and η: translated and checked; the substitution lemma for `(λy:1. x)[⋆/x]`, the library, and the laws of the category and of the CwF at `{∅}`, checked; the printed proofs; the axioms used |

## Rules

The function [`translate`](TTinZFC/Model.lean#L278) interprets each rule of
[`Der`](TTinZFC/TT.lean#L59) as follows. An equality of types or of terms is a ZFC proof that
two formulas have the same values, and `FEq.refl`, `FEq.symm` and `FEq.trans` are reflexivity,
symmetry and transitivity of this equality.

| Rule | CwF operation |
|---|---|
| `var` | the variable [`q`](TTinZFC/CwF.lean#L259) of the extension [`ext`](TTinZFC/CwF.lean#L253), with the type reindexed along [`p`](TTinZFC/CwF.lean#L258) and the [weakening lemma](TTinZFC/Model.lean#L125) |
| `wk` | reindexing along [`p`](TTinZFC/CwF.lean#L258), with the [weakening lemma](TTinZFC/Model.lean#L125) |
| `sub` | reindexing along [`⟨id, a⟩`](TTinZFC/Model.lean#L265), with the [substitution lemma](TTinZFC/Model.lean#L136) |
| `rflTy`, `symTy`, `trTy`, `rfl`, `sym`, `tr` | `FEq.refl`, `FEq.symm`, `FEq.trans` |
| `conv`, `convEq` | the conversion of a term along equal types, [`Tm.conv`](TTinZFC/CwF.lean#L85) |
| `congTy`, `cong` | reindexing along `⟨id, a⟩` and `⟨id, a'⟩`, which are equal by [`pair_congr`](TTinZFC/CwF.lean#L371) |
| `univ` | the type [`U`](TTinZFC/CwF.lean#L662), with the value `U` |
| `el`, `elEq` | [`El`](TTinZFC/CwF.lean#L671): a term of `U` is a type with the same formula |
| `empty` | [`emptyU`](TTinZFC/CwF.lean#L666): `∅ ∈ U` |
| `abort` | [`abort`](TTinZFC/CwF.lean#L672): the formula `⊥`, which is a term of any type where `0` has a term |
| `unit` | [`unitU`](TTinZFC/CwF.lean#L668): `{∅} ∈ U` |
| `star` | [`star`](TTinZFC/CwF.lean#L669): `∅ ∈ {∅}` |
| `unitEta` | [`unit_eta`](TTinZFC/CwF.lean#L617): every term of `1` is `⋆` |
| `pi` | [`Pi`](TTinZFC/Pi.lean#L775) |
| `piEq` | [`pi_congr`](TTinZFC/Pi.lean#L280) |
| `lam` | [`lam`](TTinZFC/Pi.lean#L777) |
| `lamEq` | [`lam_congr`](TTinZFC/Pi.lean#L458) |
| `app` | [`app`](TTinZFC/Pi.lean#L782), with the [substitution lemma](TTinZFC/Model.lean#L136) for `B[a]` |
| `beta` | [`pi_beta`](TTinZFC/Pi.lean#L639), with the [substitution lemma](TTinZFC/Model.lean#L136) for `t[a]` |
| `eta` | [`pi_eta`](TTinZFC/Pi.lean#L674), with the [weakening lemma](TTinZFC/Model.lean#L125) for `f` |

## Printed proofs

The file [`Print.lean`](TTinZFC/Print.lean) prints proof terms in three modes. `Print.summary`
prints a proof as the lemmas it uses, by name and statement (with the lemmas each of them uses in
turn), and then the main proof; `Print.full` prints every lemma with its proof. `Print.readable`
prints chosen lemmas with their proofs, and collapses each chain of `∀E`, `→E`, `∧E`, `∧I`, `↔E`,
`∃I` and `=E` into one line, `[by L from 3, 5]`: the lemmas `L` and the lines that the chain uses.
[`ModelExamples.lean`](TTinZFC/ModelExamples.lean) prints `⊢ ⋆ : 1`, `⊢ λx:1. x : Π x:1. 1` and
`⊢ (λx:1. x) ⋆ ≡ ⋆ : 1` and checks them.

### Sizes

The table gives the number of steps and lemmas of each proof term, and the number of lines of the
main proof, without the lemmas it uses, in each mode. The last column counts the full expansion,
with all lemmas.

| Derivation | ZFC proof steps | lemmas | readable | summary | full expansion, with all lemmas |
|---|---|---|---|---|---|
| `⊢ ⋆ : 1` | 196 | 9 | 5 | 27 | 199 |
| `⊢ λx:1. x : Π x:1. 1` | 2932 | 58 | 5 | 27 | 2448 |
| `⊢ (λx:1. x) ⋆ ≡ ⋆ : 1` | 3918 | 76 | 9 | 48 | 3195 |

### Notation

The printer abbreviates formulas as follows. Variables are `x0, x1, …`; in `judg`, `x0` is the
universe `U` and `x1` is `γ`.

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

### The proof for `⊢ λx:1. x : Π x:1. 1`

This is the readable proof, with the lemmas `lam.fun` and `lam.into` and their proofs. `lam.fun`:
the value of `1` is `{∅}` (2), the graph of `x ↦ π₂(⟨γ, x⟩)` on it exists (4), and it is
`⟦λx:1. x⟧(γ)` (6), the only one (10). `lam.into`: `⟦Π x:1. 1⟧(γ)` is the set of functions on `{∅}`
with values in `{∅}` (5); the graph is a function on `{∅}` (6), its values are in `{∅}` (12), so it
is in that set (13). In `graph`, `x1` is `γ`.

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

The following remarks concern choices in the formalization.

- The metatheory is classical.
- In the CwF, the objects are the ZFC-definable sets, the morphisms the ZFC-definable functions,
  types and terms ZFC-definable families; all laws hold up to ZFC-provable equality (a theorem
  that two formulas have the same values). There are no quotients.
- The laws of morphisms are stated over a class `P(x)` (a formula), not only over a set: `FunC P f`,
  `FEqC P f g`, with `Fun X = FunC (In X)` and `FEq X = FEqC (In X)`. Under a binder, `P` becomes
  `upC P`, the pairs `⟨x, a⟩` with `P(x)` and `a` any set, and `σ` becomes `⟨σ∘p, q⟩`. So the
  substitution lemma goes under `λx:A` with no premise about `⟦A⟧`.
- Free variables of an axiom are parameters, read universally.
- The rules `app` and `eta` have the premises that `A` and `B` are types, as in textbooks. The
  interpretation of `app` uses both premises, and that of `eta` uses the premise for `A`.
- The raw term `abort t` is interpreted by the formula `⊥`, which defines no set. The rule
  `abort` has the premise `t : 0`, so the interpretation of its context has no element, and `⊥`
  is then a term of every type.
