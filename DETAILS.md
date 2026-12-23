# Details

This file complements the [README](README.md). It lists the definitions to read, the source files,
the rules of the type theory, and the printed proofs.

## What to read

Lean checks the proofs, so to trust the theorem one reads only the definitions in its statement,

    theorem Model.interpretation (d : Der Γ j) : Prf ZFC [] (judg Γ j)

ZFC and its proofs:

- [`Fml`](TTinZFC/FOL.lean#L18), the formulas, with de Bruijn variables;
- [`Prf`](TTinZFC/FOL.lean#L124), natural deduction;
- [`ZFC`](TTinZFC/ZFC.lean#L110), the axioms;
- [`fGU`](TTinZFC/ZFC.lean#L130), the formula `GU(U)`: `U` is a Grothendieck universe with an
  infinite element. The formula `judg` writes it [`GUf`](TTinZFC/Lib.lean#L28)`⟨u⟩`, which is
  `fGU` with its variable at `u`.

To check that the axioms and `GU` say what they should, read
[`zfc_iff`](TTinZFC/ZFC.lean#L195) and [`sat_fGU`](TTinZFC/ZFC.lean#L175), which
state what the axioms and `fGU` mean in a structure, and the soundness of natural deduction,
[`Prf.sound`](TTinZFC/FOL.lean#L141). They are not an interpretation of the type theory,
and nothing else uses them.

The type theory:

- [`Tm`](TTinZFC/TT.lean#L15), the raw terms;
- [`J`](TTinZFC/TT.lean#L95), the judgements;
- [`Der`](TTinZFC/TT.lean#L113), the derivations;
- [`Ctx`](TTinZFC/TT.lean#L229), the well-formed contexts. The theorem
  [`Der.ctx`](TTinZFC/TT.lean#L236) says that the context of a derivable judgement is well
  formed.

The formula of a judgement:

- [`judg`](TTinZFC/Model.lean#L804), the closed formula of a judgement;
- [`ctx`](TTinZFC/Model.lean#L70) and [`den`](TTinZFC/Model.lean#L39), the formulas of a
  context and of a raw term;
- [`In`](TTinZFC/Cat.lean#L24) and [`InT`](TTinZFC/CwF.lean#L24), membership in a set and in a
  family of sets given by formulas;
- the formulas from which `den` and `ctx` are built: [`compF`](TTinZFC/Cat.lean#L53),
  [`extF`](TTinZFC/CwF.lean#L103), [`pF`](TTinZFC/CwF.lean#L168),
  [`qF`](TTinZFC/CwF.lean#L170), [`constF`](TTinZFC/CwF.lean#L607),
  [`UF`](TTinZFC/CwF.lean#L625), [`EmpF`](TTinZFC/CwF.lean#L627),
  [`OneF`](TTinZFC/CwF.lean#L629), [`BotF`](TTinZFC/CwF.lean#L631),
  [`pairF`](TTinZFC/CwF.lean#L172), [`lamF`](TTinZFC/CwF.lean#L505),
  [`varF`](TTinZFC/Model.lean#L34), [`piF`](TTinZFC/Pi.lean#L22),
  [`appF`](TTinZFC/Pi.lean#L26), [`IdOp`](TTinZFC/Id.lean#L17),
  [`BoolF`](TTinZFC/Bool.lean#L17), [`IteF`](TTinZFC/Bool.lean#L20),
  [`sigF`](TTinZFC/Sig.lean#L24) with [`SigOp`](TTinZFC/Sig.lean#L21),
  [`allF`](TTinZFC/Prop.lean#L22) with [`AllOp`](TTinZFC/Prop.lean#L19),
  [`wF`](TTinZFC/W.lean#L27) with [`WOp`](TTinZFC/W.lean#L25),
  [`supF`](TTinZFC/W.lean#L31) with [`SupOp`](TTinZFC/W.lean#L29), and
  [`recF`](TTinZFC/W.lean#L240) with [`RecAt`](TTinZFC/W.lean#L237) and
  [`StepD`](TTinZFC/W.lean#L234);
- the formulas of the library that they use: [`Emp`](TTinZFC/Lib.lean#L51),
  [`One`](TTinZFC/Lib.lean#L57), [`Two`](TTinZFC/Lib.lean#L59),
  [`Up`](TTinZFC/Lib.lean#L53), [`Pair`](TTinZFC/Lib.lean#L55),
  [`Fst`](TTinZFC/Lib.lean#L69), [`Snd`](TTinZFC/Lib.lean#L71),
  [`Ap`](TTinZFC/Lib.lean#L73), [`Fn`](TTinZFC/Lib.lean#L81) and
  [`Suc`](TTinZFC/Lib.lean#L75);
- the formulas of the trees: [`Wt`](TTinZFC/Trees.lean#L43), the set of trees, which are the
  elements of every set closed ([`Closed`](TTinZFC/Trees.lean#L40)) under
  [`Sup`](TTinZFC/Trees.lean#L36); `Sup` is built from [`SupP`](TTinZFC/Trees.lean#L34),
  [`Lab`](TTinZFC/Trees.lean#L29) and [`Cons`](TTinZFC/Trees.lean#L31), and `Closed` uses
  [`FnTo`](TTinZFC/Trees.lean#L38); the value of the recursion
  [`ValT`](TTinZFC/Trees.lean#L942) is given by an attempt
  [`AttT`](TTinZFC/Trees.lean#L936).

The theorem [`interpretation_ctx`](TTinZFC/Model.lean#L880) says that ZFC proves
that `⟦Γ⟧` defines exactly one set, for the context `Γ` of a derivation. Its statement uses only
`ctx` and `GUf`.

For [`consistency`](TTinZFC/Model.lean#L915), read also
[`ZFCU`](TTinZFC/Model.lean#L912), ZFC with the axiom `∃U. GU(U)`.

To trust that [`Model.proof`](TTinZFC/Model.lean#L868) computes a ZFC proof, and not only that
one exists, read the proof terms [`Pf`](TTinZFC/Proof.lean#L112) and the checker
[`check`](TTinZFC/Proof.lean#L450) with [`inferL`](TTinZFC/Proof.lean#L154). The theorem
[`proof_check`](TTinZFC/Model.lean#L871) says that `check` accepts `Model.proof d`, and
[`check_sound`](TTinZFC/Proof.lean#L454) that what `check` accepts is a proof in `Prf`.

## Files

The source files are in the directory `TTinZFC`, and each comes after the files it imports.
[`TTinZFC.lean`](TTinZFC.lean) imports them all. The file [`LargeExamples.lean`](LargeExamples.lean),
in the top directory, imports `ModelExamples.lean`.

| File | Contents |
|---|---|
| [`FOL.lean`](TTinZFC/FOL.lean) | formulas, natural deduction, its soundness, and admissible rules |
| [`ZFC.lean`](TTinZFC/ZFC.lean) | the axioms of ZFC, `GU`, and what they mean in a structure (`zfc_iff`, `sat_fGU`) |
| [`TT.lean`](TTinZFC/TT.lean) | raw terms, renaming and substitution, derivations `Der Γ j`, and well-formed contexts (`Ctx`, `Der.ctx`) |
| [`Proof.lean`](TTinZFC/Proof.lean) | ZFC proofs as data: proof terms `Pf` with named lemmas, the checker `check`, and `check_sound` |
| [`SimpAttr.lean`](TTinZFC/SimpAttr.lean) | the simp set `zsimp` |
| [`Thm.lean`](TTinZFC/Thm.lean) | checked proofs `Thm Γ φ`; formulas with parameters `F n`; the notation `fml%` with names; the normal form `zsimp` |
| [`Tactic.lean`](TTinZFC/Tactic.lean) | tactics that build a `Thm`, with variables and hypotheses bound by name |
| [`Lib.lean`](TTinZFC/Lib.lean) | a library of ZFC theorems: `∅`, `{∅}`, `{∅, {∅}}`, pairs and their projections, `A × B`, `ω`, the image and the graph of a definable function, sets of functions, and the closure of a universe `U` under subsets of its elements, pairs, unions, power sets, products and sets of functions, with `ω ∈ U` |
| [`Struct.lean`](TTinZFC/Struct.lean) | categories with families, abstractly (no ZFC): a category whose homs carry an equivalence (`ECat`), and a CwF over it (`ECwF`), with all laws and congruences up to the equivalences |
| [`Cat.lean`](TTinZFC/Cat.lean) | the category of definable sets in ZFC: the objects are the definable sets, the morphisms the ZFC-definable functions, and the laws hold up to ZFC-provable equality |
| [`CwF.lean`](TTinZFC/CwF.lean) | the CwF on it: types and terms as formulas, reindexing, context extension, the laws up to ZFC-provable equality; `Type`, `0`, `1`; the instances `setsCat : ECat` and `sets : ECwF setsCat` |
| [`Pi.lean`](TTinZFC/Pi.lean) | `Π` in the CwF: `Π(γ)` is the set of functions `f` on `A(γ)` with `f(x) ∈ B(⟨γ, x⟩)`, `λ` is a graph, `app` is application; β, η, congruence, stability under reindexing |
| [`Id.lean`](TTinZFC/Id.lean) | `Id` in the CwF: `Id(γ) = {z ∈ {∅} \| a(γ) = b(γ)}`, `refl = ∅`; reflection, UIP, `Id ∈ U` |
| [`Bool.lean`](TTinZFC/Bool.lean) | `2 = {∅, {∅}}` in the CwF, with `tt = {∅}`, `ff = ∅` and `ite` by cases on the value of the condition; the computation rules |
| [`Sig.lean`](TTinZFC/Sig.lean) | `Σ` in the CwF: the set of pairs `⟨a, b⟩` with `a ∈ A(γ)` and `b ∈ B(⟨γ, a⟩)`; pairs, projections, η |
| [`Prop.lean`](TTinZFC/Prop.lean) | `Prop = {∅, {∅}}` in the CwF, `PLift p = p`, `∀` as a subset of `{∅}`; introduction, elimination, proof irrelevance, `PLift ⊥` empty |
| [`Trees.lean`](TTinZFC/Trees.lean) | well-founded trees in ZFC, as sets of paths: the set of trees, closure under `sup`, injectivity of `sup`, induction, and existence and uniqueness of the function defined by recursion |
| [`W.lean`](TTinZFC/W.lean) | `W` in the CwF: the set of trees of the family `λ(γ) = {⟨a, B(⟨γ, a⟩)⟩ \| a ∈ A(γ)}`, `sup`, and `wrec` as the value of the recursion; its computation rule, congruence and stability under reindexing |
| [`Model.lean`](TTinZFC/Model.lean) | the interpretation in the CwF: formulas of raw terms and contexts, the renaming and substitution lemmas, the context of the step of `wrec` (`whCtx`), `translate` (into objects, types and terms of `sets`), `judg`, `proof`, `proof_check`, `interpretation`, `interpretation_ctx`, `noUniverse` and `consistency` |
| [`Print.lean`](TTinZFC/Print.lean) | printing ZFC proofs, with lemmas and abbreviations: in full (`full`), as the lemmas used and the main proof (`summary`), or with chains of eliminations collapsed and chosen lemmas proved (`readable`) |
| [`ModelExamples.lean`](TTinZFC/ModelExamples.lean) | `⊢ ⋆ : 1`, `x : 1 ⊢ x ≡ ⋆ : 1`, a derivation by `sub` and `wk`, `⊢ λx:1. x : Π x:1. 1`, β and η, the polymorphic identity, symmetry of `Id`, transport, `Id 2 tt ff → 0`, `A → A : Type`, the first projection, `snd ⟨⋆, ⋆⟩ ≡ ⋆` and η for `Σ`, `∀p:Prop. p → p` with a proof, `PLift ⊥ → 0`, and `ℕ` as a W-type with zero, successor and `isZero 0 ≡ tt`: translated and checked, except transport and `isZero 0 ≡ tt`; the substitution lemma for `(λy:1. x)[⋆/x]`, the library, and the laws of the category and of the CwF at `{∅}`, checked; the printed proofs; the axioms used |
| [`LargeExamples.lean`](LargeExamples.lean) | the proofs of transport and `isZero 0 ≡ tt`, translated and checked; the separate target `LargeExamples`, not built by `lake build`, which needs about 8.5 GB of memory |

## Rules

The function [`translate`](TTinZFC/Model.lean#L390) interprets each rule of
[`Der`](TTinZFC/TT.lean#L113) as follows. An equality of types or of terms is a ZFC proof that
two formulas have the same values, and `FEq.refl`, `FEq.symm` and `FEq.trans` are reflexivity,
symmetry and transitivity of this equality.

| Rule | CwF operation |
|---|---|
| `var` | the variable [`q`](TTinZFC/CwF.lean#L266) of the extension [`ext`](TTinZFC/CwF.lean#L260), with the type reindexed along [`p`](TTinZFC/CwF.lean#L265) and the [weakening lemma](TTinZFC/Model.lean#L184) |
| `wk` | reindexing along [`p`](TTinZFC/CwF.lean#L265), with the [weakening lemma](TTinZFC/Model.lean#L184) |
| `sub` | reindexing along [`⟨id, a⟩`](TTinZFC/Model.lean#L324), with the [substitution lemma](TTinZFC/Model.lean#L195) |
| `rflTy`, `symTy`, `trTy`, `rfl`, `sym`, `tr` | `FEq.refl`, `FEq.symm`, `FEq.trans` |
| `conv`, `convEq` | the conversion of a term along equal types, [`Tm.conv`](TTinZFC/CwF.lean#L92) |
| `congTy`, `cong` | reindexing along `⟨id, a⟩` and `⟨id, a'⟩`, which are equal by [`pair_congr`](TTinZFC/CwF.lean#L378) |
| `univ` | the type [`U`](TTinZFC/CwF.lean#L734), with the value `U` |
| `el`, `elEq` | [`El`](TTinZFC/CwF.lean#L743): a term of `U` is a type with the same formula |
| `empty` | [`emptyU`](TTinZFC/CwF.lean#L738): `∅ ∈ U` |
| `abort` | [`abort`](TTinZFC/CwF.lean#L744): the formula `⊥`, which is a term of any type where `0` has a term |
| `unit` | [`unitU`](TTinZFC/CwF.lean#L740): `{∅} ∈ U` |
| `star` | [`star`](TTinZFC/CwF.lean#L741): `∅ ∈ {∅}` |
| `unitEta` | [`unit_eta`](TTinZFC/CwF.lean#L689): every term of `1` is `⋆` |
| `pi` | [`Pi`](TTinZFC/Pi.lean#L851) |
| `piEq` | [`pi_congr`](TTinZFC/Pi.lean#L280) |
| `lam` | [`lam`](TTinZFC/Pi.lean#L856) |
| `lamEq` | [`lam_congr`](TTinZFC/Pi.lean#L458) |
| `app` | [`app`](TTinZFC/Pi.lean#L861), with the [substitution lemma](TTinZFC/Model.lean#L195) for `B[a]` |
| `beta` | [`pi_beta`](TTinZFC/Pi.lean#L639), with the [substitution lemma](TTinZFC/Model.lean#L195) for `t[a]` |
| `eta` | [`pi_eta`](TTinZFC/Pi.lean#L674), with the [weakening lemma](TTinZFC/Model.lean#L184) for `f` |
| `piU` | [`pi_intoU`](TTinZFC/Pi.lean#L820): `U` is closed under unions of families ([`guUnion`](TTinZFC/Lib.lean#L589)) and sets of functions ([`guFun`](TTinZFC/Lib.lean#L755)) |
| `id` | [`IdOp`](TTinZFC/Id.lean#L17) composed with `⟨a, b⟩`, a type by [`op_fun`](TTinZFC/CwF.lean#L410) |
| `idU` | [`id_intoU`](TTinZFC/Id.lean#L70): a subset of `{∅}` is in `U` |
| `idEq` | [`comp_congrR`](TTinZFC/Cat.lean#L202) and [`pair_congr`](TTinZFC/CwF.lean#L378); the type `A` is not used |
| `refl` | [`refl_into`](TTinZFC/Id.lean#L86): `∅` is an element of the value of `Id a a` |
| `reflect` | [`id_reflect`](TTinZFC/Id.lean#L105): an element of `Id(γ)` gives `a(γ) = b(γ)` |
| `uip` | [`id_uip`](TTinZFC/Id.lean#L126): the only element of `Id(γ)` is `∅` |
| `bool`, `tt`, `ff` | [`BoolT`](TTinZFC/Bool.lean#L244), with [`Bool_intoU`](TTinZFC/Bool.lean#L34), [`tt_into`](TTinZFC/Bool.lean#L45) and [`ff_into`](TTinZFC/Bool.lean#L55) |
| `ite` | [`BoolT.ite`](TTinZFC/Bool.lean#L250), by [`ite_into`](TTinZFC/Bool.lean#L109), with the [substitution lemma](TTinZFC/Model.lean#L195) for `C[c]`, `C[tt]` and `C[ff]` |
| `iteT`, `iteF` | [`ite_tt`](TTinZFC/Bool.lean#L159), [`ite_ff`](TTinZFC/Bool.lean#L180) |
| `sig` | [`Sig`](TTinZFC/Sig.lean#L301) |
| `sigU` | [`sig_intoU`](TTinZFC/Sig.lean#L124): `U` is closed under unions of families, products ([`guProd`](TTinZFC/Lib.lean#L740)) and subsets of its elements ([`guSub`](TTinZFC/Lib.lean#L578)) |
| `sigEq` | [`lam_congr`](TTinZFC/Pi.lean#L458), composed with `SigOp` |
| `pair` | [`pair_intoSig`](TTinZFC/Sig.lean#L158), with the [substitution lemma](TTinZFC/Model.lean#L195) for `B[a]` |
| `fst`, `snd` | [`fst_into`](TTinZFC/Sig.lean#L207), and [`snd_into`](TTinZFC/Sig.lean#L234) with the [substitution lemma](TTinZFC/Model.lean#L195) for `B[fst p]` |
| `fstB`, `sndB` | [`p_pair`](TTinZFC/CwF.lean#L280), [`q_pair`](TTinZFC/CwF.lean#L301) |
| `sigEta` | [`sig_eta`](TTinZFC/Sig.lean#L257): every element of `Σ(γ)` is a pair |
| `prop` | [`PropT.U`](TTinZFC/Prop.lean#L229): `{∅, {∅}} ∈ U` |
| `plift` | [`prop_intoU`](TTinZFC/Prop.lean#L82): `PLift p` has the formula of `p`, a subset of `{∅}`, so it is in `U` |
| `all` | [`all_intoProp`](TTinZFC/Prop.lean#L96) |
| `allEq` | [`lam_congr`](TTinZFC/Pi.lean#L458), composed with `AllOp` |
| `allI` | [`all_intro`](TTinZFC/Prop.lean#L108) |
| `allE` | [`all_elim`](TTinZFC/Prop.lean#L140), with the [substitution lemma](TTinZFC/Model.lean#L195) for `P[a]` |
| `irr` | [`prop_irr`](TTinZFC/Prop.lean#L177): the only element of a subset of `{∅}` is `∅` |
| `exf` | [`abort`](TTinZFC/CwF.lean#L744), as for `abort`, with [`bot_empty`](TTinZFC/Prop.lean#L202): `PLift ⊥` is empty |
| `W` | [`WT`](TTinZFC/W.lean#L1482): the set of trees exists by [`wEx`](TTinZFC/Trees.lean#L668) |
| `WU` | [`W_intoU`](TTinZFC/W.lean#L75): `W(γ)` is a subset of `𝒫𝒫(N × M) ∈ U`, for an inductive set `N ∈ U` ([`guInd`](TTinZFC/Lib.lean#L785)) and `M = A(γ) ∪ ⋃_{a ∈ A(γ)} B(⟨γ, a⟩)` |
| `WEq` | [`lam_congr`](TTinZFC/Pi.lean#L458), composed with `WOp` |
| `sup` | [`sup_fun`](TTinZFC/W.lean#L160) and [`sup_into`](TTinZFC/W.lean#L203), by [`supEx`](TTinZFC/Trees.lean#L779), with the [substitution lemma](TTinZFC/Model.lean#L195) for `B[a]` and the [weakening lemma](TTinZFC/Model.lean#L184) for `W` |
| `wrec` | [`rec_fun`](TTinZFC/W.lean#L1064) and [`rec_into`](TTinZFC/W.lean#L1084), by existence ([`recEx`](TTinZFC/Trees.lean#L1180)) and uniqueness ([`recUniq`](TTinZFC/Trees.lean#L952)) of the recursion, in the context of the step [`whCtx`](TTinZFC/Model.lean#L363); with the [substitution lemma](TTinZFC/Model.lean#L195) for `C[w]` |
| `wrecEq` | [`rec_eq`](TTinZFC/W.lean#L1108), by [`recEx`](TTinZFC/Trees.lean#L1180) for the two steps `d` and `d'` |
| `wrecB` | [`rec_betaR`](TTinZFC/W.lean#L1445), by [`recStep`](TTinZFC/Trees.lean#L1054) and uniqueness, which uses the injectivity of `sup` ([`supInj`](TTinZFC/Trees.lean#L900)), with the [renaming lemma](TTinZFC/Model.lean#L102) for `A`, `B`, `d` and `f`, and the [substitution lemma](TTinZFC/Model.lean#L143) for `d[a, f, λb. wrec(f b)]` |

## Printed proofs

The file [`Print.lean`](TTinZFC/Print.lean) prints proof terms in three modes. `Print.summary`
prints a proof as the lemmas it uses, by name and statement (with the lemmas each of them uses in
turn), and then the main proof; `Print.full` prints every lemma with its proof. `Print.readable`
prints chosen lemmas with their proofs, and collapses each chain of `∀E`, `→E`, `∧E`, `∧I`, `↔E`,
`∃I` and `=E` into one line, `[by L from 3, 5]`: the lemmas `L` and the lines that the chain uses.
[`ModelExamples.lean`](TTinZFC/ModelExamples.lean) prints `⊢ ⋆ : 1`, `⊢ λx:1. x : Π x:1. 1`,
`⊢ (λx:1. x) ⋆ ≡ ⋆ : 1` and `⊢ λA:Type. λx:A. x : Π A:Type. Π x:A. A`, and checks the proofs of
all its derivations.

### Sizes

The first table gives, for the printed derivations, the number of steps and lemmas of each proof
term, and the number of lines of the main proof, without the lemmas it uses, in each mode. The last
column counts the full expansion, with all lemmas.

| Derivation | ZFC proof steps | lemmas | readable | summary | full expansion, with all lemmas |
|---|---|---|---|---|---|
| `⊢ ⋆ : 1` | 196 | 9 | 5 | 27 | 199 |
| `⊢ λx:1. x : Π x:1. 1` | 2952 | 59 | 5 | 27 | 2475 |
| `⊢ (λx:1. x) ⋆ ≡ ⋆ : 1` | 3938 | 77 | 9 | 48 | 3222 |
| `⊢ λA:Type. λx:A. x : Π A:Type. Π x:A. A` | 4444 | 80 | 5 | 27 | 3624 |

The second table gives the steps and lemmas of the proofs of the other derivations of
[`ModelExamples.lean`](TTinZFC/ModelExamples.lean). The checker accepts each of them; transport and
`isZero 0 ≡ tt` are checked in [`LargeExamples.lean`](LargeExamples.lean).

| Derivation | ZFC proof steps | lemmas |
|---|---|---|
| symmetry: `⊢ λA. λx. λy. λp. refl : Π A:Type. Π x y:A. Id A x y → Id A y x` | 9742 | 167 |
| transport: `⊢ λA. λB. λx. λy. λp. λb. b : Π A:Type. Π B:A → Type. Π x y:A. Id A x y → B x → B y` | 26025 | 424 |
| `⊢ λp. ⋆ : Id 2 tt ff → 0` | 6356 | 127 |
| `A : Type ⊢ A → A : Type` | 4345 | 79 |
| the first projection: `⊢ λA. λB. λp. fst p : Π A:Type. Π B:A → Type. (Σ x:A. B x) → A` | 13641 | 221 |
| `⊢ snd ⟨⋆, ⋆⟩ ≡ ⋆ : 1` | 794 | 19 |
| `⊢ ⟨fst p, snd p⟩ ≡ p : 1 × 1`, for `p = ⟨⋆, ⋆⟩` | 3442 | 68 |
| `⊢ ∀p:Prop. p → p : Prop` | 3268 | 71 |
| a proof of `∀p:Prop. p → p`: `⊢ allI (allI h) : PLift (∀p:Prop. p → p)` | 4551 | 95 |
| `⊢ λh. exf h : PLift ⊥ → 0` | 4999 | 93 |
| `⊢ ℕ : Type`, for `ℕ = W b:2. ite b 1 0` | 7003 | 135 |
| `⊢ 0 : ℕ` | 10808 | 195 |
| `⊢ λn. succ n : ℕ → ℕ` | 15344 | 273 |
| `⊢ isZero 0 ≡ tt : 2` | 39260 | 587 |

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

### The proof for `⊢ λA:Type. λx:A. x : Π A:Type. Π x:A. A`

This is the readable proof, with the lemmas `lam.fun` and `lam.into` and their proofs, for the
inner `λx:A. x` and the outer `λA:Type` (`#2`). In the abbreviations, `v0` is `γ`, and `v2` (`v1`
in `⟦A:Type⟧`) is the universe `U`; in the lemmas, `x0` is `U` and `x1` is `γ`.

- `lam.fun`: the value of `A` is `π₂(γ)` (2), the graph of `x ↦ π₂(⟨γ, x⟩)` on it exists (4), it
  is `⟦λx:A. x⟧(γ)` (6), and it is the only one (10).
- `lam.fun#2`: the value of `Type` is `U` (2), the graph of `A ↦ ⟦λx:A. x⟧(⟨γ, A⟩)` on `U`
  exists (4), it is `⟦λA:Type. λx:A. x⟧(γ)` (6), and it is the only one (10).
- `lam.into`: `⟦Π x:A. A⟧(γ)` is the set of functions on `π₂(γ)` with `f(x) ∈ π₂(π₁(⟨γ, x⟩))`
  (5); the graph is a function on `π₂(γ)` (6), its values are in the codomain (11), so it is in
  that set (13).
- `lam.into#2`: `⟦Π A:Type. Π x:A. A⟧(γ)` is the set of functions on `U` with
  `f(A) ∈ ⟦Π x:A. A⟧(⟨γ, A⟩)` (5); the graph is a function on `U` (6), its value at `A` is
  `⟦λx:A. x⟧(⟨γ, A⟩)`, which is in `⟦Π x:A. A⟧(⟨γ, A⟩)` by `lam.into` (11), so it is in that set
  (13).

    abbreviations
      v1 = ⟦λA:Type. λx:A. x⟧(v0)  :≡  v1 = {x3 | (∃x4. (x4 ∈ v2 ∧ x3 = ⟨x4, ⟦λx:A. x⟧(⟨v0, x4⟩)⟩))}
      v1 = ⟦Π A:Type. Π x:A. A⟧(v0)  :≡  v1 = Π(x5∈v2). ⟦Π x:A. A⟧(⟨v0, x5⟩)
      v1 = ⟦λx:A. x⟧(v0)  :≡  v1 = {x3 | (∃x4. (x4 ∈ π₂(v0) ∧ x3 = ⟨x4, π₂(⟨v0, x4⟩)⟩))}
      v1 = ⟦Π x:A. A⟧(v0)  :≡  v1 = Π(x5∈π₂(v0)). π₂(π₁(⟨v0, x5⟩))
      v0 ∈ ⟦A:Type⟧  :≡  v0 ∈ {x3 | (∃x4. (x4 ∈ {∅} ∧ (∃x5. (x5 ∈ v1 ∧ x3 = ⟨x4, x5⟩))))}
      v0 ∈ ⟦A:Type, x:A⟧  :≡  v0 ∈ {x3 | (∃x4. (x4 ∈ ⟦A:Type⟧ ∧ (∃x5. (x5 ∈ π₂(x4) ∧ x3 = ⟨x4, x5⟩))))}

    lemmas used
      q.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type⟧ → (∃!x2. x2 = π₂(x1))))))
      graph : (∀x2. ((∀x3∈x2. (∃!x4. x4 = π₂(⟨x1, x3⟩))) → (∃x3. x3 = {x4 | (∃x5∈x2. x4 = ⟨x5, π₂(⟨x1, x5⟩)⟩)})))
      body.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type⟧ → (∀x2. (x2 = π₂(x1) → (∀x3∈x2. (∃!x4. x4 = π₂(⟨x1, x3⟩)))))))))
      lam.graph : (∀x0. (∀x1. (∀x2. ((∀x3. (x3 ∈ π₂(x1) ↔ x3 ∈ x2)) → (∀x3. (x3 = {x4 | (∃x5∈x2. x4 = ⟨x5, π₂(⟨x1, x5⟩)⟩)} → x3 = ⟦λx:A. x⟧(x1)))))))
      val.mem : (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type⟧ → (∀x2. (x2 = π₂(x1) → (∀x3. (x3 ∈ π₂(x1) ↔ x3 ∈ x2))))))))
      set.uniq : (∀x2. (∀x3. (x2 = ⟦λx:A. x⟧(x1) → (x3 = ⟦λx:A. x⟧(x1) → x2 = x3))))
      U.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = x0)))))
      graph#2 : (∀x2. ((∀x3∈x2. (∃!x4. x4 = ⟦λx:A. x⟧(⟨x1, x3⟩))) → (∃x3. x3 = {x4 | (∃x5∈x2. x4 = ⟨x5, ⟦λx:A. x⟧(⟨x1, x5⟩)⟩)})))
      body.fun#2 : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = x0 → (∀x3∈x2. (∃!x4. x4 = ⟦λx:A. x⟧(⟨x1, x3⟩)))))))))
      lam.graph#2 : (∀x0. (∀x1. (∀x2. ((∀x3. (x3 ∈ x0 ↔ x3 ∈ x2)) → (∀x3. (x3 = {x4 | (∃x5∈x2. x4 = ⟨x5, ⟦λx:A. x⟧(⟨x1, x5⟩)⟩)} → x3 = ⟦λA:Type. λx:A. x⟧(x1)))))))
      val.mem#2 : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = x0 → (∀x3. (x3 ∈ x0 ↔ x3 ∈ x2))))))))
      set.uniq#2 : (∀x2. (∀x3. (x2 = ⟦λA:Type. λx:A. x⟧(x1) → (x3 = ⟦λA:Type. λx:A. x⟧(x1) → x2 = x3))))
      pi.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type⟧ → (∃!x2. x2 = ⟦Π x:A. A⟧(x1))))))
      lam.fn : (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type⟧ → (∀x2. (x2 = ⟦λx:A. x⟧(x1) → (∀x3. (x3 = π₂(x1) → x2 fun on x3))))))))
      lam.ap : (∀x0. (∀x1. (∀x2. (x2 = ⟦λx:A. x⟧(x1) → (∀x3. (∀x4. (⟨x3, x4⟩ ∈ x2 ↔ (x3 ∈ π₂(x1) ∧ x4 = π₂(⟨x1, x3⟩)))))))))
      intoT.congrTy : (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type, x:A⟧ → (∀x2. (x2 = π₂(x1) → x2 ∈ π₂(π₁(x1))))))))
      ext.pair : (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type⟧ → (∀x2. (x2 ∈ π₂(x1) → (∀x3. (x3 = ⟨x1, x2⟩ → x3 ∈ ⟦A:Type, x:A⟧))))))))
      pi.fun#2 : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ⟦Π A:Type. Π x:A. A⟧(x1))))))
      lam.fn#2 : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ⟦λA:Type. λx:A. x⟧(x1) → (∀x3. (x3 = x0 → x2 fun on x3))))))))
      lam.ap#2 : (∀x0. (∀x1. (∀x2. (x2 = ⟦λA:Type. λx:A. x⟧(x1) → (∀x3. (∀x4. (⟨x3, x4⟩ ∈ x2 ↔ (x3 ∈ x0 ∧ x4 = ⟦λx:A. x⟧(⟨x1, x3⟩)))))))))
      ext.pair#2 : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 ∈ x0 → (∀x3. (x3 = ⟨x1, x2⟩ → x3 ∈ ⟦A:Type⟧))))))))

    lemma lam.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type⟧ → (∃!x2. x2 = ⟦λx:A. x⟧(x1))))))
     1   fix x0, x1, assume GU(x0), x1 ∈ ⟦A:Type⟧
     2   (∃!x2. x2 = π₂(x1))    [by q.fun from 1]
     3     fix x2 with (x2 = π₂(x1) ∧ (∀x3. (x3 = π₂(x1) → x3 = x2)))    [∃E 2]
     4     (∃x3. x3 = {x4 | (∃x5∈x2. x4 = ⟨x5, π₂(⟨x1, x5⟩)⟩)})    [by graph, body.fun from 1, 3]
     5       fix x3 with x3 = {x4 | (∃x5∈x2. x4 = ⟨x5, π₂(⟨x1, x5⟩)⟩)}    [∃E 4]
     6       x3 = ⟦λx:A. x⟧(x1)    [by lam.graph, val.mem from 1, 3, 5]
     7         fix x4, assume x4 = ⟦λx:A. x⟧(x1)
     8         x4 = x3    [by set.uniq from 6, 7]
     9       (∀x4. (x4 = ⟦λx:A. x⟧(x1) → x4 = x3))    [∀I, →I 7–8]
    10       (∃!x4. x4 = ⟦λx:A. x⟧(x1))    [from 6, 9]
    11 (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type⟧ → (∃!x2. x2 = ⟦λx:A. x⟧(x1))))))    [∀I, →I 1–10]

    lemma lam.fun#2 : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ⟦λA:Type. λx:A. x⟧(x1))))))
     1   fix x0, x1, assume GU(x0), x1 ∈ {∅}
     2   (∃!x2. x2 = x0)    [by U.fun from 1]
     3     fix x2 with (x2 = x0 ∧ (∀x3. (x3 = x0 → x3 = x2)))    [∃E 2]
     4     (∃x3. x3 = {x4 | (∃x5∈x2. x4 = ⟨x5, ⟦λx:A. x⟧(⟨x1, x5⟩)⟩)})    [by graph#2, body.fun#2 from 1, 3]
     5       fix x3 with x3 = {x4 | (∃x5∈x2. x4 = ⟨x5, ⟦λx:A. x⟧(⟨x1, x5⟩)⟩)}    [∃E 4]
     6       x3 = ⟦λA:Type. λx:A. x⟧(x1)    [by lam.graph#2, val.mem#2 from 1, 3, 5]
     7         fix x4, assume x4 = ⟦λA:Type. λx:A. x⟧(x1)
     8         x4 = x3    [by set.uniq#2 from 6, 7]
     9       (∀x4. (x4 = ⟦λA:Type. λx:A. x⟧(x1) → x4 = x3))    [∀I, →I 7–8]
    10       (∃!x4. x4 = ⟦λA:Type. λx:A. x⟧(x1))    [from 6, 9]
    11 (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ⟦λA:Type. λx:A. x⟧(x1))))))    [∀I, →I 1–10]

    lemma lam.into : (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type⟧ → (∀x2. (x2 = ⟦λx:A. x⟧(x1) → x2 ∈ ⟦Π x:A. A⟧(x1)))))))
     1   fix x0, x1, x2, assume GU(x0), x1 ∈ ⟦A:Type⟧, x2 = ⟦λx:A. x⟧(x1)
     2   (∃!x3. x3 = ⟦Π x:A. A⟧(x1))    [by pi.fun from 1]
     3     fix x3 with (x3 = ⟦Π x:A. A⟧(x1) ∧ (∀x4. (x4 = ⟦Π x:A. A⟧(x1) → x4 = x3)))    [∃E 2]
     4     x3 = ⟦Π x:A. A⟧(x1)    [from 3]
     5       fix x4 with (x4 = π₂(x1) ∧ x3 = Π(x6∈x4). π₂(π₁(⟨x1, x6⟩)))    [∃E 4]
     6       x2 fun on x4    [by lam.fn from 1, 5]
     7         fix x5, x6, assume x5 ∈ x4, ⟨x5, x6⟩ ∈ x2
     8         (x5 ∈ π₂(x1) ∧ x6 = π₂(⟨x1, x5⟩))    [by lam.ap from 1, 7]
     9         x6 = π₂(⟨x1, x5⟩)    [from 8]
    10           fix x7 with (x7 = ⟨x1, x5⟩ ∧ x6 = π₂(x7))    [∃E 9]
    11           x6 ∈ π₂(π₁(⟨x1, x5⟩))    [by intoT.congrTy, ext.pair from 1, 8, 10]
    12       (∀x5∈x4. (∀x6. (⟨x5, x6⟩ ∈ x2 → x6 ∈ π₂(π₁(⟨x1, x5⟩)))))    [∀I, →I 7–11]
    13       x2 ∈ x3    [from 5, 6, 12]
    14     x2 ∈ ⟦Π x:A. A⟧(x1)    [from 3, 13]
    15 (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type⟧ → (∀x2. (x2 = ⟦λx:A. x⟧(x1) → x2 ∈ ⟦Π x:A. A⟧(x1)))))))    [∀I, →I 1–14]

    lemma lam.into#2 : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ⟦λA:Type. λx:A. x⟧(x1) → x2 ∈ ⟦Π A:Type. Π x:A. A⟧(x1)))))))
     1   fix x0, x1, x2, assume GU(x0), x1 ∈ {∅}, x2 = ⟦λA:Type. λx:A. x⟧(x1)
     2   (∃!x3. x3 = ⟦Π A:Type. Π x:A. A⟧(x1))    [by pi.fun#2 from 1]
     3     fix x3 with (x3 = ⟦Π A:Type. Π x:A. A⟧(x1) ∧ (∀x4. (x4 = ⟦Π A:Type. Π x:A. A⟧(x1) → x4 = x3)))    [∃E 2]
     4     x3 = ⟦Π A:Type. Π x:A. A⟧(x1)    [from 3]
     5       fix x4 with (x4 = x0 ∧ x3 = Π(x6∈x4). ⟦Π x:A. A⟧(⟨x1, x6⟩))    [∃E 4]
     6       x2 fun on x4    [by lam.fn#2 from 1, 5]
     7         fix x5, x6, assume x5 ∈ x4, ⟨x5, x6⟩ ∈ x2
     8         (x5 ∈ x0 ∧ x6 = ⟦λx:A. x⟧(⟨x1, x5⟩))    [by lam.ap#2 from 1, 7]
     9         x6 = ⟦λx:A. x⟧(⟨x1, x5⟩)    [from 8]
    10           fix x7 with (x7 = ⟨x1, x5⟩ ∧ x6 = ⟦λx:A. x⟧(x7))    [∃E 9]
    11           x6 ∈ ⟦Π x:A. A⟧(⟨x1, x5⟩)    [by lam.into, ext.pair#2 from 1, 8, 10]
    12       (∀x5∈x4. (∀x6. (⟨x5, x6⟩ ∈ x2 → x6 ∈ ⟦Π x:A. A⟧(⟨x1, x5⟩))))    [∀I, →I 7–11]
    13       x2 ∈ x3    [from 5, 6, 12]
    14     x2 ∈ ⟦Π A:Type. Π x:A. A⟧(x1)    [from 3, 13]
    15 (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ⟦λA:Type. λx:A. x⟧(x1) → x2 ∈ ⟦Π A:Type. Π x:A. A⟧(x1)))))))    [∀I, →I 1–14]

    proof
     1   fix x0, x1, assume GU(x0), x1 ∈ {∅}
     2   (∃!x2. x2 = ⟦λA:Type. λx:A. x⟧(x1))    [by lam.fun#2 from 1]
     3     fix x2 with (x2 = ⟦λA:Type. λx:A. x⟧(x1) ∧ (∀x3. (x3 = ⟦λA:Type. λx:A. x⟧(x1) → x3 = x2)))    [∃E 2]
     4     ⟦λA:Type. λx:A. x⟧(x1) uniquely ∈ ⟦Π A:Type. Π x:A. A⟧(x1)    [by lam.into#2 from 1, 3]
     5 (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → ⟦λA:Type. λx:A. x⟧(x1) uniquely ∈ ⟦Π A:Type. Π x:A. A⟧(x1)))))    [∀I, →I 1–4]

## Remarks

The following remarks concern choices in the formalization.

- The metatheory is classical.
- In the CwF, the objects are the definable sets, the morphisms the ZFC-definable functions,
  types and terms ZFC-definable families; all laws hold up to ZFC-provable equality (a theorem
  that two formulas have the same values). There are no quotients.
- The laws of morphisms are stated over a class `P(x)` (a formula), not only over a set: `FunC P f`,
  `FEqC P f g`, with `Fun X = FunC (In X)` and `FEq X = FEqC (In X)`. Under a binder, `P` becomes
  `upC P`, the pairs `⟨x, a⟩` with `P(x)` and `a` any set, and `σ` becomes `⟨σ∘p, q⟩`. So the
  substitution lemma goes under `λx:A` with no premise about `⟦A⟧`.
- Free variables of an axiom are parameters, read universally.
- The rules `app` and `eta` have the premises that `A` and `B` are types, as in textbooks. The
  interpretation of `app` uses both premises, and that of `eta` uses the premise for `A`.
- The rule `reflect` has the premises `a : A` and `b : A`, and the rules `fst`, `snd`, `sigEta`,
  `wrec` and `wrecB` have the premises that `A` and `B` are types. The interpretations of
  `reflect`, `snd`, `wrec` and `wrecB` use all of these premises, that of `fst` uses the premise for
  `A`, and that of `sigEta` uses none.
- The formulas of `Id a b`, `Σ`, `∀`, `W` and `sup` are an operation (`IdOp`, `SigOp`, `AllOp`,
  `WOp`, `SupOp`) composed with the pair `⟨a, b⟩` or with the family `λ(γ) = {⟨a, B(⟨γ, a⟩)⟩ | a ∈
  A(γ)}`. So their reindexing and congruence are those of pairs and of `λ`. The formula of
  `Id A a b` does not mention `A`.
- `2` and `Prop` have the same interpretation, `{∅, {∅}}`. A proposition is a subset of `{∅}`,
  `PLift p` has the formula of `p`, and `refl` and every proof of a proposition are `∅`.
- A tree of a W-type is a set of paths, as in [`Trees.lean`](TTinZFC/Trees.lean). The trees are
  the elements of every set closed under `sup`, and they form a set because `𝒫𝒫(N × M)` is closed
  under `sup`, for `N` inductive and `M` a set of the labels and the branches. So `W(γ)` is a set
  also when `A` is large, without ordinals and without the axiom of choice, which no proof uses.
  The recursion has the value `v` at `w` if `⟨w, v⟩` is in an attempt, a set of pairs in which
  the second component of each pair is the value of the step at pairs of the same set.
- The recursion `wrec` is not an operation of the abstract CwF (`ECwF`). The context of its step,
  `Γ, x : A, f : B → W, h : Π b:B. C(f b)`, is given by formulas whose types are equal to those of
  the CwF ([`WF`](TTinZFC/W.lean#L506), [`WH`](TTinZFC/W.lean#L513)), and the lemmas of
  [`W.lean`](TTinZFC/W.lean) are stated for these formulas.
- The raw term `abort t` is interpreted by the formula `⊥`, which defines no set. The rule
  `abort` has the premise `t : 0`, so the interpretation of its context has no element, and `⊥`
  is then a term of every type.
