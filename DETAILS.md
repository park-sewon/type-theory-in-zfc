# Details

This file complements the [README](README.md). It lists the definitions to read, the source files,
the rules of the type theory with their interpretation, and the printed proofs.

## What to read

Lean checks the proofs, so to trust the theorem one reads only the definitions in its statement,

    theorem interpretation (d : Der Γ j) : Prf ZFC [] (judg Γ j)

ZFC and its proofs:

- [`Fml`](TTinZFC/FOL.lean#L18), the formulas, with de Bruijn variables;
- [`Prf`](TTinZFC/FOL.lean#L169), natural deduction;
- [`ZFC`](TTinZFC/ZFC.lean#L110), the axioms;
- [`fGU`](TTinZFC/ZFC.lean#L130), the formula `GU(U)`: `U` is a Grothendieck universe with an
  infinite element. The formula `judg` writes it [`GUf`](TTinZFC/Lib.lean#L28)`⟨u⟩`, which is
  `fGU` with its variable at `u`.

To check that the axioms and `GU` say what they should, read
[`zfc_iff`](TTinZFC/ZFC.lean#L195) and [`sat_fGU`](TTinZFC/ZFC.lean#L175), which
state what the axioms and `fGU` mean in a structure, and the soundness of natural deduction,
[`Prf.sound`](TTinZFC/FOL.lean#L186). They are not an interpretation of the type theory,
and nothing else uses them.

The type theory:

- [`Raw`](TTinZFC/TypeTheory.lean#L26), the raw terms, with the annotations that the
  interpretation needs, for example the domain and codomain of `f` in `app A B f a`;
- [`J`](TTinZFC/TypeTheory.lean#L182), the judgements;
- [`Der`](TTinZFC/TypeTheory.lean#L201), the derivations;
- [`Ctx`](TTinZFC/TypeTheory.lean#L346), the well-formed contexts. The theorem
  [`Der.ctx`](TTinZFC/TypeTheory.lean#L353) says that the context of a derivable judgement is well
  formed.

The formula of a judgement:

- [`judg`](TTinZFC/Translation.lean#L526), the closed formula of a judgement;
- [`ctx`](TTinZFC/Translation.lean#L329) and [`den`](TTinZFC/Translation.lean#L298), the formulas of a
  context and of a raw term, which ignore the annotations;
- [`In`](TTinZFC/Cat.lean#L24) and [`InT`](TTinZFC/CwF.lean#L24), membership in a set and in a
  family of sets given by formulas;
- the formulas from which `den` and `ctx` are built: [`compF`](TTinZFC/Cat.lean#L53),
  [`extF`](TTinZFC/CwF.lean#L105), [`pF`](TTinZFC/CwF.lean#L170),
  [`qF`](TTinZFC/CwF.lean#L172), [`constF`](TTinZFC/CwF.lean#L612),
  [`UF`](TTinZFC/CwF.lean#L630), [`EmpF`](TTinZFC/CwF.lean#L632),
  [`OneF`](TTinZFC/CwF.lean#L634), [`BotF`](TTinZFC/CwF.lean#L636),
  [`pairF`](TTinZFC/CwF.lean#L174), [`lamF`](TTinZFC/CwF.lean#L510),
  [`varF`](TTinZFC/Translation.lean#L293), [`piF`](TTinZFC/Pi.lean#L22),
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

The theorem [`interpretation_ctx`](TTinZFC/Translation.lean#L591) says that ZFC proves
that `⟦Γ⟧` defines exactly one set, for the context `Γ` of a derivation. Its statement uses only
`ctx` and `GUf`.

For [`consistency`](TTinZFC/Translation.lean#L629), read also
[`ZFCU`](TTinZFC/Translation.lean#L626), ZFC with the axiom `∃U. GU(U)`.

To trust that [`proof`](TTinZFC/Translation.lean#L576) computes a ZFC proof, and not only that
one exists, read the proof terms [`Pf`](TTinZFC/Proof.lean#L114) and the checker
[`check`](TTinZFC/Proof.lean#L463) with [`inferL`](TTinZFC/Proof.lean#L157). The theorem
[`proof_check`](TTinZFC/Translation.lean#L581) says that `check` accepts `proof d`, and
[`check_sound`](TTinZFC/Proof.lean#L467) that what `check` accepts is a proof in `Prf`.

The proof does not need to be read. It is an instance of a general theorem: a derivation has an
interpretation in every category with families with the structure of the type theory,
[`soundness`](TTinZFC/SoundnessW.lean#L805) for any [`TTModel`](TTinZFC/TTModel.lean#L280). The
function [`translate`](TTinZFC/Translation.lean#L573) is `soundness` applied to the category with
families of definable sets, [`setsModel`](TTinZFC/Translation.lean#L270), and
[`fml_interp`](TTinZFC/Translation.lean#L377) says that the formula of every interpretation of `t`
there is `den t`.

## Files

The source files are in the directory `TTinZFC`, and each comes after the files it imports.
[`TTinZFC.lean`](TTinZFC.lean) imports them all. The file [`LargeExamples.lean`](LargeExamples.lean),
in the top directory, imports `ModelExamples.lean`. The files `TypeTheory.lean`, `Struct.lean`,
`CwFLaws.lean` to `SoundnessW.lean`, and `Admissible.lean` import nothing about ZFC.

| File | Contents |
|---|---|
| [`FOL.lean`](TTinZFC/FOL.lean) | formulas, natural deduction, its soundness, and admissible rules |
| [`ZFC.lean`](TTinZFC/ZFC.lean) | the axioms of ZFC, `GU`, and what they mean in a structure (`zfc_iff`, `sat_fGU`) |
| [`TypeTheory.lean`](TTinZFC/TypeTheory.lean) | annotated raw terms, renaming and substitution with examples of the binding of each annotated term, judgements, derivations `Der Γ j`, and well-formed contexts (`Ctx`, `Der.ctx`) |
| [`Proof.lean`](TTinZFC/Proof.lean) | ZFC proofs as data: proof terms `Pf` with named lemmas, the checker `check`, `check_sound`, and the count of steps and lemmas (`checkSize`) |
| [`SimpAttr.lean`](TTinZFC/SimpAttr.lean) | the simp set `zsimp` |
| [`Thm.lean`](TTinZFC/Thm.lean) | checked proofs `Thm Γ φ`, whose proof terms are built only when needed; formulas with parameters `F n`; the notation `fml%` with names; the normal form `zsimp` |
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
| [`CwFLaws.lean`](TTinZFC/CwFLaws.lean) | laws derived in an arbitrary `ECwF`: the equality `TmH` of terms of equal types, the section `⟨id, a⟩` (`sec`), the liftings `⟨σ ∘ p, q⟩` (`lift`, `liftE`) and `⟨p, q⟩` along equal types (`extEq`), and the equalities between them |
| [`Formers.lean`](TTinZFC/Formers.lean) | the structure `Formers` of the type formers on an `ECwF`: `U` with `El`, `Π`, `0`, `1`, `2`, `Σ`, `Id`, `Prop` with `PLift` and `∀`, `W` with `sup`, and their codes in `U`; the laws β, η, congruence, stability under substitution, reflection and uniqueness for `Id`, proof irrelevance for `Prop` |
| [`TTModel.lean`](TTinZFC/TTModel.lean) | the context of the step of the recursion on `W`, `Γ, x : A, f : B → W A B, h : Π b : B. C(f b)`, with the naturality of its types and points; the structure `TTModel`: `Formers` with the recursion `wrec`, its stability under substitution and its β rule |
| [`Interpretation.lean`](TTinZFC/Interpretation.lean) | (a) the interpretations of a raw term over an object and an environment, as a type of interpretations (`interp`, `ITm`, `ITy`), of contexts (`ctxI`) and of judgements (`JI`); (b) their equality; the statements of reindexing, coherence and soundness |
| [`Reindexing.lean`](TTinZFC/Reindexing.lean) | (c) reindexing: an interpretation of `t` gives one of `t[s]` along a morphism that interprets `s`, equal to the reindexed one; for renamings and for substitutions |
| [`Coherence.lean`](TTinZFC/Coherence.lean) | (d) coherence: two interpretations of the same raw term are equal |
| [`Soundness.lean`](TTinZFC/Soundness.lean) | (e) soundness, one lemma per rule, for all rules except those of `wrec` |
| [`SoundnessW.lean`](TTinZFC/SoundnessW.lean) | (e) the rules `wrec`, `wrecEq` and `wrecB`, through an interpretation of the context of the step; `soundness` |
| [`Translation.lean`](TTinZFC/Translation.lean) | the structure in `sets` (`setsFormers`, `setsModel`); `den` and `ctx`, and `fml_interp`; `judg`, `translate`, `proof`, `proof_check`, `interpretation`, `interpretation_ctx`, `noUniverse`, `ZFCU` and `consistency` |
| [`Print.lean`](TTinZFC/Print.lean) | printing ZFC proofs, with lemmas and abbreviations: in full (`full`), as the lemmas used and the main proof (`summary`), or with chains of eliminations collapsed and chosen lemmas proved (`readable`) |
| [`ModelExamples.lean`](TTinZFC/ModelExamples.lean) | `⊢ ⋆ : 1`, `x : 1 ⊢ x ≡ ⋆ : 1`, a derivation by `sub` and `wk`, `⊢ λx:1. x : Π x:1. 1`, β and η, the polymorphic identity, symmetry of `Id`, transport, `Id 2 tt ff → 0`, `A → A : Type`, the first projection, `snd ⟨⋆, ⋆⟩ ≡ ⋆` and η for `Σ`, `∀p:Prop. p → p` with a proof, `PLift ⊥ → 0`, and `ℕ` as a W-type with zero, successor and `isZero 0 ≡ tt`: translated and checked, except `isZero 0 ≡ tt`; the library, and the laws of the category and of the CwF at `{∅}`, checked; the printed proofs; the axioms used |
| [`Admissible.lean`](TTinZFC/Admissible.lean) | renaming of derivations (`renD`), by recursion on the size of the derivation, and weakening under a binder (`wkUnder`) as a special case; functions on derivations, with no new rule |
| [`Arithmetic.lean`](TTinZFC/Arithmetic.lean) | the induction on `ℕ` (`natRec`); `+` and `×` as closed functions on `ℕ` by recursion, with their computation rules; the terms `ATm n` and formulas `AFml n` of arithmetic, and their reading `t.tm` and `φ.ty` in the type theory, with the derivations `t.der` and `φ.tyU` |
| [`Omega.lean`](TTinZFC/Omega.lean) | the reading of arithmetic in ZFC: induction on `ω`, recursion on `ω` (`Iter`), `Add` and `Mul` with totality, uniqueness and their recursion equations, and the formulas `t.zfc` and `φ.zfc` |
| [`Bridge.lean`](TTinZFC/Bridge.lean) | under `GU(U)`: the relation `R` between `⟦ℕ⟧` and `ω`, a bijection that respects `0`, `succ`, `+` and `×`; the bridge for terms (`termBr`) and for formulas (`bridge`); the axiom of choice in `choiceFn` |
| [`ArithmeticSoundness.lean`](TTinZFC/ArithmeticSoundness.lean) | `arith`, `arithmetic`, and the corollary `arithContradiction` |
| [`ArithmeticExamples.lean`](TTinZFC/ArithmeticExamples.lean) | three formulas of arithmetic, their derivations, their formulas `φ.zfc`, printed, and the formulas of `ω`, `+` and `×`, printed |
| [`LargeExamples.lean`](LargeExamples.lean) | the proof of `isZero 0 ≡ tt`, translated and checked; the separate target `LargeExamples`, not built by `lake build`, which takes about four minutes and 6 GB of memory |

## Rules

The function [`translate`](TTinZFC/Translation.lean#L573) is
[`soundness`](TTinZFC/SoundnessW.lean#L805) for the structure
[`setsModel`](TTinZFC/Translation.lean#L270). Soundness interprets each rule of
[`Der`](TTinZFC/TypeTheory.lean#L201) by an operation or a law of the structure
([`Formers`](TTinZFC/Formers.lean#L27) and [`TTModel`](TTinZFC/TTModel.lean#L280)), and `setsModel`
gives each of these in `sets`. There an equality of types or of terms is a ZFC proof that two
formulas have the same values, and `FEq.refl`, `FEq.symm` and `FEq.trans` are reflexivity,
symmetry and transitivity of this equality. The rules `wk` and `sub` use reindexing (c),
[`reindexing`](TTinZFC/Reindexing.lean#L610), along `p` and along the section
[`sec`](TTinZFC/CwFLaws.lean#L30) `= ⟨id, a⟩`. A rule whose premises interpret the same raw term
twice, for example `A` in `t : A` and in `A ≡ B`, uses coherence (d),
[`coherence`](TTinZFC/Coherence.lean#L270). A congruence rule for a term with annotations uses the
congruence law of its operation, which allows equal annotations.

| Rule | Structure | In `sets` |
|---|---|---|
| `var` | the variable `q` of the extension, with the type reindexed along `p` | [`q`](TTinZFC/CwF.lean#L269), [`ext`](TTinZFC/CwF.lean#L262), [`p`](TTinZFC/CwF.lean#L267) |
| `rflTy`, `symTy`, `trTy`, `rfl`, `sym`, `tr` | the equivalences of the CwF | `FEq.refl`, `FEq.symm`, `FEq.trans` |
| `conv`, `convEq` | the conversion of a term along equal types | [`Tm.conv`](TTinZFC/CwF.lean#L94) |
| `congTy`, `cong` | reindexing along the sections of `a` and `a'`, which are equal | [`pair_congr`](TTinZFC/CwF.lean#L383) |
| `univ`, `el`, `elEq` | [`U`](TTinZFC/Formers.lean#L30), [`El`](TTinZFC/Formers.lean#L34), [`El_congr`](TTinZFC/Formers.lean#L36) | [`U`](TTinZFC/CwF.lean#L739), [`El`](TTinZFC/CwF.lean#L748): a term of `U` is a type with the same formula |
| `empty` | [`emptyU`](TTinZFC/Formers.lean#L105) | [`emptyU`](TTinZFC/CwF.lean#L743): `∅ ∈ U` |
| `abort`, `abortEq` | [`abort`](TTinZFC/Formers.lean#L97), [`abort_congr`](TTinZFC/Formers.lean#L99) | [`abort`](TTinZFC/CwF.lean#L749): the formula `⊥`, which is a term of any type where `0` has a term |
| `unit`, `star`, `unitEta` | [`unitU`](TTinZFC/Formers.lean#L115), [`star`](TTinZFC/Formers.lean#L112), [`unit_eta`](TTinZFC/Formers.lean#L113) | [`unitU`](TTinZFC/CwF.lean#L745): `{∅} ∈ U`; [`star`](TTinZFC/CwF.lean#L746): `∅ ∈ {∅}`; [`unit_eta`](TTinZFC/CwF.lean#L694): every term of `1` is `⋆` |
| `pi`, `piEq` | [`Pi`](TTinZFC/Formers.lean#L42), [`Pi_congr`](TTinZFC/Formers.lean#L44) | [`Pi`](TTinZFC/Pi.lean#L851), [`pi_congr`](TTinZFC/Pi.lean#L280) |
| `piU` | [`pi`](TTinZFC/Formers.lean#L78), [`El_pi`](TTinZFC/Formers.lean#L80) | [`pi_intoU`](TTinZFC/Pi.lean#L820): `U` is closed under unions of families ([`guUnion`](TTinZFC/Lib.lean#L589)) and sets of functions ([`guFun`](TTinZFC/Lib.lean#L755)) |
| `lam`, `lamEq` | [`lam`](TTinZFC/Formers.lean#L50), [`lam_congr`](TTinZFC/Formers.lean#L55) | [`lam`](TTinZFC/Pi.lean#L858), [`lam_congr`](TTinZFC/Pi.lean#L458) |
| `app`, `appEq` | [`app`](TTinZFC/Formers.lean#L52), [`app_congr`](TTinZFC/Formers.lean#L59) | [`app`](TTinZFC/Pi.lean#L864); congruence is [`app_sub`](TTinZFC/Pi.lean#L599) at the identity |
| `beta` | [`beta`](TTinZFC/Formers.lean#L71) | [`pi_beta`](TTinZFC/Pi.lean#L639) |
| `eta` | [`eta`](TTinZFC/Formers.lean#L74) | [`pi_eta`](TTinZFC/Pi.lean#L674) |
| `id`, `idEq` | [`Id`](TTinZFC/Formers.lean#L203), [`Id_congr`](TTinZFC/Formers.lean#L204) | [`IdOp`](TTinZFC/Id.lean#L17) composed with `⟨a, b⟩`, a type by [`op_fun`](TTinZFC/CwF.lean#L415); [`comp_congrR`](TTinZFC/Cat.lean#L210) and [`pair_congr`](TTinZFC/CwF.lean#L383); the type `A` is not used |
| `idU` | [`idU`](TTinZFC/Formers.lean#L214), [`El_id`](TTinZFC/Formers.lean#L215) | [`id_intoU`](TTinZFC/Id.lean#L70): a subset of `{∅}` is in `U` |
| `refl`, `reflEq` | [`refl`](TTinZFC/Formers.lean#L208); its congruence follows from `uip` | [`refl_into`](TTinZFC/Id.lean#L86): `∅` is an element of the value of `Id a a` |
| `reflect` | [`reflect`](TTinZFC/Formers.lean#L210) | [`id_reflect`](TTinZFC/Id.lean#L105): an element of `Id(γ)` gives `a(γ) = b(γ)` |
| `uip` | [`uip`](TTinZFC/Formers.lean#L212) | [`id_uip`](TTinZFC/Id.lean#L126): the only element of `Id(γ)` is `∅` |
| `bool`, `tt`, `ff` | [`boolU`](TTinZFC/Formers.lean#L148), [`tt`](TTinZFC/Formers.lean#L122), [`ff`](TTinZFC/Formers.lean#L123) | [`BoolT`](TTinZFC/Bool.lean#L244), with [`Bool_intoU`](TTinZFC/Bool.lean#L34), [`tt_into`](TTinZFC/Bool.lean#L45) and [`ff_into`](TTinZFC/Bool.lean#L55) |
| `ite`, `iteEq` | [`ite`](TTinZFC/Formers.lean#L126), [`ite_congr`](TTinZFC/Formers.lean#L130) | [`BoolT.ite`](TTinZFC/Bool.lean#L253), by [`ite_into`](TTinZFC/Bool.lean#L109); congruence is [`ite_sub`](TTinZFC/Bool.lean#L202) at the identity |
| `iteT`, `iteF` | [`ite_tt`](TTinZFC/Formers.lean#L143), [`ite_ff`](TTinZFC/Formers.lean#L145) | [`ite_tt`](TTinZFC/Bool.lean#L159), [`ite_ff`](TTinZFC/Bool.lean#L180) |
| `sig`, `sigEq` | [`Sig`](TTinZFC/Formers.lean#L153), [`Sig_congr`](TTinZFC/Formers.lean#L154) | [`Sig`](TTinZFC/Sig.lean#L301); [`lam_congr`](TTinZFC/Pi.lean#L458), composed with `SigOp` |
| `sigU` | [`sig`](TTinZFC/Formers.lean#L191), [`El_sig`](TTinZFC/Formers.lean#L192) | [`sig_intoU`](TTinZFC/Sig.lean#L124): `U` is closed under unions of families, products ([`guProd`](TTinZFC/Lib.lean#L740)) and subsets of its elements ([`guSub`](TTinZFC/Lib.lean#L578)) |
| `pair`, `pairEq` | [`pair`](TTinZFC/Formers.lean#L159), [`pair_congr`](TTinZFC/Formers.lean#L164) | [`pair_intoSig`](TTinZFC/Sig.lean#L158); [`pair_congr`](TTinZFC/CwF.lean#L383) |
| `fst`, `snd`, `fstEq`, `sndEq` | [`fst`](TTinZFC/Formers.lean#L161), [`snd`](TTinZFC/Formers.lean#L162), [`fst_congr`](TTinZFC/Formers.lean#L168), [`snd_congr`](TTinZFC/Formers.lean#L171) | [`fst_into`](TTinZFC/Sig.lean#L207), [`snd_into`](TTinZFC/Sig.lean#L234) |
| `fstB`, `sndB` | [`fstB`](TTinZFC/Formers.lean#L184), [`sndB`](TTinZFC/Formers.lean#L186) | [`p_pair`](TTinZFC/CwF.lean#L285), [`q_pair`](TTinZFC/CwF.lean#L306) |
| `sigEta` | [`sig_eta`](TTinZFC/Formers.lean#L188) | [`sig_eta`](TTinZFC/Sig.lean#L257): every element of `Σ(γ)` is a pair |
| `prop` | [`propU`](TTinZFC/Formers.lean#L227), [`El_prop`](TTinZFC/Formers.lean#L228) | [`PropT.U`](TTinZFC/Prop.lean#L229): `{∅, {∅}} ∈ U` |
| `plift` | [`PLift`](TTinZFC/Formers.lean#L231) | [`prop_intoU`](TTinZFC/Prop.lean#L82): `PLift p` has the formula of `p`, a subset of `{∅}`, so it is in `U` |
| `all`, `allEq` | [`all`](TTinZFC/Formers.lean#L236), [`all_congr`](TTinZFC/Formers.lean#L237) | [`all_intoProp`](TTinZFC/Prop.lean#L96); [`lam_congr`](TTinZFC/Pi.lean#L458), composed with `AllOp` |
| `allI`, `allIEq` | [`allI`](TTinZFC/Formers.lean#L244); its congruence follows from `irr` | [`all_intro`](TTinZFC/Prop.lean#L108) |
| `allE`, `allEEq` | [`allE`](TTinZFC/Formers.lean#L246); its congruence follows from `irr` | [`all_elim`](TTinZFC/Prop.lean#L140) |
| `irr` | [`irr`](TTinZFC/Formers.lean#L249) | [`prop_irr`](TTinZFC/Prop.lean#L177): the only element of a subset of `{∅}` is `∅` |
| `exf` | [`exf`](TTinZFC/Formers.lean#L251) | [`abort`](TTinZFC/CwF.lean#L749), as for `abort`, with [`bot_empty`](TTinZFC/Prop.lean#L202): `PLift ⊥` is empty |
| `W`, `WEq` | [`W`](TTinZFC/Formers.lean#L265), [`W_congr`](TTinZFC/Formers.lean#L266) | [`WT`](TTinZFC/W.lean#L1340): the set of trees exists by [`wEx`](TTinZFC/Trees.lean#L668); [`lam_congr`](TTinZFC/Pi.lean#L458), composed with `WOp` |
| `WU` | [`wU`](TTinZFC/Formers.lean#L286), [`El_W`](TTinZFC/Formers.lean#L287) | [`W_intoU`](TTinZFC/W.lean#L75): `W(γ)` is a subset of `𝒫𝒫(N × M) ∈ U`, for an inductive set `N ∈ U` ([`guInd`](TTinZFC/Lib.lean#L785)) and `M = A(γ) ∪ ⋃_{a ∈ A(γ)} B(⟨γ, a⟩)` |
| `sup`, `supEq` | [`sup`](TTinZFC/Formers.lean#L271), [`sup_congr`](TTinZFC/Formers.lean#L273) | [`sup_fun`](TTinZFC/W.lean#L160) and [`sup_into`](TTinZFC/W.lean#L203), by [`supEx`](TTinZFC/Trees.lean#L779) |
| `wrec` | [`wrec`](TTinZFC/TTModel.lean#L282), over the context of the step [`stepObj`](TTinZFC/TTModel.lean#L63) | [`rec_fun`](TTinZFC/W.lean#L927) and [`rec_into`](TTinZFC/W.lean#L947), by existence ([`recEx`](TTinZFC/Trees.lean#L1180)) and uniqueness ([`recUniq`](TTinZFC/Trees.lean#L952)) of the recursion |
| `wrecEq` | [`wrec_sub`](TTinZFC/TTModel.lean#L286) at the identity | [`rec_eq`](TTinZFC/W.lean#L971), by [`recEx`](TTinZFC/Trees.lean#L1180) for the two steps `d` and `d'`, and [`rec_sub`](TTinZFC/W.lean#L479) |
| `wrecB` | [`wrec_beta`](TTinZFC/TTModel.lean#L301) | [`rec_betaR`](TTinZFC/W.lean#L1308), by [`recStep`](TTinZFC/Trees.lean#L1054) and uniqueness, which uses the injectivity of `sup` ([`supInj`](TTinZFC/Trees.lean#L900)) |

Stability under substitution (`Pi_sub`, `lam_sub`, …) is used by reindexing (c). Each operation
of `Formers` has such a law, and in `sets` it is the reindexing lemma of the formula, for example
[`lam_sub`](TTinZFC/CwF.lean#L515), [`app_sub`](TTinZFC/Pi.lean#L599),
[`ite_sub`](TTinZFC/Bool.lean#L202), [`pair_sub`](TTinZFC/CwF.lean#L466),
[`op_sub`](TTinZFC/CwF.lean#L462), [`const_sub`](TTinZFC/CwF.lean#L616) and
[`rec_sub`](TTinZFC/W.lean#L479).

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

The steps and the lemmas of a proof are counted by [`checkSize`](TTinZFC/Proof.lean#L489): the
lemmas are counted once for each name and statement, and the steps are the rule applications of the
main proof and of the proof of each lemma, where a use of a lemma is one step.

The first table gives, for the printed derivations, the number of steps and lemmas of each proof
term, and the number of lines of the main proof, without the lemmas it uses, in each mode. The last
column counts the full expansion, with all lemmas.

| Derivation | ZFC proof steps | lemmas | readable | summary | full expansion, with all lemmas |
|---|---|---|---|---|---|
| `⊢ ⋆ : 1` | 247 | 10 | 5 | 27 | 247 |
| `⊢ λx:1. x : Π x:1. 1` | 3121 | 62 | 5 | 27 | 2689 |
| `⊢ (λx:1. x) ⋆ ≡ ⋆ : 1` | 4918 | 95 | 9 | 48 | 4162 |
| `⊢ λA:Type. λx:A. x : Π A:Type. Π x:A. A` | 4564 | 81 | 5 | 27 | 3748 |

The second table gives the steps and lemmas of the proofs of the other derivations of
[`ModelExamples.lean`](TTinZFC/ModelExamples.lean). The checker accepts each of them; `isZero 0 ≡ tt`
is checked in [`LargeExamples.lean`](LargeExamples.lean).

| Derivation | ZFC proof steps | lemmas |
|---|---|---|
| `x : 1 ⊢ x ≡ ⋆ : 1` | 2006 | 43 |
| `⊢ ⋆ : 1`, by `sub` and `wk` | 2202 | 51 |
| `f : Π x:1. 1 ⊢ λx:1. f x ≡ f : Π x:1. 1` | 33244 | 555 |
| symmetry: `⊢ λA. λx. λy. λp. refl : Π A:Type. Π x y:A. Id A x y → Id A y x` | 11214 | 191 |
| transport: `⊢ λA. λB. λx. λy. λp. λb. b : Π A:Type. Π B:A → Type. Π x y:A. Id A x y → B x → B y` | 66704 | 1064 |
| `⊢ λp. ⋆ : Id 2 tt ff → 0` | 12219 | 235 |
| `A : Type ⊢ A → A : Type` | 4573 | 79 |
| the first projection: `⊢ λA. λB. λp. fst p : Π A:Type. Π B:A → Type. (Σ x:A. B x) → A` | 48234 | 794 |
| `⊢ snd ⟨⋆, ⋆⟩ ≡ ⋆ : 1` | 7592 | 138 |
| `⊢ ⟨fst p, snd p⟩ ≡ p : 1 × 1`, for `p = ⟨⋆, ⋆⟩` | 14210 | 244 |
| `⊢ ∀p:Prop. p → p : Prop` | 3229 | 69 |
| a proof of `∀p:Prop. p → p`: `⊢ allI (allI h) : PLift (∀p:Prop. p → p)` | 5610 | 111 |
| `⊢ λh. exf h : PLift ⊥ → 0` | 12816 | 226 |
| `⊢ ℕ : Type`, for `ℕ = W b:2. ite b 1 0` | 10423 | 185 |
| `⊢ 0 : ℕ` | 36842 | 622 |
| `⊢ λn. succ n : ℕ → ℕ` | 63423 | 1081 |
| `⊢ isZero 0 ≡ tt : 2` | 559981 | 9304 |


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
- The lemmas `intoT.congrTy` convert a term along an equality of types, as the rule `conv` and
  soundness do; here the two types have the same formula. So `intoT.congrTy#3`, used in
  `lam.into#2` (11), has the statement of `lam.into`, and `intoT.congrTy`, used in the main proof
  (4), has that of `lam.into#2`.

    abbreviations
      v1 = ⟦λA:Type. λx:A. x⟧(v0)  :≡  v1 = {x3 | (∃x4. (x4 ∈ v2 ∧ x3 = ⟨x4, ⟦λx:A. x⟧(⟨v0, x4⟩)⟩))}
      v1 = ⟦Π A:Type. Π x:A. A⟧(v0)  :≡  v1 = Π(x5∈v2). ⟦Π x:A. A⟧(⟨v0, x5⟩)
      v1 = ⟦λx:A. x⟧(v0)  :≡  v1 = {x3 | (∃x4. (x4 ∈ π₂(v0) ∧ x3 = ⟨x4, π₂(⟨v0, x4⟩)⟩))}
      v1 = ⟦Π x:A. A⟧(v0)  :≡  v1 = Π(x5∈π₂(v0)). π₂(π₁(⟨v0, x5⟩))
      v0 ∈ ⟦A:Type⟧  :≡  v0 ∈ {x3 | (∃x4. (x4 ∈ {∅} ∧ (∃x5. (x5 ∈ v1 ∧ x3 = ⟨x4, x5⟩))))}
      v0 ∈ ⟦A:Type, x:A⟧  :≡  v0 ∈ {x3 | (∃x4. (x4 ∈ ⟦A:Type⟧ ∧ (∃x5. (x5 ∈ π₂(x4) ∧ x3 = ⟨x4, x5⟩))))}

    lemmas used
      intoT.congrTy : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ⟦λA:Type. λx:A. x⟧(x1) → x2 ∈ ⟦Π A:Type. Π x:A. A⟧(x1)))))))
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
      intoT.congrTy#2 : (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type, x:A⟧ → (∀x2. (x2 = π₂(x1) → x2 ∈ π₂(π₁(x1))))))))
      ext.pair : (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type⟧ → (∀x2. (x2 ∈ π₂(x1) → (∀x3. (x3 = ⟨x1, x2⟩ → x3 ∈ ⟦A:Type, x:A⟧))))))))
      pi.fun#2 : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ⟦Π A:Type. Π x:A. A⟧(x1))))))
      lam.fn#2 : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ⟦λA:Type. λx:A. x⟧(x1) → (∀x3. (x3 = x0 → x2 fun on x3))))))))
      lam.ap#2 : (∀x0. (∀x1. (∀x2. (x2 = ⟦λA:Type. λx:A. x⟧(x1) → (∀x3. (∀x4. (⟨x3, x4⟩ ∈ x2 ↔ (x3 ∈ x0 ∧ x4 = ⟦λx:A. x⟧(⟨x1, x3⟩)))))))))
      intoT.congrTy#3 : (∀x0. (GU(x0) → (∀x1. (x1 ∈ ⟦A:Type⟧ → (∀x2. (x2 = ⟦λx:A. x⟧(x1) → x2 ∈ ⟦Π x:A. A⟧(x1)))))))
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
    11           x6 ∈ π₂(π₁(⟨x1, x5⟩))    [by intoT.congrTy#2, ext.pair from 1, 8, 10]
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
    11           x6 ∈ ⟦Π x:A. A⟧(⟨x1, x5⟩)    [by intoT.congrTy#3, ext.pair#2 from 1, 8, 10]
    12       (∀x5∈x4. (∀x6. (⟨x5, x6⟩ ∈ x2 → x6 ∈ ⟦Π x:A. A⟧(⟨x1, x5⟩))))    [∀I, →I 7–11]
    13       x2 ∈ x3    [from 5, 6, 12]
    14     x2 ∈ ⟦Π A:Type. Π x:A. A⟧(x1)    [from 3, 13]
    15 (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ⟦λA:Type. λx:A. x⟧(x1) → x2 ∈ ⟦Π A:Type. Π x:A. A⟧(x1)))))))    [∀I, →I 1–14]

    proof
     1   fix x0, x1, assume GU(x0), x1 ∈ {∅}
     2   (∃!x2. x2 = ⟦λA:Type. λx:A. x⟧(x1))    [by lam.fun#2 from 1]
     3     fix x2 with (x2 = ⟦λA:Type. λx:A. x⟧(x1) ∧ (∀x3. (x3 = ⟦λA:Type. λx:A. x⟧(x1) → x3 = x2)))    [∃E 2]
     4     ⟦λA:Type. λx:A. x⟧(x1) uniquely ∈ ⟦Π A:Type. Π x:A. A⟧(x1)    [by intoT.congrTy from 1, 3]
     5 (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → ⟦λA:Type. λx:A. x⟧(x1) uniquely ∈ ⟦Π A:Type. Π x:A. A⟧(x1)))))    [∀I, →I 1–4]

## The natural numbers

[`ModelExamples.lean`](TTinZFC/ModelExamples.lean#L237) defines `ℕ = W b:2. ite b 1 0`, with
[`zero = sup ff (λb. abort b)`](TTinZFC/ModelExamples.lean#L239) and
[`succ n = sup tt (λ_. n)`](TTinZFC/ModelExamples.lean#L240). Below are their formulas
[`den`](TTinZFC/Translation.lean#L298), printed by `Print.fmt` as in [Notation](#notation), with
`γ` the point of the context, `y` the value and `U` the universe. Four further abbreviations were
passed to the printer: `x ≠ {∅}`; `{∅, {∅}}` for [the set `2`](TTinZFC/Lib.lean#L59); for a
path, [`{⟨1, a⟩}`](TTinZFC/Trees.lean#L29) and
[`b :: p`](TTinZFC/Trees.lean#L31), which is `{⟨0, b⟩} ∪ {⟨n+1, y⟩ | ⟨n, y⟩ ∈ p}`; and the
disjunction that says that [`q` is a path of `sup a f`](TTinZFC/Trees.lean#L34). The numbers
are von Neumann numerals, so `0 = ∅` and `1 = {∅}`, and `ff` is `∅` and `tt` is `{∅}`.

**`⟦ℕ⟧`.**

    y = W({x4 | (∃x5. (x5 ∈ {∅, {∅}} ∧ (∃x7. ((∃x8. (x8 = π₂(⟨γ, x5⟩) ∧ ((x8 = {∅} ∧ x7 = {∅}) ∨
        (x8 ≠ {∅} ∧ x7 = ∅)))) ∧ x4 = ⟨x5, x7⟩))))})

`ℕ` is the set [`W(K)`](TTinZFC/Trees.lean#L43) of the trees of the family
`K = {⟨a, ite a 1 0⟩ | a ∈ 2} = {⟨∅, ∅⟩, ⟨{∅}, {∅}⟩}`: the label `ff` has no branches, and the
label `tt` has one branch, `∅`. The set of trees is the intersection of the sets that are closed
under `sup`:

    y = W(K)  :≡  y = {x2 | (∀x3. ((∀x4. (∀x5. (⟨x4, x5⟩ ∈ K → (∀x6. ((x6 fun on x5 ∧ (∀x7. (∀x8.
        (⟨x7, x8⟩ ∈ x6 → x8 ∈ x3)))) → (∀x7. (x7 = sup(x4, x6) → x7 ∈ x3))))))) → x2 ∈ x3))}

A tree is a set of paths, and a path is a set of pairs `⟨n, y⟩`. The tree `sup(a, f)` has the path
`{⟨1, a⟩}`, which records its label, and for each branch `b` and each path `p` of `f(b)` the path
`b :: p`.

**`⟦zero⟧`.**

    (∃x4. (∃x5. (⟨∅, {x6 | (∃x7. ((∃x8. ((∃x9. (x9 = ∅ ∧ ((x9 = {∅} ∧ x8 = {∅}) ∨ (x9 ≠ {∅} ∧
        x8 = ∅)))) ∧ x7 ∈ x8)) ∧ (∃x8. (x8 = ⟨γ, x7⟩ ∧ (∃x9. (⊥ ∧ x6 = ⟨x7, x9⟩))))))}⟩ = ⟨x4, x5⟩ ∧
        y = {x6 | (x6 = {⟨1, x4⟩} ∨ (∃⟨b, t⟩∈x5. ∃p∈t. x6 = b :: p))})))

The label is `x4 = ∅`, and the function `x5` is the graph of `λb. abort b` on `ite ff 1 0 = ∅`,
which is empty. So the only path is the label: `⟦zero⟧ = {{⟨1, ∅⟩}}`.

**`⟦succ n⟧`**, over the context `n : ℕ`, whose points are `γ = ⟨γ', n⟩`.

    (∃x4. (∃x5. (⟨{∅}, {x6 | (∃x7. ((∃x8. ((∃x9. (x9 = {∅} ∧ ((x9 = {∅} ∧ x8 = {∅}) ∨ (x9 ≠ {∅} ∧
        x8 = ∅)))) ∧ x7 ∈ x8)) ∧ x6 = ⟨x7, π₂(π₁(⟨γ, x7⟩))⟩))}⟩ = ⟨x4, x5⟩ ∧
        y = {x6 | (x6 = {⟨1, x4⟩} ∨ (∃⟨b, t⟩∈x5. ∃p∈t. x6 = b :: p))})))

The label is `x4 = {∅}`, and the function `x5` is defined on `ite tt 1 0 = {∅}`, with the value
`π₂(π₁(⟨γ, ∅⟩)) = π₂(γ) = n` at `∅`. So `⟦succ n⟧ = {{⟨1, {∅}⟩}} ∪ {∅ :: p | p ∈ n}`: the label,
and each path of `n` with `⟨0, ∅⟩` added and its other positions moved up by one. For example
`⟦succ zero⟧ = {{⟨1, {∅}⟩}, {⟨0, ∅⟩, ⟨2, ∅⟩}}`. In general the numeral `k` has `k + 1` paths: for
each `i < k` the path `{⟨0, ∅⟩, …, ⟨i−1, ∅⟩, ⟨i+1, {∅}⟩}`, and the path
`{⟨0, ∅⟩, …, ⟨k−1, ∅⟩, ⟨k+1, ∅⟩}`.

## Arithmetic

From a derivation in the type theory of a term of the reading of a closed formula `φ` of
arithmetic, [`arith`](TTinZFC/ArithmeticSoundness.lean#L24) computes a ZFC proof of
`(∃U. GU(U)) → φ.zfc`, where `φ.zfc` is the usual formula about `ω`:

    def arith (φ : AFml 0) {t : Raw} (d : Der [] (.tm t φ.ty)) :
        Thm [] (.imp (fml% ∃ u, GUf⟨u⟩) φ.zfc)
    theorem arithmetic (φ : AFml 0) {t : Raw} : Nonempty (Der [] (.tm t φ.ty)) →
        Prf ZFC [] (.imp (fml% ∃ u, GUf⟨u⟩) φ.zfc)

To trust [`arithmetic`](TTinZFC/ArithmeticSoundness.lean#L53), read, besides the definitions of
[What to read](#what-to-read):

- [`ATm`](TTinZFC/Arithmetic.lean#L780) and [`AFml`](TTinZFC/Arithmetic.lean#L789), the terms
  (variables, `0`, `succ`, `+`, `×`) and the formulas (`=`, `⊥`, `∧`, `∨`, `→`, `∀`, `∃`) with at
  most `n` free variables, as de Bruijn indices;
- [`ATm.tm`](TTinZFC/Arithmetic.lean#L804) and [`AFml.ty`](TTinZFC/Arithmetic.lean#L812), their
  reading in the type theory: `ℕ` is the W-type of [The natural numbers](#the-natural-numbers),
  `t + s` and `t × s` are [`plus`](TTinZFC/Arithmetic.lean#L728) and
  [`times`](TTinZFC/Arithmetic.lean#L749), the applications of the closed functions
  [`addR`](TTinZFC/Arithmetic.lean#L725) and [`mulR`](TTinZFC/Arithmetic.lean#L746), defined by
  recursion on the second argument, `=` is `Id ℕ`, `⊥` is `0`, `∧` is a non-dependent `Σ`, `∨` is
  `Σ b:2. ite b A B`, `→` is a non-dependent `Π`, `∀` is `Π` over `ℕ` and `∃` is `Σ` over `ℕ`;
- [`ATm.zfc`](TTinZFC/Omega.lean#L626), [`AFml.zfcB`](TTinZFC/Omega.lean#L637) and
  [`AFml.zfc`](TTinZFC/Omega.lean#L648), their reading in ZFC: the quantifiers range over `ω`
  ([`Omega`](TTinZFC/Lib.lean#L79)), `0` is `∅`, `succ n` is `n ∪ {n}`
  ([`Suc`](TTinZFC/Lib.lean#L75)), and `+` and `×` are [`Add`](TTinZFC/Omega.lean#L459) and
  [`Mul`](TTinZFC/Omega.lean#L472).

The formulas `Add` and `Mul` define `+` and `×` by recursion on the second argument. The formula
`c = a + b` says that there is a function `f` on `b ∪ {b}` with `f(∅) = a`,
`f(k ∪ {k}) = f(k) ∪ {f(k)}` for `k ∈ b`, and `f(b) = c`. The formula `c = a · b` says the same
with `f(∅) = ∅` and `f(k ∪ {k}) = f(k) + a`. Printed as in [Notation](#notation), with `c, a, b`
the variables `x0, x1, x2`:

    x0 = x1 + x2  :≡  (∃x4. (x4 fun on x2 ∪ {x2} ∧ ((∀x5. (x5 = ∅ → ⟨x5, x1⟩ ∈ x4)) ∧
        ((∀x5∈x2. (∀x6. (⟨x5, x6⟩ ∈ x4 → (∀x7. (x7 = x5 ∪ {x5} → ⟨x7, x6 ∪ {x6}⟩ ∈ x4))))) ∧
        ⟨x2, x0⟩ ∈ x4))))

    x0 = x1 · x2  :≡  (∃x4. (x4 fun on x2 ∪ {x2} ∧ ((∀x5. (x5 = ∅ → ⟨x5, x5⟩ ∈ x4)) ∧
        ((∀x5∈x2. (∀x6. (⟨x5, x6⟩ ∈ x4 → (∀x7. (x7 = x5 ∪ {x5} → ⟨x7, x6 + x1⟩ ∈ x4))))) ∧
        ⟨x2, x0⟩ ∈ x4))))

    x0 = ω  :≡  x0 = {x1 | (∀x2. (((∃x3∈x2. x3 = ∅) ∧ (∀x3∈x2. (∃x4∈x2. x4 = x3 ∪ {x3}))) → x1 ∈ x2))}

[`Omega.lean`](TTinZFC/Omega.lean) proves induction on `ω`
([`omegaInd`](TTinZFC/Omega.lean#L66)), that `+` and `×` are total functions on `ω` (`addTot`,
`addUniq`, `mulTot`, `mulUniq`), and their recursion equations (`addZero`, `addSucc`, `mulZero`,
`mulSucc`).

The proof of `arith` is the interpretation of `d` at the point `∅` of the empty context, followed
by the bridge of [`Bridge.lean`](TTinZFC/Bridge.lean). Under `GU(U)`, the relation
[`RN`](TTinZFC/Bridge.lean#L432) relates the tree `succ^m(0)` of `⟦ℕ⟧` to `m ∈ ω`.
[`rnIso`](TTinZFC/Bridge.lean#L958) states that it is a bijection between `⟦ℕ⟧` and `ω`. It
respects `0` and `succ` ([`rnZT`](TTinZFC/Bridge.lean#L536), [`rnST`](TTinZFC/Bridge.lean#L554)),
and `+` and `×` ([`addOK`](TTinZFC/Bridge.lean#L1315), [`mulOK`](TTinZFC/Bridge.lean#L1318)). The
bridge for formulas states that at a point `c` of `⟦ℕ, …, ℕ⟧` whose variables are related to `ν`
by `R` ([`Env`](TTinZFC/Bridge.lean#L1348)), the set `⟦φ.ty⟧(c)` has an element
([`Inh`](TTinZFC/Bridge.lean#L1334)) if and only if `φ.zfcB ν` holds:

    def bridge {n : Nat} : (φ : AFml n) → (ν : Fin n → Nat) → (u o c : Nat) →
        Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ → {In (ctx (ctxN n))}⟨c, u⟩ → {Env n ν c o u} →
          ({Inh (den φ.ty)}⟨c, u⟩ ↔ {φ.zfcB ν o}))

It is defined by recursion on `φ`, and [`termBr`](TTinZFC/Bridge.lean#L1514) is its analogue for
terms. The axiom of choice is used in one place, [`choiceFn`](TTinZFC/Bridge.lean#L1586). The
lemma [`piIntro`](TTinZFC/Bridge.lean#L1911) uses it, and `bridge` uses `piIntro` only in the
case `∀`: an element of `⟦Π n:ℕ. A⟧` is a function that chooses an element of `⟦A⟧(n)` for every
`n`.

If the type theory derives a term of the reading of `φ` and a term of the reading of `¬φ`, then
ZFC refutes `∃U. GU(U)` ([`arithContradiction`](TTinZFC/ArithmeticSoundness.lean#L74)).

[`ArithmeticExamples.lean`](TTinZFC/ArithmeticExamples.lean) derives the readings of three
formulas and prints their formulas `φ.zfc`, with `x0` the set `ω`:

- (a) `∀n. 0 + n = n`, by induction on `n`:

      (∀x0. (x0 = ω → (∀x1∈x0. (∃x2. ((∃x3. (∃x4. (x3 = ∅ ∧ (x4 = x1 ∧ x2 = x3 + x4)))) ∧
          x2 = x1)))))

- (b) `¬ 0 = 1`, by the label of a tree, defined by `wrec`:

      (∀x0. (x0 = ω → ¬(∃x2. (x2 = ∅ ∧ ∅ = x2 ∪ {x2}))))

- (c) `∀n. ∃k. n = k + k ∨ n = succ (k + k)`, by induction on `n`:

      (∀x0. (x0 = ω → (∀x1∈x0. (∃x2∈x0. ((∃x4. (∃x5. (x4 = x2 ∧ (x5 = x2 ∧ x1 = x4 + x5)))) ∨
          (∃x4. ((∃x5. (∃x6. (x5 = x2 ∧ (x6 = x2 ∧ x4 = x5 + x6)))) ∧ x1 = x4 ∪ {x4})))))))

The theorems `exA_zfc`, `exB_zfc` and `exC_zfc` state, by `arithmetic`, that ZFC proves
`(∃U. GU(U)) → φ.zfc` for each of them. The proof terms are not computed. Each proof contains
interpretations of `wrec`, and in [`ArithmeticExamples.lean`](TTinZFC/ArithmeticExamples.lean)
the parts of the proof of (b) were measured: each needs between 6 and 8.3 GB of memory.

## Remarks

The following remarks concern choices in the formalization.

- The metatheory is classical.
- The interpretation of type theory in a category with families follows M. Hofmann, "Syntax and
  Semantics of Dependent Types" (1997), and T. Streicher, *Semantics of Type Theory: Correctness,
  Completeness and Independence Results* (1991): the raw terms are interpreted by recursion on
  their structure, and a derivation gives an interpretation of its judgement, by reindexing (the
  substitution lemma) and coherence. Instead of a partial function, a raw term has a type of
  interpretations, which may be empty, and two of them are equal by coherence.
- The terms carry the annotations that the interpretation needs: `lam A B t`, `app A B f a`,
  `pair A B a b`, `fst A B p`, `snd A B p`, `refl A a`, `abort C t`, `ite C c t e`, `sup A B a f`,
  `wrec A B C d w`, `allI A P t` and `allE A P h a`. Each has a congruence rule, in which the
  annotations may be replaced by equal ones. The formulas `den t` ignore the annotations.
- The structure is on an `ECwF`, whose equalities of types and terms are data and are only
  equivalences. A law between terms of types that are only equal is stated with `TmH`: there is an
  equality of the types along which the terms are equal. In `sets` the equalities are ZFC theorems
  that two formulas have the same values, and conversion keeps the formula.
- In the CwF of sets, the objects are the definable sets, the morphisms the ZFC-definable
  functions, types and terms ZFC-definable families; all laws hold up to ZFC-provable equality (a
  theorem that two formulas have the same values). There are no quotients.
- The laws of morphisms are stated over a class `P(x)` (a formula), not only over a set: `FunC P f`,
  `FEqC P f g`, with `Fun X = FunC (In X)` and `FEq X = FEqC (In X)`. Under a binder, `P` becomes
  `upC P`, the pairs `⟨x, a⟩` with `P(x)` and `a` any set, and `σ` becomes `⟨σ∘p, q⟩`.
- Free variables of an axiom are parameters, read universally.
- A rule has as premises the presuppositions that its interpretation needs. The rules `app`,
  `eta`, `fst`, `snd`, `sigEta`, `wrec` and `wrecB` have the premises that `A` and `B` are types,
  the rule `reflect` has the premises `a : A` and `b : A`, and `wrecEq` has the premises
  `C type` and `d : C[sup x f]`.
- The formulas of `Id a b`, `Σ`, `∀`, `W` and `sup` are an operation (`IdOp`, `SigOp`, `AllOp`,
  `WOp`, `SupOp`) composed with the pair `⟨a, b⟩` or with the family `λ(γ) = {⟨a, B(⟨γ, a⟩)⟩ | a ∈
  A(γ)}`. So their reindexing and congruence are those of pairs and of `λ`. The formula of
  `Id A a b` does not mention `A`.
- `2` and `Prop` have the same interpretation, `{∅, {∅}}`. A proposition is a subset of `{∅}`,
  `PLift p` has the formula of `p`, and `refl` and every proof of a proposition are `∅`.
- A tree of a W-type is a set of paths, as in [`Trees.lean`](TTinZFC/Trees.lean). The trees are
  the elements of every set closed under `sup`, and they form a set because `𝒫𝒫(N × M)` is closed
  under `sup`, for `N` inductive and `M` a set of the labels and the branches. So `W(γ)` is a set
  also when `A` is large, without ordinals and without the axiom of choice. The interpretation uses no choice; only
  the bridge of [Arithmetic](#arithmetic) uses it, in one place.
  The recursion has the value `v` at `w` if `⟨w, v⟩` is in an attempt, a set of pairs in which
  the second component of each pair is the value of the step at pairs of the same set.
- The recursion `wrec` is an operation of the structure (`TTModel`). Its step is a term over the
  context `Γ, x : A, f : B → W, h : Π b:B. C(f b)` of the structure,
  [`stepObj`](TTinZFC/TTModel.lean#L63). In `sets`, the lemmas of [`W.lean`](TTinZFC/W.lean) are
  stated for formulas whose types are equal to those of the CwF ([`WF`](TTinZFC/W.lean#L523),
  [`WH`](TTinZFC/W.lean#L530)), and `setsModel` gives them the types of the structure.
- The raw term `abort C t` is interpreted by the formula `⊥`, which defines no set. The rule
  `abort` has the premise `t : 0`, so the interpretation of its context has no element, and `⊥`
  is then a term of every type.
