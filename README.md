# Type theory in ZFC

We take Lean as the metatheory. We define a [type theory](TTinZFC/TypeTheory.lean#L201) and the notion of a
[category with families](TTinZFC/Struct.lean#L40) (CwF), and we prove
[Hofmann's soundness theorem](TTinZFC/SoundnessW.lean#L805), which says that the type
theory has an interpretation in every CwF with
[the necessary structure](TTinZFC/TTModel.lean#L280). We then define
[ZFC](TTinZFC/ZFC.lean#L110), [the category of its definable sets](TTinZFC/CwF.lean#L822),
and [a CwF on this category](TTinZFC/CwF.lean#L837). [A term of this CwF](TTinZFC/CwF.lean#L41)
contains a ZFC proof that its value is an element of its type. The soundness theorem
for this CwF is therefore a
[translation of type theory into ZFC](TTinZFC/Translation.lean#L573). It is a
[computable function](TTinZFC/Translation.lean#L576) that takes a derivation of
`Γ ⊢ t : A` and returns a ZFC proof that `⟦t⟧` is an element of `⟦A⟧`.

This is a prototype by Sewon Park. Claude (Anthropic) was used to write the Lean code
and this documentation. The code has not been fully reviewed by a human.

## Soundness

This section describes the [type theory](TTinZFC/TypeTheory.lean#L201) and its
[interpretation](TTinZFC/Interpretation.lean#L400) in an arbitrary
[CwF](TTinZFC/Struct.lean#L40). It does not involve ZFC.

**The type theory.** The type theory has the types `0`, `1` and `2`, dependent products
`Π` and sums `Σ`, W-types, identity types `Id` with
[equality reflection](TTinZFC/TypeTheory.lean#L283), an impredicative universe `Prop` of
[proof-irrelevant](TTinZFC/TypeTheory.lean#L318) propositions, and one universe `Type`. The type
`PLift p` is the type of proofs of a proposition `p`. The universe `Type` contains `Prop`
and is closed under all of these types.

**Derivations.** The [raw terms](TTinZFC/TypeTheory.lean#L26) form an inductive type,
and a context is a list of raw terms. A [judgement](TTinZFC/TypeTheory.lean#L182) has one
of the forms `A type`, `t : A`, `A ≡ B` and `t ≡ s : A`. The type
[`Der Γ j`](TTinZFC/TypeTheory.lean#L201) of derivations of the judgement `j` in the
context `Γ` is inductive, and it has one constructor for each rule. A context is
[well formed](TTinZFC/TypeTheory.lean#L346) if each of its types is derivable in the context of the types before it. We prove
that the context of every derivable judgement is
[well formed](TTinZFC/TypeTheory.lean#L353).

**Annotations.** Raw terms are annotated with types. For example, the application of `f`
to `a` is written [`app A B f a`](TTinZFC/TypeTheory.lean#L32), where `Π x:A. B` is the type of `f`. We need the
annotations because [application in a CwF](TTinZFC/Formers.lean#L52) depends on `A` and `B`, and equality reflection
makes it impossible to recover them from `f`.

**Categories with families.** A [CwF](TTinZFC/Struct.lean#L40) consists of a [category](TTinZFC/Struct.lean#L23),
whose objects interpret contexts, of [types](TTinZFC/Struct.lean#L42) and
[terms](TTinZFC/Struct.lean#L45) over each object, and of operations for
[substitution](TTinZFC/Struct.lean#L54) and for the
[extension](TTinZFC/Struct.lean#L86) of an object by a type. Morphisms, types and terms
come with their own equality, as sets do in Bishop's constructive mathematics. The
[structure for the type theory](TTinZFC/TTModel.lean#L280) consists of
[operations for each type](TTinZFC/Formers.lean#L27), such as
[`Π`](TTinZFC/Formers.lean#L42), [`λ`](TTinZFC/Formers.lean#L50) and
[application](TTinZFC/Formers.lean#L52). Its laws are β, η, congruence and stability under
substitution, together with equality reflection and uniqueness of identity proofs for `Id`,
proof irrelevance for `Prop`, and the decoding of the codes in `Type`.

**The theorem.** The [soundness theorem](TTinZFC/SoundnessW.lean#L805) says that
a derivation of `Γ ⊢ j` gives
[an interpretation of `Γ`](TTinZFC/Interpretation.lean#L485) and
[of `j`](TTinZFC/Interpretation.lean#L492) in every CwF with this structure. A judgement can have many derivations, so the proof also needs
[coherence](TTinZFC/Coherence.lean#L270), which says that any two
[interpretations of a raw term](TTinZFC/Interpretation.lean#L400) are equal. The theorem and its proof follow Hofmann and Streicher. We prove
it as a computable function.

## The model in ZFC

This section describes [ZFC](TTinZFC/ZFC.lean#L110) and [the CwF](TTinZFC/CwF.lean#L837) to
which we apply the [soundness theorem](TTinZFC/SoundnessW.lean#L805).

**ZFC.** ZFC is a theory in first-order logic, so we first define the logic and then the
axioms. A [formula](TTinZFC/FOL.lean#L18) is built from the atomic formulas `x ∈ y` and
`x = y` by `⊥`, `→` and `∀`. The other connectives and `∃` are abbreviations. For a set of
axioms `T`, the relation [`Prf T Γ φ`](TTinZFC/FOL.lean#L169) says that `φ` is derivable
from `T` and the hypotheses `Γ` in natural deduction for classical logic with equality.
The [axioms of ZFC](TTinZFC/ZFC.lean#L110) are a predicate `ZFC` on formulas. Hence
`Prf ZFC [] φ` says that `φ` is a theorem of ZFC.

**ZFC proofs.** The relation `Prf` says only that a derivation exists. In order to compute
with proofs, we also define [proof terms](TTinZFC/Proof.lean#L114) and a computable
function [`check`](TTinZFC/Proof.lean#L463), which checks whether a proof term proves
a given formula from the axioms of ZFC. If it does, then
[`Prf ZFC [] φ` holds](TTinZFC/Proof.lean#L467) for this formula `φ`. By a
[ZFC proof](TTinZFC/Thm.lean#L236) of `φ` we mean a proof term together with a proof in
Lean that it proves `φ`.

**The universe.** We interpret `Type` by a [Grothendieck universe](TTinZFC/ZFC.lean#L130) with an infinite
element.
A Grothendieck universe is a transitive set that is closed under pairs, power sets and
unions of families indexed by its elements. It is well known that one with an infinite
element exists if and only if there is an inaccessible cardinal, so ZFC does not prove
that it exists, unless ZFC is inconsistent. We therefore fix a variable `U` and write
[`GU(U)`](TTinZFC/ZFC.lean#L130) for the formula that says that `U` is such a universe.
The formulas below have `U` as a parameter, and the ZFC proofs below have the hypothesis
`GU(U)`. We omit `U` from the notation until we state the theorem about the translation.

**Sets.** In ZFC a set is whatever a variable ranges over. The language has no names for
particular sets, and ZFC is only syntax here, so there is no Lean type of its sets. We can
therefore speak of a particular set only through a formula that defines it. For example,
the formula `∀z. z ∉ x` defines [the empty set](TTinZFC/ZFC.lean#L101), because ZFC proves that exactly one `x`
satisfies it. A [definable set](TTinZFC/Cat.lean#L249) is a formula `X(x)` with a ZFC
proof that exactly one `x` satisfies it. We write [`y ∈ X`](TTinZFC/Cat.lean#L24) for the
formula `∃x. X(x) ∧ y ∈ x`.

**The category of definable sets.** The objects of
[the category](TTinZFC/CwF.lean#L822) are the definable sets.

- A [morphism](TTinZFC/Cat.lean#L257) from `X` to `Y` is a formula `f(x, y)` with a ZFC
  proof that it defines a function from `X` to `Y`.
- An [equality of two morphisms](TTinZFC/Cat.lean#L267) is a ZFC proof that they have the
  same values.

**The CwF of definable sets.** We write `Γ` for a definable set when it plays the role of a
context in [the CwF](TTinZFC/CwF.lean#L837).

- A [type over `Γ`](TTinZFC/CwF.lean#L33) is a formula `A(γ, y)` with a ZFC proof that it
  defines exactly one set `A(γ)` for each `γ ∈ Γ`.
- A [term of `A`](TTinZFC/CwF.lean#L41) is a formula `t(γ, y)` with a ZFC proof that it
  defines exactly one set `t(γ)` for each `γ ∈ Γ`, and a ZFC proof that `t(γ) ∈ A(γ)`.
- An [equality of two types](TTinZFC/CwF.lean#L805) or
  [of two terms](TTinZFC/CwF.lean#L807) is a ZFC proof that they have the same values.

This CwF has the [structure for the type theory](TTinZFC/Translation.lean#L270).
For example, [application](TTinZFC/Pi.lean#L864) takes a term `f` of `Π x:A. B` and a
term `a` of `A`. It returns the formula that defines `f(γ)(a(γ))` and a ZFC proof that this
set is an element of `B(γ, a(γ))`. It builds this proof from the ZFC proofs contained in
`f` and `a`.

## The translation

The [translation](TTinZFC/Translation.lean#L573) is the
[soundness theorem](TTinZFC/SoundnessW.lean#L805) for the
[CwF of definable sets](TTinZFC/CwF.lean#L837). It has the
[following consequence](TTinZFC/Translation.lean#L586).

    theorem interpretation (d : Der Γ j) : Prf ZFC [] (judg Γ j)

The formula [`judg Γ j`](TTinZFC/Translation.lean#L526) expresses the judgement `j` in
the language of ZFC. For `Γ ⊢ t : A` it is

    ∀U. GU(U) → ∀γ ∈ ⟦Γ⟧(U). ⟦t⟧(U, γ) ∈ ⟦A⟧(U, γ)

The formulas [`⟦Γ⟧`](TTinZFC/Translation.lean#L329) and
[`⟦t⟧`](TTinZFC/Translation.lean#L298) are defined by recursion on raw contexts and
terms, and they do not depend on the annotations. For example, `⟦Type⟧` is `U`. We prove
that every [interpretation of a raw term](TTinZFC/Interpretation.lean#L400) `t` in the CwF of definable sets has
[the formula `⟦t⟧`](TTinZFC/Translation.lean#L377).

The last part of `judg Γ j` abbreviates that exactly one `y` satisfies the formula
`⟦t⟧(U, γ, y)`, and that this `y` is an element of the set defined by `⟦A⟧`. For
`Γ ⊢ A type`, the formula says that `⟦A⟧(U, γ)` is exactly one set for each `γ ∈ ⟦Γ⟧(U)`.
For an equality judgement, `judg Γ j` says that both sides define the same set. ZFC also
proves that `⟦Γ⟧(U)` is
[exactly one set](TTinZFC/Translation.lean#L591) for every universe `U`,
so the quantifier over `γ ∈ ⟦Γ⟧(U)` has its intended meaning.

The function [`proof`](TTinZFC/Translation.lean#L576) computes the ZFC proof of
`judg Γ j` from `d`, and the theorem
[`proof_check`](TTinZFC/Translation.lean#L581) says that [`check`](TTinZFC/Proof.lean#L463) accepts it.

The type `0` is interpreted by [`∅`](TTinZFC/CwF.lean#L632). A derivation of `⊢ t : 0` would
therefore give a ZFC proof that
[no universe `U` with `GU(U)` exists](TTinZFC/Translation.lean#L604). It follows that `0` has no derivable term
in the empty context if ZFC is
[consistent with the existence of such a universe](TTinZFC/Translation.lean#L629).

## An example

The type `1` is interpreted by `{∅}` and its element `⋆` by `∅`. The interpretation of the
empty context is also `{∅}`. The function [`proof`](TTinZFC/Translation.lean#L576) maps the
[derivation of `⊢ ⋆ : 1`](TTinZFC/ModelExamples.lean#L18) to a proof term with 247
steps. We print it with two of its lemmas stated without proof, and with each chain of
elimination steps written in one line.

    lemmas used
      empty.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ∅)))))
      intoT.congrTy : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ∅ → x2 ∈ {∅}))))))

    proof
     1   fix x0, x1, assume GU(x0), x1 ∈ {∅}
     2   (∃!x2. x2 = ∅)    [by empty.fun from 1]
     3     fix x2 with (x2 = ∅ ∧ (∀x3. (x3 = ∅ → x3 = x2)))    [∃E 2]
     4     ∅ uniquely ∈ {∅}    [by intoT.congrTy from 1, 3]
     5 (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → ∅ uniquely ∈ {∅}))))    [∀I, →I 1–4]

The proof fixes a universe `x0` and an element `x1` of the empty context. Line 2 says that
exactly one set is equal to `∅`, and line 3 names it `x2`. Line 4 says that this set is an
element of `{∅}`. Line 5 is the formula [`judg Γ j`](TTinZFC/Translation.lean#L526) of this judgement. The variable `x0`
occurs only in the hypothesis, because the judgement does not involve `Type`.

[DETAILS.md](DETAILS.md) explains the notation and contains the proof for
`⊢ λA:Type. λx:A. x : Π A:Type. Π x:A. A`. The file
[ModelExamples.lean](TTinZFC/ModelExamples.lean) contains further derivations, such as
[transport along an identity](TTinZFC/ModelExamples.lean#L103) and
[the natural numbers as a W-type](TTinZFC/ModelExamples.lean#L247). Their ZFC proofs are
computed and checked when the project is built, except for the largest one, which is
described under [Building](#building).

## Try it

After `lake build`, write a [derivation](TTinZFC/TypeTheory.lean#L201) in a file `My.lean` in the directory of the project.

```lean
import TTinZFC
open TTinZFC

/-- `⊢ λx:1. ⋆ : Π x:1. 1` -/
def d : Der [] (.tm (.lam .unit .unit .star) (.pi .unit .unit)) :=
  .lam (.el .unit) (.wk (.el .unit) .star)

#eval IO.println (Print.summary [] (proof d).pf)
#eval IO.println (Print.full [] (proof d).pf)
```

The command `lake env lean My.lean` prints the [ZFC proof](TTinZFC/Thm.lean#L236) twice. The function
[`Print.summary`](TTinZFC/Print.lean#L387) prints the main proof and the statements of the
lemmas that it uses, and [`Print.full`](TTinZFC/Print.lean#L410) prints the proofs of all lemmas as well. Even for this derivation the full
proof has more than 2000 lines. A derivation has to be written out rule by rule, because
the project contains no type checker.

## Related work

The interpretation of type theory in a CwF is due to Hofmann, "Syntax and Semantics of
Dependent Types", and builds on Streicher, "Semantics of Type Theory". We add no new
mathematics to it.

The model of type theory in sets is well known. Its formalizations often take the sets
from the proof assistant. In Lean, for example, a set can be an element of Mathlib's type
`ZFSet`. The checker [Con-Leche](https://github.com/leanprover/con-leche) for Lean is
proved correct in Lean by a model in an abstract set theory, which is also instantiated on
`ZFSet` under the assumption of inaccessible cardinals. The project
[lean4-zfc-embed](https://github.com/kbr-/lean4-zfc-embed) builds on it and gives a model
of the type theory of Lean4Lean. Barras
[proves in Coq](https://jfr.unibo.it/article/view/1695) the soundness of set-theoretic
models of the Calculus of Constructions with universes, over an axiomatized set theory.
These are theorems of the proof assistant about its sets, and they do not produce proofs
in ZFC.

Bresolin and Mamino [prove](https://arxiv.org/abs/2610.30433) that a sentence of
second-order arithmetic is a theorem of ZFC with infinitely many inaccessible cardinals if
and only if the corresponding type is inhabited in the type theory of Lean. They formalize
the direction from ZFC to type theory in Lean. We formalize the other direction for a much
smaller type theory, and we do not treat arithmetic.

Rabe and Iancu [translate Isabelle/HOL to ZFC](https://kwarc.info/frabe/Research/RI_isabelle_10.pdf)
in the logical framework LF. They represent both theories in LF, and the typing of LF
guarantees that the translation is sound. Krauss and Schropp
[translate Isabelle/HOL proof terms to Isabelle/ZF](https://link.springer.com/doi/10.1007/978-3-642-14052-5_23),
whose kernel checks the results. The source of both translations is simple type theory,
while our source is a dependent type theory.

Yang, Guilloud and Kunčak
[embed dependent function types with universes](https://arxiv.org/abs/2603.12827) in
Tarski–Grothendieck set theory in the proof assistant Lisa. A tactic produces a
set-theoretic proof for each typing judgement. They do not define the syntax of the type
theory formally, so they have no theorem about all derivations.

The tool [tenet-zfc](https://github.com/keithadler/tenet-zfc) translates Lean proofs to
Metamath proofs from ZFC with universes. It covers a much larger type theory than we do.
External verifiers check each output, and the tool claims no theorem about the translation.

We do not know of another formalized translation from the derivations of a dependent type
theory to ZFC proofs. We have not made a systematic search.

## Building

The project needs Lean 4.37.0 and has no other dependencies. Run `lake build`. It needs
about 3 GB of memory. The file [DETAILS.md](DETAILS.md) describes the source files and
lists the definitions to read in order to trust the theorem.

The largest example, [`isZero 0 ≡ tt`](TTinZFC/ModelExamples.lean#L280), is checked in the
separate target [`LargeExamples`](LargeExamples.lean).
Run `lake build LargeExamples` after `lake build`. It needs about 6 GB of memory and
several minutes.

The licence is MIT No Attribution (MIT-0). See [LICENSE](LICENSE).
