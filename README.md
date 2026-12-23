# Type theory in ZFC

It is well known that type theory has a model in sets. The model is a category
with families (CwF) over the category of sets, where a set is a set of ZFC. A
formalization of this model often takes its sets from the proof assistant. In
Lean, for example, a set can be an element of Mathlib's type `ZFSet`. Soundness
is then a theorem of Lean about the elements of `ZFSet`, and it does not produce
a proof in ZFC.

This project carries the interpretation to the end. We define the
[syntax of a type theory](TTinZFC/TT.lean#L15) and the
[syntax of ZFC](TTinZFC/FOL.lean#L15) in Lean, and we use Lean as the
metatheory of both. We then define a
[computable function](TTinZFC/Model.lean#L868) that takes a derivation of
`Γ ⊢ t : A` and returns a proof in ZFC that `⟦t⟧` is an element of `⟦A⟧`. The CwF
is the method. Each of its operations transforms ZFC proofs into ZFC proofs.

This is a prototype by Sewon Park. Claude (Anthropic) was used to write the Lean
code and this documentation. The code has not been fully reviewed by a human.

## The construction

We define the two theories, then the
[category of sets of ZFC](TTinZFC/CwF.lean#L804), then
[a CwF on this category](TTinZFC/CwF.lean#L819), and finally the
[interpretation of derivations](TTinZFC/Model.lean#L390) in the CwF.

**ZFC.** A formula is an element of an inductive type
[`Fml`](TTinZFC/FOL.lean#L15), built from `∈`, `=`, the connectives and the
quantifiers. The axioms of ZFC are a predicate
[`ZFC`](TTinZFC/ZFC.lean#L110) on formulas, and
[`Prf ZFC Γ φ`](TTinZFC/FOL.lean#L121) says that `φ` is derivable from the
axioms and the hypotheses `Γ`. Proofs are also data. A proof term is an element
of an inductive type [`Pf`](TTinZFC/Proof.lean#L112), and a computable function
[`check`](TTinZFC/Proof.lean#L450) decides whether a proof term proves a given
formula. We prove that `check` is
[sound for `Prf`](TTinZFC/Proof.lean#L454).

**The type theory.** The type theory has the types `0`, `1` and `2`, dependent
products `Π` and sums `Σ`, W-types, identity types `Id` with equality reflection,
an impredicative universe `Prop` of proof-irrelevant propositions, and one
universe `Type`. The type `PLift p` is the type of proofs of a proposition `p`.
The universe `Type` contains `Prop` and is closed under all of these types.
The [raw terms](TTinZFC/TT.lean#L15) form an inductive type, and
[`Der Γ j`](TTinZFC/TT.lean#L106) is the inductive type of derivations of the
judgement `j` in the context `Γ`.

**The universe.** We interpret `Type` by a Grothendieck universe `U` with an
infinite element. ZFC does not prove that such a set exists. Every formula below
therefore has `U` as a parameter, and every ZFC proof has the hypothesis
[`GU(U)`](TTinZFC/ZFC.lean#L130), which says that `U` is such a universe.

**The category of sets.** The language of ZFC has no terms, so we give a set by a
formula that defines it.

- An [object](TTinZFC/Cat.lean#L241) is a formula `X(x)` with a ZFC proof that
  exactly one set satisfies it.
- A [morphism](TTinZFC/Cat.lean#L246) from `X` to `Y` is a formula `f(x, y)` with
  a ZFC proof that it defines a function from `X` to `Y`.
- An [equality of two morphisms](TTinZFC/Cat.lean#L252) is a ZFC proof that they
  have the same values.

If the sets were those of `ZFSet`, an object would be an element of a Lean type
and a morphism would be a Lean function. Here both consist of syntax.

**The category with families.** Types and terms are given in the same way.

- A [type over `Γ`](TTinZFC/CwF.lean#L33) is a formula `A(γ, s)` with a ZFC proof
  that it defines exactly one set `A(γ)` for each `γ ∈ Γ`.
- A [term of `A`](TTinZFC/CwF.lean#L38) is a formula `t(γ, y)` with a ZFC proof
  that it defines exactly one set `t(γ)` for each `γ ∈ Γ`, and a ZFC proof that
  `t(γ) ∈ A(γ)`.

The [operations of a CwF](TTinZFC/Struct.lean#L40) and those for the types are
computable functions on these data. For example,
[application](TTinZFC/Pi.lean#L861) takes a term `f` of `Π x:A. B` and a term `a`
of `A`. It returns the formula that defines `f(γ)(a(γ))` and a ZFC proof that this
set is an element of `B(γ, a(γ))`. It builds this proof from the ZFC proofs
contained in `f` and `a`. The laws of the CwF hold up to equality provable in ZFC.

**The interpretation.** We define the interpretation by recursion on derivations.
It interprets each rule of the type theory by the operations and laws of the CwF. A
derivation of `Γ ⊢ t : A` becomes a term of the CwF, and this term contains the ZFC
proof of membership.

## The theorem

The interpretation proves the
[following theorem](TTinZFC/Model.lean#L876).

    theorem Model.interpretation (d : Der Γ j) : Prf ZFC [] (judg Γ j)

The formula [`judg Γ j`](TTinZFC/Model.lean#L804) expresses the judgement `j` in
the language of ZFC. For `Γ ⊢ t : A` it is

    ∀U. GU(U) → ∀γ ∈ ⟦Γ⟧. ⟦t⟧(γ) ∈ ⟦A⟧(γ)

where `⟦t⟧(γ) ∈ ⟦A⟧(γ)` abbreviates that exactly one `y` satisfies the formula
`⟦t⟧(γ, y)`, and that this `y` is an element of `⟦A⟧(γ)`. For an equality judgement,
`judg Γ j` says that both sides define the same set. The function
[`Model.proof`](TTinZFC/Model.lean#L868) computes the proof term, and the
theorem [`Model.proof_check`](TTinZFC/Model.lean#L871) says that `check`
accepts it.

The type `0` is interpreted by `∅`. A derivation of `⊢ t : 0` would therefore give a
ZFC proof that no universe `U` with `GU(U)` exists. It follows that `0` has no
derivable term in the empty context if ZFC is
[consistent with the existence of such a universe](TTinZFC/Model.lean#L910).

## An example

The type `1` is interpreted by `{∅}` and its element `⋆` by `∅`. The interpretation
of the empty context is also `{∅}`. The function `Model.proof` maps the
[derivation of `⊢ ⋆ : 1`](TTinZFC/ModelExamples.lean#L9) to a proof term with
196 steps. We print it with two lemmas and with trivial steps collapsed.

    lemmas used
      empty.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ∅)))))
      star.into : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ∅ → x2 ∈ {∅}))))))

    proof
     1   fix x0, x1, assume GU(x0), x1 ∈ {∅}
     2   (∃!x2. x2 = ∅)    [by empty.fun from 1]
     3     fix x2 with (x2 = ∅ ∧ (∀x3. (x3 = ∅ → x3 = x2)))    [∃E 2]
     4     ∅ uniquely ∈ {∅}    [by star.into from 1, 3]
     5 (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → ∅ uniquely ∈ {∅}))))    [∀I, →I 1–4]

The variable `x0` is `U` and the variable `x1` is `γ`. Line 5 is the formula
`judg Γ j` of this judgement. [DETAILS.md](DETAILS.md) explains the notation and
contains the proof for `⊢ λA:Type. λx:A. x : Π A:Type. Π x:A. A`.

The file [ModelExamples.lean](TTinZFC/ModelExamples.lean) contains further
derivations with their ZFC proofs, such as transport along an identity and the
natural numbers as a W-type.

## Related work

Rabe and Iancu [translate Isabelle/HOL to ZFC](https://kwarc.info/frabe/Research/RI_isabelle_10.pdf)
in the logical framework LF. They represent both theories in LF, and the typing of
LF guarantees that the translation is sound. Krauss and Schropp
[translate Isabelle/HOL proof terms to Isabelle/ZF](https://link.springer.com/doi/10.1007/978-3-642-14052-5_23),
whose kernel checks the results. The source of both translations is simple type
theory, while our source is a dependent type theory.

Yang, Guilloud and Kunčak
[embed dependent function types with universes](https://arxiv.org/abs/2603.12827)
in Tarski–Grothendieck set theory in the proof assistant Lisa. A tactic produces a
set-theoretic proof for each typing judgement. They do not define the syntax of the
type theory formally, so they have no theorem about all derivations.

The tool [tenet-zfc](https://github.com/keithadler/tenet-zfc) translates Lean proofs
to Metamath proofs from ZFC with universes. It covers a much larger type theory than
we do. External verifiers check each output, and the tool claims no theorem about the
translation.

Barras [proves in Coq](https://jfr.unibo.it/article/view/1695) the soundness of
set-theoretic models of the Calculus of Constructions with universes, over an
axiomatized set theory. The project
[lean4-zfc-embed](https://github.com/kbr-/lean4-zfc-embed) proves in Lean that the
type theory of Lean4Lean has a model in `ZFSet`, assuming inaccessible cardinals.
Both results are about truth in a model, while ours is about derivability in ZFC.

We do not know of another formalized translation from the derivations of a dependent
type theory to ZFC proofs. We have not made a systematic search.

## Building

The project needs Lean 4.37.0 and has no other dependencies. Run `lake build`. It
needs about 3 GB of memory. The file [DETAILS.md](DETAILS.md) describes the source
files and lists the definitions to read in order to trust the theorem.

The proofs of the two largest examples, transport and `isZero 0 ≡ tt`, are checked
in the separate target `LargeExamples`, which `lake build` does not build. Run
`lake build LargeExamples` after `lake build`. It needs about 8.5 GB of memory,
because the formulas in these proof terms are not shared.

The licence is MIT No Attribution (MIT-0). See [LICENSE](LICENSE).
