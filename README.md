# Type theory in ZFC

We take Lean as the metatheory and define in it a
[type theory](TTinZFC/TT.lean#L113) and [ZFC](TTinZFC/ZFC.lean#L110). We then
define a [category with families](TTinZFC/CwF.lean#L826) (CwF) on the
[category of definable sets of ZFC](TTinZFC/CwF.lean#L811), and we interpret
the type theory in this CwF. The operations of the CwF are computable functions
that transform ZFC proofs into ZFC proofs. The interpretation is therefore a
[computable function](TTinZFC/Model.lean#L868) that translates a derivation of
`Γ ⊢ t : A` into a ZFC proof that `⟦t⟧` is an element of `⟦A⟧`.

This is a prototype by Sewon Park. Claude (Anthropic) was used to write the Lean
code and this documentation. The code has not been fully reviewed by a human.

## The construction

This section describes each part of the construction and links it to its
definition in Lean.

**ZFC.** ZFC is a theory in first-order logic, so we first define the logic and
then the axioms. A [formula](TTinZFC/FOL.lean#L18) is built from the atomic
formulas `x ∈ y` and `x = y` by `⊥`, `→` and `∀`. The other connectives and `∃`
are abbreviations. For a set of axioms `T`, the relation
[`Prf T Γ φ`](TTinZFC/FOL.lean#L124) says that `φ` is derivable from `T` and the
hypotheses `Γ` in natural deduction for classical logic with equality. The
[axioms of ZFC](TTinZFC/ZFC.lean#L110) are a predicate `ZFC` on formulas. Hence
`Prf ZFC [] φ` says that `φ` is a theorem of ZFC.

**ZFC proofs.** The relation `Prf` says only that a derivation exists. In order to
compute with proofs, we also define [proof terms](TTinZFC/Proof.lean#L112) and a
computable function [`check`](TTinZFC/Proof.lean#L450), which checks whether a
proof term proves a given formula from the axioms of ZFC. If it does, then
[`Prf ZFC [] φ` holds](TTinZFC/Proof.lean#L454) for this formula `φ`. By a
[ZFC proof](TTinZFC/Thm.lean#L229) of `φ` we mean a proof term together with a
proof in Lean that it proves `φ`.

**The type theory.** The type theory has the types `0`, `1` and `2`, dependent
products `Π` and sums `Σ`, W-types, identity types `Id` with equality reflection,
an impredicative universe `Prop` of proof-irrelevant propositions, and one
universe `Type`. The type `PLift p` is the type of proofs of a proposition `p`.
The universe `Type` contains `Prop` and is closed under all of these types.
The [raw terms](TTinZFC/TT.lean#L15) form an inductive type, and a context is a
list of raw terms. A [judgement](TTinZFC/TT.lean#L95) has one of the forms
`A type`, `t : A`, `A ≡ B` and `t ≡ s : A`. The type
[`Der Γ j`](TTinZFC/TT.lean#L113) of derivations of the judgement `j` in the
context `Γ` is inductive, and it has one constructor for each rule. A context is
well formed if each of its types is derivable in the context of the types before
it. We prove that the context of every derivable judgement is
[well formed](TTinZFC/TT.lean#L236).

**The universe.** We interpret `Type` by a Grothendieck universe with an infinite
element. A Grothendieck universe is a transitive set that is closed under pairs,
power sets and unions of families indexed by its elements. It is well known that
one with an infinite element exists if and only if there is an inaccessible
cardinal, so ZFC does not prove that it exists, unless ZFC is inconsistent. We
therefore fix a variable `U` and write [`GU(U)`](TTinZFC/ZFC.lean#L130) for the
formula that says that `U` is such a universe. The formulas below have `U` as a
parameter, and the ZFC proofs below have the hypothesis `GU(U)`. We omit `U` from
the notation until we state the theorem.

**Sets.** In ZFC a set is whatever a variable ranges over. The language has no
names for particular sets, and ZFC is only syntax here, so there is no Lean type of
its sets. We can therefore speak of a particular set only through a formula that
defines it. For example, the formula `∀z. z ∉ x` defines the empty set, because ZFC
proves that exactly one `x` satisfies it. A
[definable set](TTinZFC/Cat.lean#L241) is a formula `X(x)` with a ZFC proof that
exactly one `x` satisfies it. We write [`y ∈ X`](TTinZFC/Cat.lean#L24) for the
formula `∃x. X(x) ∧ y ∈ x`.

**The category of sets.** The objects are the definable sets.

- A [morphism](TTinZFC/Cat.lean#L249) from `X` to `Y` is a formula `f(x, y)` with
  a ZFC proof that it defines a function from `X` to `Y`.
- An [equality of two morphisms](TTinZFC/Cat.lean#L259) is a ZFC proof that they
  have the same values.

**The category with families.** A category with families consists of a category,
whose objects interpret contexts, of types and terms over each object, and of
operations for substitution and for the extension of an object by a type. We write
`Γ` for a definable set when it plays the role of a context.

- A [type over `Γ`](TTinZFC/CwF.lean#L33) is a formula `A(γ, s)` with a ZFC proof
  that it defines exactly one set `A(γ)` for each `γ ∈ Γ`.
- A [term of `A`](TTinZFC/CwF.lean#L41) is a formula `t(γ, y)` with a ZFC proof
  that it defines exactly one set `t(γ)` for each `γ ∈ Γ`, and a ZFC proof that
  `t(γ) ∈ A(γ)`.

The [operations of a CwF](TTinZFC/Struct.lean#L40) and those for the types are
computable functions on these data. For example,
[application](TTinZFC/Pi.lean#L861) takes a term `f` of `Π x:A. B` and a term `a`
of `A`. It returns the formula that defines `f(γ)(a(γ))` and a ZFC proof that this
set is an element of `B(γ, a(γ))`. It builds this proof from the ZFC proofs
contained in `f` and `a`. The laws of the CwF hold up to equality provable in ZFC.

**The interpretation.** We define formulas `⟦Γ⟧`, `⟦A⟧` and `⟦t⟧` for all raw
contexts and terms. If `Γ ⊢ t : A` is derivable, then `⟦Γ⟧` is a definable set,
`⟦A⟧` is a type over `⟦Γ⟧`, and `⟦t⟧` is a term of `⟦A⟧`. For example, `⟦Type⟧` is
`U`. The formulas are defined by recursion
on raw [contexts](TTinZFC/Model.lean#L70) and
[terms](TTinZFC/Model.lean#L39). The ZFC proofs are constructed by recursion on
[derivations](TTinZFC/Model.lean#L390), where each rule is interpreted by
the operations and laws of the CwF. The interpretation of a derivation of
`Γ ⊢ t : A` therefore contains the ZFC proof of membership.

## The theorem

The interpretation proves the
[following theorem](TTinZFC/Model.lean#L876).

    theorem Model.interpretation (d : Der Γ j) : Prf ZFC [] (judg Γ j)

The formula [`judg Γ j`](TTinZFC/Model.lean#L804) expresses the judgement `j` in
the language of ZFC. For `Γ ⊢ t : A` it is

    ∀U. GU(U) → ∀γ ∈ ⟦Γ⟧(U). ⟦t⟧(U, γ) ∈ ⟦A⟧(U, γ)

where `⟦Γ⟧(U)`, `⟦A⟧(U, γ)` and `⟦t⟧(U, γ)` are the sets defined by the formulas
`⟦Γ⟧`, `⟦A⟧` and `⟦t⟧` for the universe `U`. The last part abbreviates that exactly
one `y` satisfies the formula `⟦t⟧(U, γ, y)`, and that this `y` is an element of
`⟦A⟧(U, γ)`. For `Γ ⊢ A type`, the formula says that `⟦A⟧(U, γ)` is exactly one set
for each `γ ∈ ⟦Γ⟧(U)`. For an equality judgement, `judg Γ j` says that both sides
define the same set. The function [`Model.proof`](TTinZFC/Model.lean#L868)
computes the proof term, and the theorem
[`Model.proof_check`](TTinZFC/Model.lean#L871) says that `check` accepts
it.

ZFC also proves that `⟦Γ⟧(U)` is
[exactly one set](TTinZFC/Model.lean#L880) for every universe `U`,
so the quantifier over `γ ∈ ⟦Γ⟧(U)` has its intended meaning.

The type `0` is interpreted by `∅`. A derivation of `⊢ t : 0` would therefore give a
ZFC proof that no universe `U` with `GU(U)` exists. It follows that `0` has no
derivable term in the empty context if ZFC is
[consistent with the existence of such a universe](TTinZFC/Model.lean#L915).

## An example

The type `1` is interpreted by `{∅}` and its element `⋆` by `∅`. The interpretation
of the empty context is also `{∅}`. The function `Model.proof` maps the
[derivation of `⊢ ⋆ : 1`](TTinZFC/ModelExamples.lean#L9) to a proof term with
196 steps. We print it with two of its lemmas stated without proof, and with each
chain of elimination steps written in one line.

    lemmas used
      empty.fun : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∃!x2. x2 = ∅)))))
      star.into : (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → (∀x2. (x2 = ∅ → x2 ∈ {∅}))))))

    proof
     1   fix x0, x1, assume GU(x0), x1 ∈ {∅}
     2   (∃!x2. x2 = ∅)    [by empty.fun from 1]
     3     fix x2 with (x2 = ∅ ∧ (∀x3. (x3 = ∅ → x3 = x2)))    [∃E 2]
     4     ∅ uniquely ∈ {∅}    [by star.into from 1, 3]
     5 (∀x0. (GU(x0) → (∀x1. (x1 ∈ {∅} → ∅ uniquely ∈ {∅}))))    [∀I, →I 1–4]

The variable `x0` is `U` and the variable `x1` is `γ`. The variable `x0` occurs
only in the hypothesis, because this judgement does not involve `Type`. The
expression `∅ uniquely ∈ {∅}` says that exactly one set is equal to `∅` and that it
is an element of `{∅}`. Line 5 is the formula `judg Γ j` of this judgement.
[DETAILS.md](DETAILS.md) explains the notation and contains the proof for
`⊢ λA:Type. λx:A. x : Π A:Type. Π x:A. A`.

The file [ModelExamples.lean](TTinZFC/ModelExamples.lean) contains further
derivations, such as the symmetry of identity and the natural numbers as a W-type.
Their ZFC proofs are computed and checked when the project is built, except for the
two largest ones, which are checked by a separate target described under
[Building](#building).

## Try it

After `lake build`, write a derivation in a file `My.lean` in the directory of the
project.

```lean
import TTinZFC
open TTinZFC Model

/-- `⊢ λx:1. ⋆ : Π x:1. 1` -/
def d : Der [] (.tm (.lam .unit .star) (.pi .unit .unit)) :=
  .lam (.el .unit) (.wk (.el .unit) .star)

#eval IO.println (Print.summary [] (proof d).pf)
#eval IO.println (Print.full [] (proof d).pf)
```

The command `lake env lean My.lean` prints the ZFC proof twice. The function
`Print.summary` prints the main proof and the statements of the lemmas that it
uses, and `Print.full` prints every step. Even for this derivation the full proof
has about 2500 steps. A derivation has to be written out rule by rule, because the
project contains no type checker.

## Related work

The model of type theory in sets is well known. Its formalizations often take the
sets from the proof assistant. In Lean, for example, a set can be an element of
Mathlib's type `ZFSet`. The project
[lean4-zfc-embed](https://github.com/kbr-/lean4-zfc-embed) proves in this way that
the type theory of Lean4Lean has a model, assuming inaccessible cardinals. Barras
[proves in Coq](https://jfr.unibo.it/article/view/1695) the soundness of
set-theoretic models of the Calculus of Constructions with universes, over an
axiomatized set theory. These are theorems of the proof assistant about its sets,
and they do not produce proofs in ZFC.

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

We do not know of another formalized translation from the derivations of a dependent
type theory to ZFC proofs. We have not made a systematic search.

## Building

The project needs Lean 4.37.0 and has no other dependencies. Run `lake build`. It
needs about 3 GB of memory. The file [DETAILS.md](DETAILS.md) describes the source
files and lists the definitions to read in order to trust the theorem.

The proofs of the two largest examples, transport and `isZero 0 ≡ tt`, are checked
in the separate target `LargeExamples`, which `lake build` does not build. Run
`lake build LargeExamples` after `lake build`. It needs about 8.5 GB of memory.

The licence is MIT No Attribution (MIT-0). See [LICENSE](LICENSE).
