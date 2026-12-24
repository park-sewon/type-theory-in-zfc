import TTinZFC.Bridge
/-!
# Arithmetic soundness

From a derivation of `⊢ t : φ.ty` in the type theory, for a closed formula `φ` of arithmetic,
`arith` computes a ZFC proof of `(∃U. GU(U)) → φ.zfc`. Here `φ.zfc` is `φ` about `ω`
(`Omega.lean`). It does not mention universes or trees.

The proof is that of soundness (`proof`), at the point `∅` of the empty context, followed by the
bridge (`Bridge.lean`): `⟦φ.ty⟧(∅)` has the element `⟦t⟧(∅)`, so `φ.zfcB` holds. The bridge uses
the axiom of choice in the case `∀`.
-/

-- Closed proofs are computed when they are used, not when the module is loaded.
set_option compiler.extract_closed false

namespace TTinZFC.Bridge
open Fml Tac Lib Cat CwF ModelExamples Arithmetic

attribute [local zsimp] AFml.zfcB_ren

/-- **Arithmetic soundness, as a computation.** A derivation of `⊢ t : φ.ty` gives a ZFC proof of
`(∃U. GU(U)) → φ.zfc`. -/
def arith (φ : AFml 0) {t : Raw} (d : Der [] (.tm t φ.ty)) :
    Thm [] (.imp (fml% ∃ u, GUf⟨u⟩) φ.zfc) :=
  -- the proof of `d` is computed once, and its two uses share it
  let pd := proof d
  have ht : Fun (ctx []) (den t) := tmFun pd
  have hT : IntoT (ctx []) (den t) (den φ.ty) := tmInto pd
  have hb : (ν : Fin 0 → Nat) → (u o e : Nat) → Thm [] (fml% GUf⟨u⟩ → Omega⟨o⟩ →
      {In (ctx [])}⟨e, u⟩ → {Env 0 ν e o u} → ({Inh (den φ.ty)}⟨e, u⟩ ↔ {φ.zfcB ν o})) :=
    fun ν u o e => bridge φ ν u o e
  by
  zunfold AFml.zfc
  zintro hU
  zobtain ⟨u, hu⟩ := hU
  zintro o ho
  -- the point `∅` of the empty context
  zobtain ⟨e, he⟩ := empEx
  zhave hγ := pt0 u e he
  zobtain ⟨y, hy, _⟩ := ht u hu e hγ
  zhave hk := hb (fun i => cons o id i.elim0) u o e hu ho hγ
  zhave hE : fml% {Env 0 (fun i => cons o id i.elim0) e o u}
  · zunfold Env EnvK
    zintro h; zexact h
  zapply hk hE
  zunfold Inh
  zexists y
  zexact hT u hu e hγ y hy

/-- **Arithmetic soundness.** If the type theory derives a term of `φ.ty`, then ZFC proves
`(∃U. GU(U)) → φ.zfc`. -/
theorem arithmetic (φ : AFml 0) {t : Raw} : Nonempty (Der [] (.tm t φ.ty)) →
    Prf ZFC [] (.imp (fml% ∃ u, GUf⟨u⟩) φ.zfc) :=
  fun ⟨d⟩ => check_sound (decide_eq_true ((arith φ d).ok _))

/-- From derivations of terms of `φ.ty` and of `(¬φ).ty`, a ZFC proof of `¬∃U. GU(U)`. -/
def arithRefutes (φ : AFml 0) {t s : Raw} (d : Der [] (.tm t φ.ty))
    (d' : Der [] (.tm s (AFml.imp φ .bot).ty)) : Thm [] (fml% ¬ ∃ u, GUf⟨u⟩) :=
  have h1 := arith φ d
  have h2 := arith (.imp φ .bot) d'
  by
  zintro hU
  zhave k1 := h1 hU
  zhave k2 := h2 hU
  zunfold AFml.zfc at k1
  zunfold AFml.zfc AFml.zfcB at k2
  zobtain ⟨u, hu⟩ := hU
  zobtain ⟨o, _, ho⟩ := guOmega u hu
  zexact k2 o ho (k1 o ho)

/-- **Corollary.** If the type theory derives a term of the reading of `φ` and one of the reading
of `¬φ`, then ZFC refutes `∃U. GU(U)`. -/
theorem arithContradiction (φ : AFml 0) {t s : Raw} : Nonempty (Der [] (.tm t φ.ty)) →
    Nonempty (Der [] (.tm s (AFml.imp φ .bot).ty)) → Prf ZFC [] (fml% ¬ ∃ u, GUf⟨u⟩) :=
  fun ⟨d⟩ ⟨d'⟩ =>
    have h := arithRefutes φ d d'
    check_sound (p := h.pf) (decide_eq_true (h.ok _))

end TTinZFC.Bridge
