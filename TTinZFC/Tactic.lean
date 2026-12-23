import TTinZFC.Thm
import Lean.Elab.Tactic
/-!
# Tactics for writing proofs

A goal is `Thm Γ φ`. Variables and hypotheses are bound by Lean names, so a proof never counts a de
Bruijn index: a variable is a Lean `x : Nat`, and a hypothesis is a token `h : Hyp φ`, which stands
for the hypothesis `φ` in any later context.

Goals and hypotheses are kept in the normal form of `zsimp`; formulas are compared in that form,
and the equalities are proved by `zsimp`.

* `zintro x h …`: `∀I`, `→I`.
* `zexact p`, `zapply p`, `zhave h := p`, `zhave h : φ := p`: here `p` is a hypothesis `h`, a `Thm`,
  or an application `p a b …`, where an argument instantiates a `∀` or proves the premise of an `→`
  (or of an `↔`, from left to right).
* `zobtain ⟨x, h₁, h₂⟩ := p`: `∃E` and `∧E`.
* `zcases p with h₁ h₂`: `∨E`.
* `zexists a`, `zsplit` (`∧I`, `↔I`), `zleft`, `zright`, `zexfalso`, `zbycontra h`, `zrfl`, `zsymm`,
  `zrw p using φ` (`=E` with the motive `φ`, a formula whose variable `0` is the hole).
-/

namespace TTinZFC.Tac
open Lean Meta Elab Tactic

/-- `(Γ, φ)` for the type `Thm Γ φ`. -/
def getThm (e : Expr) : MetaM (Expr × Expr) := do
  let e ← whnfR (← instantiateMVars e)
  match e.getAppFnArgs with
  | (``Thm, #[Γ, φ]) => pure (Γ, φ)
  | _ => throwError "expected a proof `Thm Γ φ`, got{indentExpr e}"

/-- `φ` for the type `Hyp φ`. -/
def getHyp? (e : Expr) : MetaM (Option Expr) := do
  match (← instantiateMVars e).getAppFnArgs with
  | (``Hyp, #[φ]) => pure (some φ)
  | _ => pure none

def mkThm (Γ φ : Expr) : Expr := mkApp2 (mkConst ``Thm) Γ φ
def mkCons (φ Γ : Expr) : Expr := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Fml) φ Γ

/-- The normal form of a formula, with a proof that it is equal. -/
def norm (e : Expr) (extra : Array Name := #[]) : MetaM Simp.Result := do
  let some ext ← getSimpExtension? `zsimp | throwError "the simp set zsimp is missing"
  let mut th ← ext.getTheorems
  for n in extra do
    th ← if (← getConstInfo n) matches .thmInfo _ then th.addConst n else th.addDeclToUnfold n
  let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[th])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp e ctx (simprocs := #[← Simp.getSimprocs])
  pure r

/-- `t : Thm Γ ψ` as a proof of `φ`, if `ψ` and `φ` have the same normal form. -/
def castTo? (t ψ φ : Expr) : MetaM (Option Expr) := do
  if ← withReducible (isDefEq ψ φ) then return some t
  let r1 ← norm ψ
  let r2 ← norm φ
  unless ← withReducible (isDefEq r1.expr r2.expr) do return none
  let e ← mkEqTrans (← r1.getProof) (← mkEqSymm (← r2.getProof))
  return some (← mkAppM ``Thm.cast #[e, t])

def castTo (t ψ φ : Expr) : MetaM Expr := do
  match ← castTo? t ψ φ with
  | some t => pure t
  | none => throwError "the formulas differ:{indentExpr (← norm ψ).expr}\nand{indentExpr (← norm φ).expr}"

/-- A proof of `φ ∈ Γ`, found by matching the formulas syntactically. -/
partial def mkMem (φ Γ : Expr) : MetaM Expr := do
  let Γ' ← whnfR Γ
  match Γ'.getAppFnArgs with
  | (``List.cons, #[α, a, t]) =>
    if ← withReducible (isDefEq φ a) then
      mkAppOptM ``List.Mem.head #[α, a, t]
    else
      let m ← mkMem φ t
      mkAppOptM ``List.Mem.tail #[α, φ, a, t, m]
  | _ =>
    let ty ← mkAppM ``List.Mem #[φ, Γ]
    for d in ← getLCtx do
      if !d.isImplementationDetail then
        if ← withReducible (isDefEq d.type ty) then return d.toExpr
    throwError "no hypothesis{indentExpr φ}"

/-- Replace the goal `Thm Γ φ` by `Thm Γ φ'`, for the normal form `φ'` of `φ`. -/
def normGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let (Γ, φ) ← getThm (← g.getType)
  let r ← norm φ
  if r.expr == φ then return g
  let g' ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ r.expr) (← g.getTag)
  g.assign (← mkAppM ``Thm.cast #[← mkEqSymm (← r.getProof), g'])
  return g'.mvarId!

/-- Add the token `h : Hyp φ`. -/
def addHyp (g : MVarId) (h : Name) (φ : Expr) : MetaM MVarId := do
  let g ← g.assert h (mkApp (mkConst ``Hyp) φ) (mkConst ``trivial)
  let (_, g) ← g.intro1P
  return g

/-- The goal is `Thm (φ :: Γ) ψ`: put `φ` in normal form, and name it `h`. -/
def normHead (g : MVarId) (h : Name) : MetaM (MVarId × Expr) := g.withContext do
  let (Γ', ψ) ← getThm (← g.getType)
  let Γ' ← whnfR Γ'
  let (``List.cons, #[_, φ, Γ]) := Γ'.getAppFnArgs | throwError "no first hypothesis"
  let r ← norm φ
  let g' ← mkFreshExprSyntheticOpaqueMVar (mkThm (mkCons r.expr Γ) ψ) (← g.getTag)
  g.assign (← mkAppOptM ``Thm.castHyp #[Γ, φ, r.expr, ψ, ← r.getProof, g'])
  return (← addHyp g'.mvarId! h r.expr, r.expr)

/-- `ψ` and a proof of it, cut in as the hypothesis `h`. -/
def cutIn (g : MVarId) (t ψ : Expr) (h : Name) : MetaM MVarId := g.withContext do
  let (Γ, G) ← getThm (← g.getType)
  let g' ← mkFreshExprSyntheticOpaqueMVar (mkThm (mkCons ψ Γ) G) (← g.getTag)
  g.assign (← mkAppOptM ``Thm.cut #[Γ, ψ, G, t, g'])
  addHyp g'.mvarId! h ψ

/-! ### Proofs in the context -/

/-- A hypothesis, a `Thm`, in normal form. -/
def elabAtom (Γ : Expr) (stx : Syntax) : TacticM (Expr × Expr) := do
  let t ← Tactic.elabTerm stx none (mayPostpone := false)
  let ty ← instantiateMVars (← inferType t)
  if let some φ ← getHyp? ty then
    let m ← mkMem φ Γ
    return (← mkAppOptM ``Thm.hyp #[Γ, φ, m], φ)
  let (Γ', φ) ← getThm ty
  -- a proof without hypotheses is weakened
  let t ← if ← isDefEq Γ' Γ then pure t
    else if (← whnfR Γ').isAppOf ``List.nil then mkAppOptM ``Thm.closed #[Γ, φ, t]
    else throwError "the proof has other hypotheses:{indentExpr Γ'}"
  let r ← norm φ
  if r.expr == φ then return (t, φ)
  return (← mkAppM ``Thm.cast #[← r.getProof, t], r.expr)

/-- Is `stx` a proof, rather than a Lean term to be elaborated as such? -/
def isProof (stx : Syntax) : TacticM Bool := do
  try
    let t ← withoutRecover <| Tactic.elabTerm stx none (mayPostpone := true)
    let ty ← whnfR (← instantiateMVars (← inferType t))
    return ty.isAppOf ``Thm || ty.isAppOf ``Hyp
  catch _ => return false

mutual
/-- Elaborate a proof in the context `Γ`; return it and its formula, in normal form. -/
partial def elabZ (Γ : Expr) (stx : Syntax) : TacticM (Expr × Expr) := do
  match stx with
  | `($f:term $args*) =>
    -- the longest prefix `f a₁ … aᵢ` that is a Lean term, then proofs applied to the rest
    for i in [0:args.size] do
      let hd ← if i = 0 then pure f else `($f $(args.extract 0 i)*)
      if ← withoutModifyingState (isProof hd) then
        let mut (t, ψ) ← elabAtom Γ hd
        for a in args.extract i args.size do
          (t, ψ) ← applyZ Γ t ψ a
        return (t, ψ)
    elabAtom Γ stx
  | `(($p)) => elabZ Γ p
  | _ => elabAtom Γ stx

/-- Apply the proof `t : ψ` to the argument `a`. -/
partial def applyZ (Γ t ψ : Expr) (a : Syntax) : TacticM (Expr × Expr) := do
  let ψw ← whnfR ψ
  match ψw.getAppFnArgs with
  | (``Fml.all, #[body]) =>
    let x ← Tactic.elabTermEnsuringType a (mkConst ``Nat)
    let t' ← mkAppOptM ``Thm.allE #[Γ, body, x, t]
    let r ← norm (mkApp2 (mkConst ``Fml.inst) body x)
    return (← mkAppM ``Thm.cast #[← r.getProof, t'], r.expr)
  | (``Fml.imp, #[A, B]) =>
    let (ta, A') ← elabZ Γ a
    let ta ← castTo ta A' A
    return (← mkAppOptM ``Thm.impE #[Γ, A, B, t, ta], B)
  | (``Fml.iff, #[A, B]) =>
    let (ta, A') ← elabZ Γ a
    let ta ← castTo ta A' A
    return (← mkAppOptM ``Thm.iffMp #[Γ, A, B, t, ta], B)
  | _ => throwError "cannot apply a proof of{indentExpr ψ}"
end

/-- The main goal, with its hypotheses and conclusion. -/
def goalParts : TacticM (MVarId × Expr × Expr) := do
  let g ← getMainGoal
  let (Γ, φ) ← g.withContext do getThm (← g.getType)
  return (g, Γ, φ)

/-! ### The tactics -/

/-- Normalize the goal. -/
elab "znorm" : tactic => do
  let g ← getMainGoal
  replaceMainGoal [← normGoal g]

/-- `∀I` and `→I`, naming the variable or the hypothesis. -/
elab "zintro" xs:(ppSpace colGt binderIdent)+ : tactic => do
  for x in xs do
    let x : Term := ⟨if x.raw[0].isIdent then x.raw[0] else mkHole x⟩
    let (g, _, φ) ← goalParts
    let φ ← whnfR φ
    if φ.isAppOfArity ``Fml.all 1 then
      evalTactic (← `(tactic| refine Thm.allI fun $x => ?_))
      replaceMainGoal [← normGoal (← getMainGoal)]
    else if φ.isAppOfArity ``Fml.imp 2 then
      evalTactic (← `(tactic| refine Thm.impI' fun $x => ?_))
    else
      g.withContext do throwError "zintro: the goal is not ∀ or →:{indentExpr φ}"

/-- Close the goal with a proof. -/
elab "zexact " e:term : tactic => do
  let (g, Γ, φ) ← goalParts
  g.withContext do
    let (t, ψ) ← elabZ Γ e
    g.assign (← castTo t ψ φ)
  replaceMainGoal []

/-- Close the goal with a proof of `A₁ → … → φ`; the premises become goals. -/
elab "zapply " e:term : tactic => do
  let (g, Γ, φ) ← goalParts
  let gs ← g.withContext do
    let (t, ψ) ← elabZ Γ e
    let mut t := t
    let mut ψ := ψ
    let mut gs := #[]
    repeat
      if let some t' ← castTo? t ψ φ then
        g.assign t'
        return gs.toList
      let ψw ← whnfR ψ
      match ψw.getAppFnArgs with
      | (``Fml.imp, #[A, B]) =>
        let gA ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ A)
        gs := gs.push gA.mvarId!
        t ← mkAppOptM ``Thm.impE #[Γ, A, B, t, gA]
        ψ := B
      | (``Fml.iff, #[A, B]) =>
        if (← castTo? t B φ).isSome then
          let gA ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ A)
          gs := gs.push gA.mvarId!
          t ← mkAppOptM ``Thm.iffMp #[Γ, A, B, t, gA]
          ψ := B
        else if (← castTo? t A φ).isSome then
          let gB ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ B)
          gs := gs.push gB.mvarId!
          t ← mkAppOptM ``Thm.iffMpr #[Γ, A, B, t, gB]
          ψ := A
        else throwError "zapply: cannot conclude{indentExpr φ}\nfrom{indentExpr ψ}"
      | _ => throwError "zapply: cannot conclude{indentExpr φ}\nfrom{indentExpr ψ}"
    return gs.toList
  replaceMainGoal gs

/-- `zhave h := p`, `zhave h : φ := p`: add a hypothesis. `zhave h : φ`: prove it first. -/
syntax "zhave " ident (" : " term)? " := " term : tactic
syntax "zhave " ident " : " term : tactic

elab_rules : tactic
  | `(tactic| zhave $h:ident $[: $ty]? := $e) => do
    let (g, Γ, _) ← goalParts
    let g' ← g.withContext do
      let (t, ψ) ← elabZ Γ e
      let (t, ψ) ← match ty with
        | none => pure (t, ψ)
        | some ty =>
          let φ ← Tactic.elabTermEnsuringType ty (mkConst ``Fml)
          let φ := (← norm φ).expr
          pure (← castTo t ψ φ, φ)
      cutIn g t ψ h.getId
    replaceMainGoal [g']
  | `(tactic| zhave $h:ident : $ty) => do
    let (g, Γ, G) ← goalParts
    let gs ← g.withContext do
      let φ ← Tactic.elabTermEnsuringType ty (mkConst ``Fml)
      let φ := (← norm φ).expr
      let gφ ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ φ)
      let g' ← mkFreshExprSyntheticOpaqueMVar (mkThm (mkCons φ Γ) G) (← g.getTag)
      g.assign (← mkAppOptM ``Thm.cut #[Γ, φ, G, gφ, g'])
      return [gφ.mvarId!, ← addHyp g'.mvarId! h.getId φ]
    replaceMainGoal gs

/-- Take apart the hypothesis `ψ` by the pattern: `∃E` and `∧E`. -/
partial def obtainHyp (g : MVarId) (pat : Syntax) (ψ : Expr) : TacticM MVarId := g.withContext do
  match pat with
  | `($h:ident) => addHyp g h.getId ψ
  | `(_) => pure g
  | `(⟨$ps,*⟩) =>
    let ps := ps.getElems
    if ps.size = 1 then return ← obtainHyp g ps[0]! ψ
    let (Γ, G) ← getThm (← g.getType)
    let t ← mkAppOptM ``Thm.hyp #[Γ, ψ, ← mkMem ψ Γ]
    let rest ← if ps.size = 2 then pure ps[1]! else `(⟨$(ps.extract 1 ps.size),*⟩)
    let ψw ← whnfR ψ
    match ψw.getAppFnArgs with
    | (``Fml.ex, #[body]) =>
      let `($x:ident) := ps[0]! | throwError "obtain: a name for the variable is expected"
      let g' ← withLocalDeclD x.getId (mkConst ``Nat) fun xv => do
        let g' ← mkFreshExprSyntheticOpaqueMVar
          (mkThm (mkCons (mkApp2 (mkConst ``Fml.inst) body xv) Γ) G) (← g.getTag)
        g.assign (← mkAppOptM ``Thm.exE #[Γ, body, G, t, ← mkLambdaFVars #[xv] g'])
        return g'.mvarId!
      let (g', φ) ← normHead g' `_h
      obtainHyp g' rest φ
    | (``Fml.and, #[A, B]) =>
      let g1 ← if ps[0]!.raw.isOfKind ``Lean.Parser.Term.hole then pure g else
        obtainHyp (← cutIn g (← mkAppOptM ``Thm.andL #[Γ, A, B, t]) A `_h) ps[0]! A
      g1.withContext do
        let (Γ1, G1) ← getThm (← g1.getType)
        let t1 ← mkAppOptM ``Thm.hyp #[Γ1, ψ, ← mkMem ψ Γ1]
        let g2 ← cutIn g1 (← mkAppOptM ``Thm.andR #[Γ1, A, B, t1]) B `_h
        let _ := G1
        obtainHyp g2 rest B
    | _ => throwError "obtain: not ∃ or ∧:{indentExpr ψ}"
  | _ => throwError "obtain: bad pattern"

/-- `∃E` and `∧E` on a proof, by a pattern such as `⟨x, h₁, h₂⟩`. -/
elab "zobtain " pat:term " := " e:term : tactic => do
  let (g, Γ, _) ← goalParts
  let g' ← g.withContext do
    let (t, ψ) ← elabZ Γ e
    let g ← if t.isAppOf ``Thm.hyp then pure g else cutIn g t ψ `_h
    obtainHyp g pat ψ
  replaceMainGoal [g']

/-- `∨E`: the two cases, with the hypotheses named. -/
elab "zcases " e:term " with " h1:ident h2:ident : tactic => do
  let (g, Γ, G) ← goalParts
  let gs ← g.withContext do
    let (t, ψ) ← elabZ Γ e
    let (``Fml.or, #[A, B]) := (← whnfR ψ).getAppFnArgs | throwError "zcases: not ∨"
    let g1 ← mkFreshExprSyntheticOpaqueMVar (mkThm (mkCons A Γ) G) (← g.getTag)
    let g2 ← mkFreshExprSyntheticOpaqueMVar (mkThm (mkCons B Γ) G) (← g.getTag)
    g.assign (← mkAppOptM ``Thm.orE #[Γ, A, B, G, t, g1, g2])
    return [← addHyp g1.mvarId! h1.getId A, ← addHyp g2.mvarId! h2.getId B]
  replaceMainGoal gs

/-- `∃I` with the witness `a`. -/
elab "zexists " a:term : tactic => do
  let (g, Γ, φ) ← goalParts
  let g' ← g.withContext do
    let (``Fml.ex, #[body]) := (← whnfR φ).getAppFnArgs | throwError "zexists: not ∃"
    let x ← Tactic.elabTermEnsuringType a (mkConst ``Nat)
    let g' ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ (mkApp2 (mkConst ``Fml.inst) body x)) (← g.getTag)
    g.assign (← mkAppOptM ``Thm.exI #[Γ, body, x, g'])
    normGoal g'.mvarId!
  replaceMainGoal [g']

/-- `∧I`, and `↔I` (two implications). -/
elab "zsplit" : tactic => do
  let (g, Γ, φ) ← goalParts
  let gs ← g.withContext do
    match (← whnfR φ).getAppFnArgs with
    | (``Fml.and, #[A, B]) =>
      let a ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ A)
      let b ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ B)
      g.assign (← mkAppOptM ``Thm.andI #[Γ, A, B, a, b])
      return [a.mvarId!, b.mvarId!]
    | (``Fml.iff, #[A, B]) =>
      let a ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ (mkApp2 (mkConst ``Fml.imp) A B))
      let b ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ (mkApp2 (mkConst ``Fml.imp) B A))
      g.assign (← mkAppOptM ``Thm.iffI #[Γ, A, B, a, b])
      return [a.mvarId!, b.mvarId!]
    | _ => throwError "zsplit: not ∧ or ↔"
  replaceMainGoal gs

/-- `∨I` on the left. -/
elab "zleft" : tactic => do
  let (g, Γ, φ) ← goalParts
  let g' ← g.withContext do
    let (``Fml.or, #[A, B]) := (← whnfR φ).getAppFnArgs | throwError "zleft: not ∨"
    let a ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ A)
    g.assign (← mkAppOptM ``Thm.orL #[Γ, A, B, a])
    return a.mvarId!
  replaceMainGoal [g']

/-- `∨I` on the right. -/
elab "zright" : tactic => do
  let (g, Γ, φ) ← goalParts
  let g' ← g.withContext do
    let (``Fml.or, #[A, B]) := (← whnfR φ).getAppFnArgs | throwError "zright: not ∨"
    let b ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ B)
    g.assign (← mkAppOptM ``Thm.orR #[Γ, A, B, b])
    return b.mvarId!
  replaceMainGoal [g']

/-- `zunfold e₁ … [at h]`: rewrite the goal, or the hypothesis `h`, with the equations `eᵢ`, which
unfold defined formulas. -/
syntax "zunfold " (ppSpace colGt ident)+ (" at " ident)? : tactic
elab_rules : tactic | `(tactic| zunfold $es* $[at $loc]?) => do
  let (g, Γ, _) ← goalParts
  let extra ← es.mapM fun e => realizeGlobalConstNoOverloadWithInfo e
  match loc with
  | none =>
    let g' ← g.withContext do
      let (Γ, φ) ← getThm (← g.getType)
      let r ← norm φ extra
      if r.expr == φ then throwError "zunfold: no progress"
      let g' ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ r.expr) (← g.getTag)
      g.assign (← mkAppM ``Thm.cast #[← mkEqSymm (← r.getProof), g'])
      pure g'.mvarId!
    replaceMainGoal [g']
  | some h =>
    let g' ← g.withContext do
      let (t, φ) ← elabAtom Γ h
      let r ← norm φ extra
      if r.expr == φ then throwError "zunfold: no progress on{indentExpr φ}"
      cutIn g (← mkAppM ``Thm.cast #[← r.getProof, t]) r.expr h.getId
    replaceMainGoal [g']

/-- `ztrans b`: prove `a = c` from `a = b` and `b = c`. -/
macro "ztrans " b:term : tactic => `(tactic| refine Thm.eqTrans (j := $b) ?_ ?_)

/-- Prove `⊥` instead. -/
macro "zexfalso" : tactic => `(tactic| refine Thm.efq ?_)
/-- By contradiction, with the hypothesis `h : ¬φ`. -/
macro "zbycontra " h:ident : tactic => `(tactic| (refine Thm.raa' fun $h => ?_))
/-- `a = a`. -/
macro "zrfl" : tactic => `(tactic| exact Thm.eqI _)
/-- From `b = a`, `a = b`. -/
macro "zsymm" : tactic => `(tactic| refine Thm.eqSymm ?_)

/-- `zrw p using φ`: for `p : a = b`, prove `φ[b]` from `φ[a]`. `zrw ← p using φ`: the converse. -/
syntax "zrw " ("← ")? term " using " term : tactic
elab_rules : tactic
  | `(tactic| zrw $[←%$rev]? $e using $φ) => do
    let (g, Γ, G) ← goalParts
    let g' ← g.withContext do
      let (t, ψ) ← elabZ Γ e
      let (``Fml.eq, #[a, b]) := (← whnfR ψ).getAppFnArgs | throwError "zrw: not an equation"
      let (t, a, b) ← if rev.isSome then
          pure (← mkAppOptM ``Thm.eqSymm #[Γ, a, b, t], b, a)
        else pure (t, a, b)
      let φ ← Tactic.elabTermEnsuringType φ (mkConst ``Fml)
      let ga ← mkFreshExprSyntheticOpaqueMVar (mkThm Γ (mkApp2 (mkConst ``Fml.inst) φ a)) (← g.getTag)
      let t ← mkAppOptM ``Thm.eqE #[Γ, a, b, φ, t, ga]
      g.assign (← castTo t (mkApp2 (mkConst ``Fml.inst) φ b) G)
      normGoal ga.mvarId!
    replaceMainGoal [g']

end TTinZFC.Tac
