import TTinZFC.Explicit
/-!
# Printing ZFC proofs

Formulas are printed with abbreviations: `x = ∅`, `x = {a, b}`, `x = ⟨a, b⟩`, `⟨a, b⟩ ∈ f`,
`f : d → X` (a function from `d` to `X`), `f fun on d` (a function on `d`), `GU(U)`, `x = {z | φ}`,
`∀z∈a`, `∃z∈a`, `∧`, `∨`, `↔`, `∃`, `¬`. An abbreviation is found by matching a template against
the formula, so it is printed only where it is exact.

Variables are named by the level at which they are bound, counting the variables fixed by `∀I` in
the proof: `x0, x1, …`. Free variables of a lemma (its parameters) are `p0, p1, …`.

Proofs are printed in Fitch style, one numbered line per step, with the lines they use. Lemmas are
printed once, before the proof that uses them. A closed, purely logical subproof (such as the
tautologies behind the derived rules) is printed as one line, unless `expand` is set.
-/

namespace TTinZFC.Print
open Fml

/-! ### Matching templates -/

/-- Match the template `t` against `φ` at binder depth `b`; `σ` assigns the free variables of `t`. -/
def unify : Fml → Fml → Nat → Array (Option Nat) → Option (Array (Option Nat))
  | .mem i j, .mem i' j', b, σ => do let σ ← var i i' b σ; var j j' b σ
  | .eq i j, .eq i' j', b, σ => do let σ ← var i i' b σ; var j j' b σ
  | .bot, .bot, _, σ => some σ
  | .imp t u, .imp φ ψ, b, σ => do let σ ← unify t φ b σ; unify u ψ b σ
  | .all t, .all φ, b, σ => unify t φ (b + 1) σ
  | _, _, _, _ => none
where
  var (i i' b : Nat) (σ : Array (Option Nat)) : Option (Array (Option Nat)) :=
    if i < b then (if i = i' then some σ else none)
    else if i' < b then none
    else
      let v := i - b
      let w := i' - b
      match σ[v]? with
      | some none => some (σ.set! v (some w))
      | some (some w') => if w = w' then some σ else none
      | none => none

/-- The variables of `φ` at which the `n` free variables of `t` are, if `φ` is an instance of `t`. -/
def matchT (t : Fml) (n : Nat) (φ : Fml) : Option (List Nat) := do
  let σ ← unify t φ 0 (Array.replicate n none)
  σ.toList.mapM id

/-! ### Formulas -/

/-- The name of variable `i` under `b` binders of the formula, with `e` variables fixed. -/
def name (e b i : Nat) : String :=
  if i < b + e then s!"x{e + b - 1 - i}" else s!"p{i - b - e}"

/-- Templates with a fixed meaning; `{}` is replaced by the names of their free variables. -/
def templates : List (Fml × Nat × (List String → String)) :=
  [ (fGU, 1, fun v => s!"GU({v[0]!})"),
    (fEmp, 1, fun v => s!"{v[0]!} = ∅"),
    (tr .star, 1, fun v => s!"{v[0]!} = ∅"),
    (fUp, 3, fun v => s!"{v[0]!} = \{{v[1]!}, {v[2]!}}"),
    (fPair, 3, fun v => s!"{v[0]!} = ⟨{v[1]!}, {v[2]!}⟩"),
    (fInG 0 1 2, 3, fun v => s!"⟨{v[1]!}, {v[2]!}⟩ ∈ {v[0]!}"),
    (fFn, 3, fun v => s!"{v[0]!} : {v[1]!} → {v[2]!}"),
    (fFun, 2, fun v => s!"{v[0]!} fun on {v[1]!}"),
    (fSuc, 2, fun v => s!"{v[0]!} = {v[1]!} ∪ \{{v[1]!}}") ]

/-! Decoding the defined connectives. -/

def asAnd : Fml → Option (Fml × Fml)
  | .imp (.imp φ (.imp ψ .bot)) .bot => some (φ, ψ)
  | _ => none
def asIff (φ : Fml) : Option (Fml × Fml) := do
  let (.imp φ ψ, .imp ψ' φ') ← asAnd φ | none
  if φ = φ' ∧ ψ = ψ' then some (φ, ψ) else none
def asEx : Fml → Option Fml
  | .imp (.all (.imp φ .bot)) .bot => some φ
  | _ => none
/-- `φ` is printed with a connective of its own, though it is a negation. -/
def defined (φ : Fml) : Bool := (asAnd φ).isSome || (asEx φ).isSome
def atomic : Fml → Bool
  | .mem .. | .eq .. | .bot => true
  | _ => false

mutual
/-- Formulas, with abbreviations. Display code: `partial`, since the fallbacks rebuild formulas. -/
partial def fmt (e : Nat) : Nat → Fml → String
  | b, φ =>
    match templates.findSome? fun (t, n, f) => (matchT t n φ).map fun l => f (l.map (name e b)) with
    | some s => s
    | none => fmtGo e b φ

partial def fmtGo (e : Nat) (b : Nat) (φ : Fml) : String :=
  let x := name e (b + 1) 0
  if let some (φ, ψ) := asIff φ then s!"({fmt e b φ} ↔ {fmt e b ψ})"
  else if let some φ := asEx φ then
    match asAnd φ with
    | some (.mem 0 k, ψ) => if k ≠ 0 then s!"(∃{x}∈{name e b (k - 1)}. {fmt e (b + 1) ψ})"
        else s!"(∃{x}. {fmt e (b + 1) φ})"
    | _ => s!"(∃{x}. {fmt e (b + 1) φ})"
  else if let some (φ, ψ) := asAnd φ then s!"({fmt e b φ} ∧ {fmt e b ψ})"
  else match φ with
  | .mem i j => s!"{name e b i} ∈ {name e b j}"
  | .eq i j => s!"{name e b i} = {name e b j}"
  | .bot => "⊥"
  | .imp φ .bot => s!"¬{fmt e b φ}"
  | .imp (.imp φ .bot) ψ =>
    if defined (.imp φ .bot) then s!"({fmt e b (.imp φ .bot)} → {fmt e b ψ})"
    else s!"({fmt e b φ} ∨ {fmt e b ψ})"
  | .imp φ ψ => s!"({fmt e b φ} → {fmt e b ψ})"
  | .all φ =>
    match asIff φ, φ with
    | some (.mem 0 k, ψ), _ =>
      -- `{z | ψ}`, unless `ψ` is atomic, as in extensionality
      if k ≠ 0 ∧ !atomic ψ then s!"{name e b (k - 1)} = \{{x} | {fmt e (b + 1) ψ}}"
      else s!"(∀{x}. {fmt e (b + 1) φ})"
    | _, .imp (.mem 0 k) ψ =>
      if k ≠ 0 then s!"(∀{x}∈{name e b (k - 1)}. {fmt e (b + 1) ψ})" else s!"(∀{x}. {fmt e (b + 1) φ})"
    | _, _ => s!"(∀{x}. {fmt e (b + 1) φ})"
end

def fml (φ : Fml) (e : Nat := 0) : String := fmt e 0 φ

/-! ### Proofs -/

def axName : Ax → Nat → String
  | .ext, _ => "Ext" | .pair, _ => "Pair" | .union, _ => "Union" | .power, _ => "Power"
  | .inf, _ => "Inf" | .found, _ => "Found" | .choice, _ => "Choice"
  | .sep φ, e => s!"Sep[{fmt e 1 φ}]" | .repl φ, e => s!"Repl[{fmt e 2 φ}]"

/-- `p` uses no hypothesis beyond the first `k`, and no axiom or lemma. -/
def logical (k : Nat) : Pf → Bool
  | .hyp i => i < k
  | .impI _ p | .raa _ p => logical (k + 1) p
  | .allI p | .allE _ p => logical k p
  | .impE p q | .eqE _ p q => logical k p && logical k q
  | .eqI _ => true
  | .ax .. | .use .. | .lem .. => false

structure St where
  line : Nat := 0
  out : Array String := #[]

abbrev M := StateM St

def emit (ind : Nat) (s just : String) : M Nat := do
  let st ← get
  let n := st.line + 1
  let pad := String.ofList (List.replicate (2 * ind) ' ')
  set { st with line := n, out := st.out.push s!"{n}\t{pad}{s}\t\t{just}" }
  pure n

def args (e : Nat) (l : List Nat) : String :=
  if l.isEmpty then "" else "(" ++ ", ".intercalate (l.map (name e 0)) ++ ")"

/-- Print `p` with lemmas `L`, hypotheses `Γ` at lines `hs`, `e` variables fixed, indent `ind`.
Returns the conclusion and its line. -/
def proof (expand : Bool) : Pf → Lib → List Fml → List Nat → Nat → Nat → M (Option (Fml × Nat))
  | p, L, Γ, hs, e, ind => do
    if !expand && logical 0 p then
      match infer L Γ p with
      | some φ => pure (some (φ, ← emit ind (fml φ e) s!"logic ({p.steps} step{if p.steps = 1 then "" else "s"})"))
      | none => pure none
    else match p with
    | .ax a l =>
      let φ := a.fml.put l
      pure (some (φ, ← emit ind (fml φ e) s!"{axName a e}{args e l}"))
    | .hyp i => pure (do pure ((← Γ[i]?), (← hs[i]?)))
    | .impI φ p => do
      let h ← emit (ind + 1) (fml φ e) "assume"
      let some (ψ, k) ← proof expand p L (φ :: Γ) (h :: hs) e (ind + 1) | pure none
      pure (some (.imp φ ψ, ← emit ind (fml (.imp φ ψ) e) s!"→I {h}–{k}"))
    | .impE p q => do
      let some (f, a) ← proof expand p L Γ hs e ind | pure none
      let some (_, c) ← proof expand q L Γ hs e ind | pure none
      match f with
      | .imp _ ψ => pure (some (ψ, ← emit ind (fml ψ e) s!"→E {a}, {c}"))
      | _ => pure none
    | .raa φ p => do
      let h ← emit (ind + 1) (fml (neg φ) e) "assume"
      let some (_, k) ← proof expand p L (neg φ :: Γ) (h :: hs) e (ind + 1) | pure none
      pure (some (φ, ← emit ind (fml φ e) s!"RAA {h}–{k}"))
    | .allI p => do
      let h ← emit (ind + 1) s!"fix {name (e + 1) 0 0}" ""
      let some (φ, _) ← proof expand p L (Γ.map (ren Nat.succ)) hs (e + 1) (ind + 1) | pure none
      pure (some (.all φ, ← emit ind (fml (.all φ) e) s!"∀I {h}"))
    | .allE j p => do
      let some (f, a) ← proof expand p L Γ hs e ind | pure none
      match f with
      | .all φ => pure (some (φ.inst j, ← emit ind (fml (φ.inst j) e) s!"∀E {a} [{name e 0 j}]"))
      | _ => pure none
    | .eqI i => pure (some (.eq i i, ← emit ind (fml (.eq i i) e) "=I"))
    | .eqE φ p q => do
      let some (f, a) ← proof expand p L Γ hs e ind | pure none
      let some (_, c) ← proof expand q L Γ hs e ind | pure none
      match f with
      | .eq _ j => pure (some (φ.inst j, ← emit ind (fml (φ.inst j) e) s!"=E {a}, {c}"))
      | _ => pure none
    | .use n l =>
      match L.lookup n with
      | some φ => pure (some (φ.put l, ← emit ind (fml (φ.put l) e) s!"{n}{args e l}"))
      | none => pure none
    | .lem n φ p q => do
      modify fun st => { st with out := st.out.push s!"\nlemma {n} : {fml φ}" }
      let _ ← proof expand p L [] [] 0 1
      modify fun st => { st with out := st.out.push "" }
      proof expand q ((n, φ) :: L) Γ hs e ind

/-- The printed proof. -/
def pf (p : Pf) (expand : Bool := false) : String :=
  let (_, st) := (proof expand p [] [] [] 0 0).run {}
  "\n".intercalate st.out.toList

/-- Steps of each lemma, and of the main proof. -/
def stepsByLemma : Pf → List (String × Nat)
  | .lem n _ p q => (n, p.steps) :: stepsByLemma q
  | p => [("main", p.steps)]

end TTinZFC.Print
