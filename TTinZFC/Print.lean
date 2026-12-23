import TTinZFC.Explicit
/-!
# Printing ZFC proofs

Formulas are printed with abbreviations: `x = ∅`, `x = {a, b}`, `x = ⟨a, b⟩`, `⟨a, b⟩ ∈ f`,
`f : d → X` (a function from `d` to `X`), `f fun on d` (a function on `d`), `GU(U)`, `x = {z | φ}`,
`∀z∈a`, `∃z∈a`, `∧`, `∨`, `↔`, `∃`, `¬`. An abbreviation is found by matching a template against
the formula, so it is printed only where it is exact.

Variables are `x0, x1, …`. A free variable keeps its number; a variable bound in a formula is
numbered after the variables in use, as the checker numbers the variable it fixes: so `∀I` on
`∀x3. φ` fixes `x3`.

Proofs are printed in Fitch style, one numbered line per step, with the lines they use. A cut and
a hypothesis take no line. Lemmas are printed once, before the main proof.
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

/-- The name of the variable `i` under `b` binders, the bound ones numbered from `e`. -/
def name (e b i : Nat) : String :=
  if i < b then s!"x{e + b - 1 - i}" else s!"x{i - b}"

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

/-- The first variable not in use in `Γ` and `φ`. -/
def base (Γ : List Fml) (φ : Fml) : Nat := Γ.foldr (fun ψ m => max ψ.bd m) φ.bd

/-- A formula in the context `Γ`. -/
def fml (Γ : List Fml) (φ : Fml) : String := fmt (base Γ φ) 0 φ

/-! ### Proofs -/

def axName (Γ : List Fml) : Ax → String
  | .ext => "Ext" | .pair => "Pair" | .union => "Union" | .power => "Power"
  | .inf => "Inf" | .found => "Found" | .choice => "Choice"
  | .sep φ => s!"Sep[{fmt (base Γ φ) 1 φ}]" | .repl φ => s!"Repl[{fmt (base Γ φ) 2 φ}]"

structure St where
  line : Nat := 0
  out : Array String := #[]
  /-- the lemmas, with their printed names -/
  lems : List ((String × Fml) × String) := []

abbrev M := StateM St

def emit (ind : Nat) (s just : String) : M Nat := do
  let st ← get
  let n := st.line + 1
  let pad := String.ofList (List.replicate (2 * ind) ' ')
  set { st with line := n, out := st.out.push s!"{n}\t{pad}{s}\t\t{just}" }
  pure n

def vars (l : List Nat) : String :=
  if l.isEmpty then "" else "(" ++ ", ".intercalate (l.map (s!"x{·}")) ++ ")"

/-- Print `p` with the hypotheses `Γ`, at the lines `hs`; return the conclusion and its line. -/
partial def proof : Pf → List Fml → List (Fml × Nat) → Nat → M (Option (Fml × Nat))
  | p, Γ, hs, ind => do
    let line (φ : Fml) (just : String) : M (Option (Fml × Nat)) := do
      pure (some (φ, ← emit ind (fml Γ φ) just))
    match p with
    | .ax a l => line (a.fml.put l) s!"{axName Γ a}{vars l}"
    | .hyp φ =>
      match hs.lookup φ with
      | some k => pure (some (φ, k))
      | none => line φ "hypothesis"
    | .impI φ p => do
      let h ← emit (ind + 1) (fml Γ φ) "assume"
      let some (ψ, k) ← proof p (φ :: Γ) ((φ, h) :: hs) (ind + 1) | pure none
      line (.imp φ ψ) s!"→I {h}–{k}"
    | .impE p q => do
      let some (f, a) ← proof p Γ hs ind | pure none
      let some (_, c) ← proof q Γ hs ind | pure none
      let .imp _ ψ := f | pure none
      line ψ s!"→E {a}, {c}"
    | .raa φ p => do
      let h ← emit (ind + 1) (fml Γ (neg φ)) "assume"
      let some (_, k) ← proof p (neg φ :: Γ) ((neg φ, h) :: hs) (ind + 1) | pure none
      line φ s!"RAA {h}–{k}"
    | .efq φ p => do
      let some (_, a) ← proof p Γ hs ind | pure none
      line φ s!"⊥E {a}"
    | .allI φ p => do
      let c := fresh Γ φ
      let h ← emit (ind + 1) s!"fix x{c}" ""
      let some (_, k) ← proof p Γ hs (ind + 1) | pure none
      line (.all φ) s!"∀I {h}–{k}"
    | .allE j p => do
      let some (.all φ, a) ← proof p Γ hs ind | pure none
      line (φ.inst j) s!"∀E {a} [x{j}]"
    | .eqI i => line (.eq i i) "=I"
    | .eqE φ p q => do
      let some (.eq _ j, a) ← proof p Γ hs ind | pure none
      let some (_, c) ← proof q Γ hs ind | pure none
      line (φ.inst j) s!"=E {a}, {c}"
    | .andI p q => do
      let some (φ, a) ← proof p Γ hs ind | pure none
      let some (ψ, c) ← proof q Γ hs ind | pure none
      line (.and φ ψ) s!"∧I {a}, {c}"
    | .andL p => do
      let some (χ, a) ← proof p Γ hs ind | pure none
      let some (φ, _) := asAnd χ | pure none
      line φ s!"∧E {a}"
    | .andR p => do
      let some (χ, a) ← proof p Γ hs ind | pure none
      let some (_, ψ) := asAnd χ | pure none
      line ψ s!"∧E {a}"
    | .orL ψ p => do
      let some (φ, a) ← proof p Γ hs ind | pure none
      line (.or φ ψ) s!"∨I {a}"
    | .orR φ p => do
      let some (ψ, a) ← proof p Γ hs ind | pure none
      line (.or φ ψ) s!"∨I {a}"
    | .orE p q r => do
      let some (χ, a) ← proof p Γ hs ind | pure none
      let some (φ, ψ) := asOr χ | pure none
      let h1 ← emit (ind + 1) (fml Γ φ) "case"
      let some (θ, k1) ← proof q (φ :: Γ) ((φ, h1) :: hs) (ind + 1) | pure none
      let h2 ← emit (ind + 1) (fml Γ ψ) "case"
      let some (_, k2) ← proof r (ψ :: Γ) ((ψ, h2) :: hs) (ind + 1) | pure none
      line θ s!"∨E {a}, {h1}–{k1}, {h2}–{k2}"
    | .iffI p q => do
      let some (.imp φ ψ, a) ← proof p Γ hs ind | pure none
      let some (_, c) ← proof q Γ hs ind | pure none
      line (.iff φ ψ) s!"↔I {a}, {c}"
    | .iffMp p q => do
      let some (χ, a) ← proof p Γ hs ind | pure none
      let some (_, c) ← proof q Γ hs ind | pure none
      let some (_, ψ) := asIff χ | pure none
      line ψ s!"↔E {a}, {c}"
    | .iffMpr p q => do
      let some (χ, a) ← proof p Γ hs ind | pure none
      let some (_, c) ← proof q Γ hs ind | pure none
      let some (φ, _) := asIff χ | pure none
      line φ s!"↔E {a}, {c}"
    | .exI φ j p => do
      let some (_, a) ← proof p Γ hs ind | pure none
      line (.ex φ) s!"∃I {a} [x{j}]"
    | .exE ψ p q => do
      let some (χ, a) ← proof p Γ hs ind | pure none
      let some φ := asEx χ | pure none
      let c := fresh (ψ :: Γ) φ
      let φc := φ.inst c
      let h ← emit (ind + 1) s!"fix x{c} with {fml Γ φc}" "assume"
      let some (_, k) ← proof q (φc :: Γ) ((φc, h) :: hs) (ind + 1) | pure none
      line ψ s!"∃E {a}, {h}–{k}"
    | .cut φ p q => do
      let some (_, a) ← proof p Γ hs ind | pure none
      proof q (φ :: Γ) ((φ, a) :: hs) ind
    | .wk Δ p => proof p Δ hs ind
    | .ren l k Δ p => do
      let some (φ, a) ← proof p Δ (Δ.filterMap fun ψ => (hs.lookup (ψ.at_ l k)).map (ψ, ·)) ind
        | pure none
      line (φ.at_ l k) s!"renaming {a}{vars l}"
    | .lem n φ _ => do
      let lems := (← get).lems
      line φ ((lems.lookup (n, φ)).getD n)

/-- Print a lemma. -/
def lemma (n : String) (φ : Fml) (p : Pf) : M Unit := do
  modify fun st => { st with out := st.out.push s!"\nlemma {n} : {fml [] φ}" }
  let _ ← proof p [] [] 1

/-- The printed proof, with its lemmas first. -/
def pf (p : Pf) : String :=
  let lems := (collect p #[]).toList
  -- a name used for several formulas gets a number
  let names := lems.foldl (fun acc (n, φ, _) =>
    let k := (acc.filter fun ((m, _), _) => m == n).length
    acc ++ [((n, φ), if k = 0 then n else s!"{n}#{k + 1}")]) []
  let m : M Unit := do
    modify fun st => { st with lems := names }
    for (n, φ, q) in lems do
      lemma ((names.lookup (n, φ)).getD n) φ q
    modify fun st => { st with out := st.out.push "\nproof" }
    let _ ← proof p [] [] 1
  "\n".intercalate (m.run {}).2.out.toList

/-- The steps of a proof, without those of the lemmas it uses. -/
def own : Pf → Nat
  | .impI _ p | .raa _ p | .efq _ p | .allI _ p | .allE _ p | .andL p | .andR p | .orL _ p
  | .orR _ p | .exI _ _ p | .wk _ p | .ren _ _ _ p => own p + 1
  | .impE p q | .eqE _ p q | .andI p q | .iffI p q | .iffMp p q | .iffMpr p q | .exE _ p q
  | .cut _ p q => own p + own q + 1
  | .orE p q r => own p + own q + own r + 1
  | .ax .. | .hyp _ | .eqI _ | .lem .. => 1

/-- Steps of each lemma, and of the main proof, each without the lemmas it uses. -/
def stepsByLemma (p : Pf) : List (String × Nat) :=
  ((collect p #[]).toList.map fun (n, _, q) => (n, own q)) ++ [("main", own p)]

end TTinZFC.Print
