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

/-- The variables of `φ` at which the `n` free variables of `t` are, if `φ` is an instance of `t`.
A variable of `t` that does not occur in `t` is `none`. -/
def matchT (t : Fml) (n : Nat) (φ : Fml) : Option (List (Option Nat)) :=
  (unify t φ 0 (Array.replicate n none)).map (·.toList)

/-- How a template is printed, given the names of its variables. -/
inductive Shape where
  /-- a proposition -/
  | prop (f : List String → String)
  /-- `x = T`: the template defines its variable `v` as the term `T` -/
  | defn (v : Nat) (f : List String → String)

/-- A template: a formula with `n` free variables, and how it is printed. -/
structure Tmpl where
  t : Fml
  n : Nat
  shape : Shape

/-- Templates with a fixed meaning. -/
def templates : List Tmpl :=
  [ ⟨fGU, 1, .prop fun v => s!"GU({v[0]!})"⟩,
    ⟨GUf.ap [0], 1, .prop fun v => s!"GU({v[0]!})"⟩,
    ⟨fEmp, 1, .defn 0 fun _ => "∅"⟩,
    ⟨Lib.Emp.ap [0], 1, .defn 0 fun _ => "∅"⟩,
    ⟨tr .star, 1, .defn 0 fun _ => "∅"⟩,
    ⟨Lib.One.ap [0], 1, .defn 0 fun _ => "{∅}"⟩,
    ⟨fUp, 3, .defn 0 fun v => s!"\{{v[1]!}, {v[2]!}}"⟩,
    ⟨Lib.Up.ap [0, 1, 2], 3, .defn 0 fun v => s!"\{{v[1]!}, {v[2]!}}"⟩,
    ⟨fPair, 3, .defn 0 fun v => s!"⟨{v[1]!}, {v[2]!}⟩"⟩,
    ⟨Lib.Pair.ap [0, 1, 2], 3, .defn 0 fun v => s!"⟨{v[1]!}, {v[2]!}⟩"⟩,
    ⟨Lib.Fst.ap [0, 1], 2, .defn 1 fun v => s!"π₁({v[0]!})"⟩,
    ⟨Lib.Snd.ap [0, 1], 2, .defn 1 fun v => s!"π₂({v[0]!})"⟩,
    ⟨fInG 0 1 2, 3, .prop fun v => s!"⟨{v[1]!}, {v[2]!}⟩ ∈ {v[0]!}"⟩,
    ⟨Lib.Ap.ap [0, 1, 2], 3, .prop fun v => s!"⟨{v[1]!}, {v[2]!}⟩ ∈ {v[0]!}"⟩,
    ⟨fFn, 3, .prop fun v => s!"{v[0]!} : {v[1]!} → {v[2]!}"⟩,
    ⟨fFun, 2, .prop fun v => s!"{v[0]!} fun on {v[1]!}"⟩,
    ⟨Lib.Fn.ap [0, 1], 2, .prop fun v => s!"{v[0]!} fun on {v[1]!}"⟩,
    ⟨fSuc, 2, .defn 0 fun v => s!"{v[1]!} ∪ \{{v[1]!}}"⟩ ]

/-! ### Formulas -/

/-- The free occurrences of the variable `k` in `φ`. -/
def occ : Fml → Nat → Nat
  | .mem i j, k => (if i = k then 1 else 0) + (if j = k then 1 else 0)
  | .eq i j, k => (if i = k then 1 else 0) + (if j = k then 1 else 0)
  | .bot, _ => 0
  | .imp φ ψ, k => occ φ k + occ ψ k
  | .all φ, k => occ φ (k + 1)

/-- The context of printing: templates of the caller, tried first, the first number of a bound
variable, and the names of the bound variables, the innermost first. A bound variable is named
by a term when it is eliminated by `let`. -/
structure Cx where
  extra : List Tmpl := []
  e : Nat := 0
  env : List String := []

def Cx.name (c : Cx) (i : Nat) : String := (c.env[i]?).getD s!"x{i - c.env.length}"
def Cx.fresh (c : Cx) : String := s!"x{c.e + c.env.length}"
def Cx.bind (c : Cx) : Cx := { c with env := c.fresh :: c.env }
def Cx.push (c : Cx) (s : String) : Cx := { c with env := s :: c.env }

/-- `φ` is printed with a connective of its own, though it is a negation. -/
def defined (φ : Fml) : Bool := (asAnd φ).isSome || (asEx φ).isSome
def atomic : Fml → Bool
  | .mem .. | .eq .. | .bot => true
  | _ => false

/-- A name that no formula prints, for the variable `0` of `c.push`: one for each depth, so that
the checks of nested `let`s do not see each other's marks. -/
def Cx.mark (c : Cx) : String := s!"⁂{c.env.length}⁂"

/-- `D ∧ ∀x'. D[x'] → x' = x`, with `x` the variable `0`: `D` holds of `x` only. -/
def asUniq (φ : Fml) : Option Fml := do
  let (d, u) ← asAnd φ
  match u with
  | .all (.imp d' (.eq 0 1)) => if d' = d.ren (Fml.up Nat.succ) then some d else none
  | _ => none

mutual
/-- Formulas, with abbreviations. Display code: `partial`, since the fallbacks rebuild formulas. -/
partial def fmt (c : Cx) (φ : Fml) : String :=
  match (c.extra ++ templates).findSome? fun tm => (matchT tm.t tm.n φ).map fun l =>
      let v := l.map fun o => (o.map c.name).getD "_"
      match tm.shape with
      | .prop f => f v
      | .defn k f => s!"{v[k]!} = {f v}" with
  | some s => s
  | none => fmtGo c φ

/-- `D` defines the variable `0` of `c'` as a term `T` not containing it: `T`. -/
partial def asDef (c : Cx) (d : Fml) : Option String :=
  let s := fmt (c.push c.mark) d
  let pre := c.mark ++ " = "
  if s.startsWith pre then
    let t := String.ofList (s.toList.drop pre.length)
    if (t.splitOn c.mark).length = 1 then some t else none
  else none

/-- `y ∈ T`, with `y` the variable `0`, printed through `let`s: `T`. -/
partial def asMem (c : Cx) (φ : Fml) : Option String :=
  let s := fmt (c.push c.mark) φ
  let pre := c.mark ++ " ∈ "
  if s.startsWith pre then
    let t := String.ofList (s.toList.drop pre.length)
    if (t.splitOn c.mark).length = 1 then some t else none
  else none

/-- The set of functions `g` on `a` with `g(z) ∈ T(z)`: `∀g. g ∈ y ↔ g fun on a ∧ ∀z∈a. ∀b.
⟨z, b⟩ ∈ g → b ∈ T(z)`, printed `y = Π(z∈a). T(z)`. -/
partial def asPi (c : Cx) (φ : Fml) : Option String := do
  let .all ψ := φ | none
  let (.mem 0 k, χ) ← asIff ψ | none
  if k = 0 then none
  let (f1, f2) ← asAnd χ
  let [some 0, some ka] ← matchT (Lib.Fn.ap [0, 1]) 2 f1 | none
  let .all (.imp (.mem 0 ka') (.all (.imp ap θ))) := f2 | none
  if ka' ≠ ka + 1 then none
  let [some 2, some 1, some 0] ← matchT (Lib.Ap.ap [0, 1, 2]) 3 ap | none
  let cg := c.bind
  let cz := cg.bind
  let t ← asMem cz θ
  some s!"{c.name (k - 1)} = Π({cz.name 0}∈{cg.name ka}). {t}"

partial def fmtGo (c : Cx) (φ : Fml) : String :=
  let c1 := c.bind
  let x := c1.name 0
  if let some (φ, ψ) := asIff φ then s!"({fmt c φ} ↔ {fmt c ψ})"
  else if let some d := asUniq φ then s!"{fmt c d} uniquely"
  else if let some φ := asEx φ then
    match asUniq φ, asAnd φ with
    | some d, _ => s!"(∃!{x}. {fmt c1 d})"
    | _, some (.mem 0 k, ψ) => if k ≠ 0 then s!"(∃{x}∈{c.name (k - 1)}. {fmt c1 ψ})"
        else s!"(∃{x}. {fmt c1 φ})"
    | _, some (d, ψ) =>
      -- `let`: `∃x. x = T ∧ ψ(x)`, with `x` printed once in `ψ`, is `ψ(T)`
      match (if ((fmt (c.push c.mark) ψ).splitOn c.mark).length = 2 then asDef c d else none) with
      | some t => fmt (c.push t) ψ
      | none => s!"(∃{x}. {fmt c1 φ})"
    | _, _ => s!"(∃{x}. {fmt c1 φ})"
  else if let some (φ, ψ) := asAnd φ then s!"({fmt c φ} ∧ {fmt c ψ})"
  else match φ with
  | .mem i j => s!"{c.name i} ∈ {c.name j}"
  | .eq i j => s!"{c.name i} = {c.name j}"
  | .bot => "⊥"
  | .imp φ .bot => s!"¬{fmt c φ}"
  | .imp (.imp φ .bot) ψ =>
    if defined (.imp φ .bot) then s!"({fmt c (.imp φ .bot)} → {fmt c ψ})"
    else s!"({fmt c φ} ∨ {fmt c ψ})"
  | .imp φ ψ => s!"({fmt c φ} → {fmt c ψ})"
  | .all φ' =>
    match asPi c φ with
    | some s => s
    | none =>
    match asIff φ', φ' with
    | some (.mem 0 k, ψ), _ =>
      -- `{z | ψ}`, unless `ψ` is atomic, as in extensionality
      if k ≠ 0 ∧ !atomic ψ then s!"{c.name (k - 1)} = \{{x} | {fmt c1 ψ}}"
      else s!"(∀{x}. {fmt c1 φ'})"
    | _, .imp (.mem 0 k) ψ =>
      if k ≠ 0 then s!"(∀{x}∈{c.name (k - 1)}. {fmt c1 ψ})" else s!"(∀{x}. {fmt c1 φ'})"
    | _, _ => s!"(∀{x}. {fmt c1 φ'})"
end

/-- The first variable not in use in `Γ` and `φ`. -/
def base (Γ : List Fml) (φ : Fml) : Nat := Γ.foldr (fun ψ m => max ψ.bd m) φ.bd

/-- A formula in the context `Γ`, with the templates `ex`. -/
def fml (ex : List Tmpl) (Γ : List Fml) (φ : Fml) : String := fmt { extra := ex, e := base Γ φ } φ

/-! ### Proofs -/

def axName (ex : List Tmpl) (Γ : List Fml) : Ax → String
  | .ext => "Ext" | .pair => "Pair" | .union => "Union" | .power => "Power"
  | .inf => "Inf" | .found => "Found" | .choice => "Choice"
  | .sep φ => s!"Sep[{fmt { extra := ex, e := base Γ φ, env := ["z"] } φ}]"
  | .repl φ => s!"Repl[{fmt { extra := ex, e := base Γ φ, env := ["y", "x"] } φ}]"

structure St where
  /-- templates of the caller -/
  extra : List Tmpl := []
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
    let ex := (← get).extra
    let fml := fml ex
    let line (φ : Fml) (just : String) : M (Option (Fml × Nat)) := do
      pure (some (φ, ← emit ind (fml Γ φ) just))
    match p with
    | .ax a l => line (a.fml.put l) s!"{axName ex Γ a}{vars l}"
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
  modify fun st => { st with out := st.out.push s!"\nlemma {n} : {fml st.extra [] φ}" }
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

/-- The printed name of each lemma; a name used for several formulas gets a number. -/
def lemmaNames (l : List (String × Fml)) : List ((String × Fml) × String) :=
  l.foldl (fun acc (n, φ) =>
    let k := (acc.filter fun ((m, _), _) => m == n).length
    acc ++ [((n, φ), if k = 0 then n else s!"{n}#{k + 1}")]) []

/-- The lemmas a proof uses itself, not those inside other lemmas, with their proofs. -/
def topLemmas : Pf → Array (String × Fml × Pf) → Array (String × Fml × Pf)
  | .lem n φ q, acc => if acc.any (fun (m, ψ, _) => m == n && ψ == φ) then acc else acc.push (n, φ, q)
  | .impI _ p, acc | .raa _ p, acc | .efq _ p, acc | .allI _ p, acc | .allE _ p, acc
  | .andL p, acc | .andR p, acc | .orL _ p, acc | .orR _ p, acc | .exI _ _ p, acc
  | .wk _ p, acc | .ren _ _ _ p, acc => topLemmas p acc
  | .impE p q, acc | .eqE _ p q, acc | .andI p q, acc | .iffI p q, acc | .iffMp p q, acc
  | .iffMpr p q, acc | .exE _ p q, acc | .cut _ p q, acc => topLemmas q (topLemmas p acc)
  | .orE p q r, acc => topLemmas r (topLemmas q (topLemmas p acc))
  | .ax .., acc | .hyp _, acc | .eqI _, acc => acc

/-- The main proof of `p`: the proof of `p`, if `p` is a lemma. -/
def mainOf : Pf → Pf
  | .lem _ _ q => q
  | p => p

/-- **A summary of a proof**: the abbreviations `ex` with their meaning, the lemmas that the main
proof uses, by name and statement only, and the main proof. -/
def summary (ex : List Tmpl) (p : Pf) : String :=
  let main := mainOf p
  let top := (topLemmas main #[]).toList
  let names := lemmaNames (top.map fun (n, φ, _) => (n, φ))
  let uses (q : Pf) : String :=
    match (topLemmas q #[]).toList.map (·.1) |>.eraseDups with
    | [] => ""
    | l => s!"    (uses {", ".intercalate l})"
  let legend := ex.map fun tm =>
    let others := ex.filter fun t' => !(t'.t == tm.t)
    let c : Cx := { env := (List.range tm.n).map fun i => s!"v{i}" }
    s!"  {fmt { c with extra := ex } tm.t}  :≡  {fmt { c with extra := others } tm.t}"
  let m : M Unit := do
    modify fun st => { st with extra := ex, lems := names }
    modify fun st => { st with out := st.out.push "abbreviations" ++ legend.toArray }
    modify fun st => { st with out := st.out.push "\nlemmas" }
    for (((_, φ), k), (_, _, q)) in names.zip top do
      modify fun st => { st with out := st.out.push s!"  {k} : {fml ex [] φ}{uses q}" }
    modify fun st => { st with out := st.out.push "\nproof" }
    let _ ← proof main [] [] 1
  "\n".intercalate (m.run {}).2.out.toList

/-- The full proof, with every lemma and its proof, and the abbreviations `ex`. -/
def full (ex : List Tmpl) (p : Pf) : String :=
  let lems := (collect p #[]).toList
  let names := lemmaNames (lems.map fun (n, φ, _) => (n, φ))
  let m : M Unit := do
    modify fun st => { st with extra := ex, lems := names }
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
