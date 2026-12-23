import TTinZFC.Proof
import TTinZFC.SimpAttr
/-!
# Checked proofs

`Thm Γ φ` is a proof term together with the fact that it proves `φ` from the hypotheses `Γ`. Every
construction of a proof produces a `Thm`; its proof term is data, and the correctness proof is
erased.

Formulas in proofs are written with names (`fml%`), and kept in a normal form, which the simp set
`zsimp` computes:
* a variable named `a` under `k` binders of the formula is `a + k`; a bound variable is a numeral;
* `∧, ∨, ↔, ∃` are kept as such, and so is a formula with parameters, `X⟨a, b⟩` (`F.ap`).
Equalities between formulas are proved by `zsimp`, never by evaluation in the kernel.
-/

namespace TTinZFC
open Fml

/-! ### Formulas with parameters -/

/-- A formula whose free variables are among `0, …, n-1`. -/
structure F (n : Nat) where
  fml : Fml
  bd : fml.bd ≤ n

/-- `X⟨a₀, …⟩`: the variables `0, 1, …` of `X` at `a₀, …`. -/
def F.ap {n : Nat} (X : F n) (l : List Nat) : Fml := X.fml.ren fun i => l.getD i 0

theorem bd_ren_le (φ : Fml) (r : Nat → Nat) (m : Nat) (h : ∀ i, i < φ.bd → r i < m) :
    (φ.ren r).bd ≤ m := by
  induction φ generalizing r m with
  | mem i j => simp only [bd, ren] at h ⊢; have := h i (by omega); have := h j (by omega); omega
  | eq i j => simp only [bd, ren] at h ⊢; have := h i (by omega); have := h j (by omega); omega
  | bot => simp [ren, bd]
  | imp φ ψ h1 h2 =>
    simp only [bd, ren] at h ⊢
    have := h1 r m fun i hi => h i (by omega)
    have := h2 r m fun i hi => h i (by omega)
    omega
  | all φ ih =>
    simp only [bd, ren] at h ⊢
    have := ih (up r) (m + 1) fun i hi => by
      cases i with
      | zero => simp [up, cons]
      | succ i => simp only [up, cons]; have := h i (by omega); omega
    omega

theorem F.bd_ap {n : Nat} (X : F n) (l : List Nat) (m : Nat) (hl : n ≤ l.length)
    (h : ∀ a ∈ l, a < m) : (X.ap l).bd ≤ m :=
  bd_ren_le _ _ _ fun i hi => by
    have := X.bd
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact h _ (List.getElem_mem _)

theorem pl_getElem (k : Nat) : ∀ (l : List Nat) (i : Nat) (h : i < l.length), pl l k i = l[i]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => pl_getElem k l i (by simp at h; omega)

/-- A formula with parameters is a schema instance; for unfolding a defined formula. -/
theorem F.ap_def {n : Nat} (X : F n) (l : List Nat) (h : n ≤ l.length) :
    X.ap l = X.fml.at_ l 0 := by
  have := X.bd
  unfold F.ap Fml.at_; apply ren_congr; intro i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    pl_getElem 0 l i (by omega)]

/-! ### The normal form -/

namespace Fml
@[zsimp] theorem ren_and (r) (φ ψ : Fml) : (and φ ψ).ren r = and (φ.ren r) (ψ.ren r) := rfl
@[zsimp] theorem ren_or (r) (φ ψ : Fml) : (or φ ψ).ren r = or (φ.ren r) (ψ.ren r) := rfl
@[zsimp] theorem ren_iff (r) (φ ψ : Fml) : (iff φ ψ).ren r = iff (φ.ren r) (ψ.ren r) := rfl
@[zsimp] theorem ren_ex (r) (φ : Fml) : (ex φ).ren r = ex (φ.ren (up r)) := rfl
@[zsimp] theorem ren_mem (r) (i j : Nat) : (mem i j).ren r = mem (r i) (r j) := rfl
@[zsimp] theorem ren_eq (r) (i j : Nat) : (eq i j).ren r = eq (r i) (r j) := rfl
@[zsimp] theorem ren_bot (r) : bot.ren r = bot := rfl
@[zsimp] theorem ren_imp (r) (φ ψ : Fml) : (imp φ ψ).ren r = imp (φ.ren r) (ψ.ren r) := rfl
@[zsimp] theorem ren_all (r) (φ : Fml) : (all φ).ren r = all (φ.ren (up r)) := rfl
@[zsimp] theorem up_zero (r) : up r 0 = 0 := rfl
@[zsimp] theorem up_succ (r n) : up r (n + 1) = r n + 1 := rfl
@[zsimp] theorem put_cons (i : Nat) (l : List Nat) (φ : Fml) :
    put (i :: l) φ = φ.ren (pl (i :: l) 0) := rfl
@[zsimp] theorem put_nil (φ : Fml) : put [] φ = φ := rfl
end Fml

attribute [zsimp] Ax.fml cons_zero cons_succ id_eq Nat.add_assoc Nat.add_zero Nat.zero_add

@[zsimp] theorem pl_nil (k n : Nat) : pl [] k n = n + k := rfl
@[zsimp] theorem pl_cons_zero (i : Nat) (l : List Nat) (k : Nat) : pl (i :: l) k 0 = i := rfl
@[zsimp] theorem pl_cons_succ (i : Nat) (l : List Nat) (k n : Nat) :
    pl (i :: l) k (n + 1) = pl l k n := rfl

/-- `l` has at least `n` elements; with rules for simp that do not compute with numerals. -/
def Long (n : Nat) (l : List Nat) : Prop := n ≤ l.length
@[zsimp] theorem long_zero (l : List Nat) : Long 0 l := Nat.zero_le _
@[zsimp] theorem long_cons (n i : Nat) (l : List Nat) : Long (n + 1) (i :: l) ↔ Long n l := by
  simp [Long]

/-- Renaming a formula with parameters renames its arguments. -/
@[zsimp] theorem F.ren_ap {n : Nat} (X : F n) (l : List Nat) (r : Nat → Nat) (h : Long n l) :
    (X.ap l).ren r = X.ap (l.map r) := by
  have := X.bd; unfold Long at h
  unfold F.ap; rw [ren_ren]; apply ren_congr; intro i hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by omega)]; rfl

/-- `r` shifts every variable from `k` on uniformly: it moves the names under `k` binders. -/
def Shift (r : Nat → Nat) (k : Nat) : Prop := ∀ n, r (n + k) = n + r k

-- Stated as equivalences, so that simp proves a side condition `Shift r k` by rewriting, in one
-- discharge.
@[zsimp] theorem shift_pl_nil (j k : Nat) : Shift (pl [] j) k := fun n => by simp only [pl]; omega
@[zsimp] theorem shift_pl_cons (i : Nat) (l : List Nat) (j k : Nat) :
    Shift (pl (i :: l) j) (k + 1) ↔ Shift (pl l j) k := by
  simp only [Shift, ← Nat.add_assoc]; exact Iff.rfl
@[zsimp] theorem shift_up (r : Nat → Nat) (k : Nat) : Shift (up r) (k + 1) ↔ Shift r k := by
  simp only [Shift, ← Nat.add_assoc]
  exact ⟨fun h n => by have := h n; simp only [up_succ] at this; omega,
    fun h n => by simp only [up_succ]; rw [h n]; omega⟩
@[zsimp] theorem shift_cons (j : Nat) (r : Nat → Nat) (k : Nat) :
    Shift (cons j r) (k + 1) ↔ Shift r k := by
  simp only [Shift, ← Nat.add_assoc]; exact Iff.rfl
@[zsimp] theorem shift_id (k : Nat) : Shift id k := fun _ => rfl
@[zsimp] theorem shift_succ (k : Nat) : Shift Nat.succ k := fun n => by simp; omega

theorem pl_shift (l : List Nat) (k : Nat) (r : Nat → Nat) (h : Shift r k) :
    ∀ n, r (pl l k n) = pl (l.map r) (r k) n := by
  induction l with
  | nil => intro n; simp only [pl, List.map_nil]; rw [h]
  | cons i l ih => intro n; cases n with
    | zero => rfl
    | succ n => exact ih n

/-- Renaming a formula given by a term (a schema) renames its arguments. Its other variables are
names, shifted by `k`, the binders above it; the renaming must shift them too. -/
@[zsimp] theorem ren_at (φ : Fml) (l : List Nat) (k : Nat) (r : Nat → Nat) (h : Shift r k) :
    (φ.at_ l k).ren r = φ.at_ (l.map r) (r k) := by
  rw [Fml.at_, ren_ren]; exact congrArg (ren · φ) (funext (pl_shift l k r h))

attribute [zsimp] List.map_cons List.map_nil List.length_cons List.length_nil
  eq_self_iff_true implies_true forall_const Nat.succ_eq_add_one

/-! ### Notation: formulas with names

`fml% φ` is the formula `φ`, written with names: `∀ x, φ`, `∃ x, φ`, `∀ x ∈ a, φ`, `∃ x ∈ a, φ`,
`∃! x, φ`, `→ ∧ ∨ ↔ ¬ ⊥`, `a ∈ b`, `a = b`, `X⟨a, b⟩` for `X : F n`, `{φ}⟨a, b⟩` for a formula
`φ` given as a term, whose variables `0, 1` are put at `a, b` and whose other variables are names
(`Fml.at_`), and `{φ}` for a formula given as a term. A name bound in the formula becomes a de
Bruijn index; any other name is a variable, and is shifted under the binders. `fml%[x, y] φ` binds
`x` and `y` as the variables `0` and `1`, and shifts the names by `2`. `∃! x, φ` is
`∃x. φ ∧ ∀x'. φ[x'] → x' = x`. -/

declare_syntax_cat zf
syntax:max ident : zf
syntax:max num : zf
syntax:max "(" zf ")" : zf
syntax:max "⊥" : zf
syntax:50 zf:51 " ∈ " zf:51 : zf
syntax:50 zf:51 " ∉ " zf:51 : zf
syntax:50 zf:51 " = " zf:51 : zf
syntax:max "¬" zf:40 : zf
syntax:35 zf:36 " ∧ " zf:35 : zf
syntax:30 zf:31 " ∨ " zf:30 : zf
syntax:25 zf:26 " → " zf:25 : zf
syntax:20 zf:21 " ↔ " zf:21 : zf
syntax:lead "∀ " ident ", " zf:0 : zf
syntax:lead "∃ " ident ", " zf:0 : zf
syntax:lead "∃! " ident ", " zf:0 : zf
syntax:lead "∀ " ident " ∈ " zf:51 ", " zf:0 : zf
syntax:lead "∃ " ident " ∈ " zf:51 ", " zf:0 : zf
syntax:max ident noWs "⟨" zf,* "⟩" : zf
syntax:max "{" term "}" : zf
syntax:max "{" term "}" noWs "⟨" zf,* "⟩" : zf
syntax "fml% " zf : term
syntax "fml%[" ident,* "] " zf : term

open Lean in
/-- The variable named `x` under the bound names `bs`. -/
partial def zvar (bs : List Name) (x : TSyntax `zf) : MacroM Term := do
  match x with
  | `(zf| $i:ident) =>
    match bs.idxOf? i.getId with
    | some k => pure (Syntax.mkNumLit (toString k))
    | none => if bs.length = 0 then pure i else `($i + $(Syntax.mkNumLit (toString bs.length)))
  | `(zf| $n:num) => pure (Syntax.mkNumLit (toString (n.getNat + bs.length)))
  | `(zf| ($x)) => zvar bs x
  | _ => Macro.throwError "variable expected"

open Lean in
partial def zfml (bs : List Name) (s : TSyntax `zf) : MacroM Term := do
  match s with
  | `(zf| ($x)) => zfml bs x
  | `(zf| ⊥) => `(Fml.bot)
  | `(zf| $a ∈ $b) => `(Fml.mem $(← zvar bs a) $(← zvar bs b))
  | `(zf| $a ∉ $b) => `(Fml.imp (Fml.mem $(← zvar bs a) $(← zvar bs b)) Fml.bot)
  | `(zf| $a = $b) => `(Fml.eq $(← zvar bs a) $(← zvar bs b))
  | `(zf| ¬ $p) => `(Fml.imp $(← zfml bs p) Fml.bot)
  | `(zf| $p ∧ $q) => `(Fml.and $(← zfml bs p) $(← zfml bs q))
  | `(zf| $p ∨ $q) => `(Fml.or $(← zfml bs p) $(← zfml bs q))
  | `(zf| $p → $q) => `(Fml.imp $(← zfml bs p) $(← zfml bs q))
  | `(zf| $p ↔ $q) => `(Fml.iff $(← zfml bs p) $(← zfml bs q))
  | `(zf| ∀ $x, $p) => `(Fml.all $(← zfml (x.getId :: bs) p))
  | `(zf| ∃ $x, $p) => `(Fml.ex $(← zfml (x.getId :: bs) p))
  | `(zf| ∃! $x, $p) =>
    `(Fml.ex (Fml.and $(← zfml (x.getId :: bs) p)
      (Fml.all (Fml.imp $(← zfml (x.getId :: Name.anonymous :: bs) p) (Fml.eq 0 1)))))
  | `(zf| ∀ $x ∈ $a, $p) =>
    `(Fml.all (Fml.imp (Fml.mem 0 $(← zvar (x.getId :: bs) a)) $(← zfml (x.getId :: bs) p)))
  | `(zf| ∃ $x ∈ $a, $p) =>
    `(Fml.ex (Fml.and (Fml.mem 0 $(← zvar (x.getId :: bs) a)) $(← zfml (x.getId :: bs) p)))
  | `(zf| $X:ident⟨$xs,*⟩) => do
    let vs ← xs.getElems.mapM (zvar bs)
    `(F.ap $X [$vs,*])
  | `(zf| {$φ}⟨$xs,*⟩) => do
    let vs ← xs.getElems.mapM (zvar bs)
    `(Fml.at_ $φ [$vs,*] $(Syntax.mkNumLit (toString bs.length)))
  | `(zf| {$t}) => pure t
  | _ => Macro.throwError "formula expected"

macro_rules
  | `(fml% $s) => zfml [] s
  | `(fml%[$xs,*] $s) => zfml (xs.getElems.map (·.getId)).toList s

/-! ### Checked proofs -/

/-- Forcing a thunk made from `f` gives `f ()`. -/
@[simp] theorem thunk_get_mk {α : Type} (f : Unit → α) : (Thunk.mk f).get = f () := rfl

/-- A proof of `φ` from `Γ`. It checks whatever lemmas are taken as already checked. The proof
term is lazy (`Thunk`): it is computed when it is first needed, and only once. `Thm` is a subtype
and not a structure with the parameters `Γ, φ`: a constructor takes its parameters as data, so
the compiled code would compute the statement `φ` of every proof, even of those never used. In a
subtype, `φ` only occurs in the proposition, which is erased. Proofs are made with `Subtype.mk`. -/
def Thm (Γ : List Fml) (φ : Fml) : Type := {lz : Thunk Pf // ∀ V, inferL V Γ lz.get = some φ}

/-- The lazy proof term. -/
abbrev Thm.lz {Γ : List Fml} {φ : Fml} (t : Thm Γ φ) : Thunk Pf := Subtype.val t
/-- The proof term checks. -/
theorem Thm.ok {Γ : List Fml} {φ : Fml} (t : Thm Γ φ) : ∀ V, inferL V Γ t.lz.get = some φ :=
  Subtype.property t
/-- The proof term. -/
abbrev Thm.pf {Γ : List Fml} {φ : Fml} (t : Thm Γ φ) : Pf := t.lz.get

/-- A hypothesis, by name: a token for a formula in the context. -/
def Hyp (_ : Fml) : Prop := True

namespace Thm
variable {Γ Δ : List Fml} {φ ψ χ : Fml}

def ax (a : Ax) (l : List Nat) : Thm Γ (a.fml.put l) :=
  Subtype.mk (.mk fun _ => .ax a l) fun _ => rfl
def hyp (h : φ ∈ Γ) : Thm Γ φ := Subtype.mk (.mk fun _ => .hyp φ) fun _ => by simp [inferL, h]
def impI (p : Thm (φ :: Γ) ψ) : Thm Γ (.imp φ ψ) :=
  Subtype.mk (.mk fun _ => .impI φ p.pf) fun V => by simp [inferL, p.ok V]
def impE (p : Thm Γ (.imp φ ψ)) (q : Thm Γ φ) : Thm Γ ψ :=
  Subtype.mk (.mk fun _ => .impE p.pf q.pf) fun V => by simp [inferL, p.ok V, q.ok V]
def raa (p : Thm (neg φ :: Γ) .bot) : Thm Γ φ :=
  Subtype.mk (.mk fun _ => .raa φ p.pf) fun V => by simp [inferL, p.ok V]
def efq (p : Thm Γ .bot) : Thm Γ φ :=
  Subtype.mk (.mk fun _ => .efq φ p.pf) fun V => by simp [inferL, p.ok V]
/-- `∀I`: the body is proved for the fresh variable. -/
def allI (k : (x : Nat) → Thm Γ (φ.inst x)) : Thm Γ (.all φ) :=
  Subtype.mk (.mk fun _ => .allI φ (k (fresh Γ φ)).pf)
    fun V => by simp only [inferL, thunk_get_mk, (k _).ok V, ite_true]
def allE (j : Nat) (p : Thm Γ (.all φ)) : Thm Γ (φ.inst j) :=
  Subtype.mk (.mk fun _ => .allE j p.pf) fun V => by simp [inferL, p.ok V]
def eqI (i : Nat) : Thm Γ (.eq i i) := Subtype.mk (.mk fun _ => .eqI i) fun _ => rfl
def eqE {i j : Nat} (φ : Fml) (p : Thm Γ (.eq i j)) (q : Thm Γ (φ.inst i)) : Thm Γ (φ.inst j) :=
  Subtype.mk (.mk fun _ => .eqE φ p.pf q.pf) fun V => by simp [inferL, p.ok V, q.ok V]
def andI (p : Thm Γ φ) (q : Thm Γ ψ) : Thm Γ (.and φ ψ) :=
  Subtype.mk (.mk fun _ => .andI p.pf q.pf) fun V => by simp [inferL, p.ok V, q.ok V]
def andL (p : Thm Γ (.and φ ψ)) : Thm Γ φ :=
  Subtype.mk (.mk fun _ => .andL p.pf) fun V => by simp [inferL, p.ok V]
def andR (p : Thm Γ (.and φ ψ)) : Thm Γ ψ :=
  Subtype.mk (.mk fun _ => .andR p.pf) fun V => by simp [inferL, p.ok V]
def orL (p : Thm Γ φ) : Thm Γ (.or φ ψ) :=
  Subtype.mk (.mk fun _ => .orL ψ p.pf) fun V => by simp [inferL, p.ok V]
def orR (p : Thm Γ ψ) : Thm Γ (.or φ ψ) :=
  Subtype.mk (.mk fun _ => .orR φ p.pf) fun V => by simp [inferL, p.ok V]
def orE (p : Thm Γ (.or φ ψ)) (q : Thm (φ :: Γ) χ) (r : Thm (ψ :: Γ) χ) : Thm Γ χ :=
  Subtype.mk (.mk fun _ => .orE p.pf q.pf r.pf) fun V => by simp [inferL, p.ok V, q.ok V, r.ok V]
def iffI (p : Thm Γ (.imp φ ψ)) (q : Thm Γ (.imp ψ φ)) : Thm Γ (.iff φ ψ) :=
  Subtype.mk (.mk fun _ => .iffI p.pf q.pf) fun V => by simp [inferL, p.ok V, q.ok V]
def iffMp (p : Thm Γ (.iff φ ψ)) (q : Thm Γ φ) : Thm Γ ψ :=
  Subtype.mk (.mk fun _ => .iffMp p.pf q.pf) fun V => by simp [inferL, p.ok V, q.ok V]
def iffMpr (p : Thm Γ (.iff φ ψ)) (q : Thm Γ ψ) : Thm Γ φ :=
  Subtype.mk (.mk fun _ => .iffMpr p.pf q.pf) fun V => by simp [inferL, p.ok V, q.ok V]
def exI (j : Nat) (p : Thm Γ (φ.inst j)) : Thm Γ (.ex φ) :=
  Subtype.mk (.mk fun _ => .exI φ j p.pf) fun V => by simp [inferL, p.ok V]
/-- `∃E`: the conclusion is proved for the fresh variable. -/
def exE (p : Thm Γ (.ex φ)) (k : (x : Nat) → Thm (φ.inst x :: Γ) ψ) : Thm Γ ψ :=
  Subtype.mk (.mk fun _ => .exE ψ p.pf (k (fresh (ψ :: Γ) φ)).pf)
    fun V => by simp [inferL, p.ok V, (k _).ok V]
def cut (p : Thm Γ φ) (q : Thm (φ :: Γ) ψ) : Thm Γ ψ :=
  Subtype.mk (.mk fun _ => .cut φ p.pf q.pf) fun V => by simp [inferL, p.ok V, q.ok V]
def wk (h : ∀ ψ ∈ Δ, ψ ∈ Γ) (p : Thm Δ φ) : Thm Γ φ :=
  Subtype.mk (.mk fun _ => .wk Δ p.pf) fun V => by simpa [inferL, p.ok V] using h
def ren (l : List Nat) (k : Nat) (h : ∀ ψ ∈ Δ, ψ.at_ l k ∈ Γ) (p : Thm Δ φ) :
    Thm Γ (φ.at_ l k) :=
  Subtype.mk (.mk fun _ => .ren l k Δ p.pf) fun V => by simpa [inferL, p.ok V] using h
/-- A proof without hypotheses, in any context: weakening. -/
def closed (p : Thm [] φ) : Thm Γ φ := wk (fun _ h => by simp at h) p
/-- The lemma `n`, proved by `p`. It is inlined with its arguments unevaluated
(`macro_inline`), so that neither the statement nor the proof of a lemma is computed before the
proof term is needed. The proof is computed once (`b`) and with maximal sharing
(`ShareCommon.shareCommon'`, the identity in the logic): its formulas are copies of a few large
formulas, and sharing them reduces the memory of the large proofs by about two thirds. -/
@[macro_inline] def lem (n : String) (p : Thm [] φ) : Thm Γ φ :=
  Subtype.mk (.mk fun _ =>
      let b : Thunk Pf := .mk fun _ => ShareCommon.shareCommon' p.pf
      .lem n φ fun _ => b.get)
    fun V => by simp [inferL, ShareCommon.shareCommon', p.ok V]

/-- Change the conclusion to an equal formula. Adds no step. -/
def cast (e : φ = ψ) (p : Thm Γ φ) : Thm Γ ψ := Subtype.mk p.lz (e ▸ p.ok)
/-- The proof `p ()`, with everything it needs computed only when its proof term is needed. A
lemma computes its statement and proof lazily, but its arguments are computed by its caller;
`delay` defers them too. -/
@[macro_inline] def delay (p : Unit → Thm Γ φ) : Thm Γ φ :=
  Subtype.mk (.mk fun _ => (p ()).pf) (p ()).ok
/-- Change the first hypothesis to an equal formula. Adds no step. -/
def castHyp (e : φ = ψ) (p : Thm (ψ :: Γ) χ) : Thm (φ :: Γ) χ := Subtype.mk p.lz (e ▸ p.ok)

/-! Rules that name their hypotheses. -/

def Hyp.get (_ : Hyp φ) (h : φ ∈ Γ) : Thm Γ φ := hyp h
def impI' (k : Hyp φ → Thm (φ :: Γ) ψ) : Thm Γ (.imp φ ψ) := impI (k trivial)
def raa' (k : Hyp (neg φ) → Thm (neg φ :: Γ) .bot) : Thm Γ φ := raa (k trivial)
def orE' (p : Thm Γ (.or φ ψ)) (q : Hyp φ → Thm (φ :: Γ) χ) (r : Hyp ψ → Thm (ψ :: Γ) χ) :
    Thm Γ χ := orE p (q trivial) (r trivial)
def cut' (p : Thm Γ φ) (q : Hyp φ → Thm (φ :: Γ) ψ) : Thm Γ ψ := cut p (q trivial)

/-! Derived rules. -/

/-- `j = i` from `i = j`. -/
def eqSymm {i j : Nat} (p : Thm Γ (.eq i j)) : Thm Γ (.eq j i) :=
  eqE (.eq 0 (i + 1)) p (eqI i)

/-- `i = k` from `i = j` and `j = k`. -/
def eqTrans {i j k : Nat} (p : Thm Γ (.eq i j)) (q : Thm Γ (.eq j k)) : Thm Γ (.eq i k) :=
  eqE (.eq (i + 1) 0) q p

end Thm
end TTinZFC
