import TTinZFC.CwF
import TTinZFC.TT
/-!
# The interpretation of the type theory in the category with families

Raw terms and contexts are interpreted by formulas, built from exactly the formulas of the CwF
operations (`den`, `ctx`). Variable `i` is `snd(fst^i γ)`: `q` reindexed `i` times along `p`.
Outside the fragment a term is interpreted by `⊥`.

A derivation supplies the theorems that make these formulas a context, types and terms (`Sem`).
`translate` computes them by recursion on the derivation, and `Sem.toThm` gives a ZFC theorem of
the closed formula `judg Γ j`: for `Γ ⊢ t : A`, `∀u. GU(u) → ∀γ ∈ ⟦Γ⟧. ∃y. ⟦t⟧(γ, y) ∧ y ∈ ⟦A⟧(γ)`.

The fragment: the structural rules (`var`, `wk`, `sub`), the equality rules, `Type` (`univ`,
`el`, `elEq`), `0` (`empty`, `abort`) and `1` (`unit`, `star`, `unitEta`). The substitution lemma
(`instLemma`) and the weakening lemma (`weakLemma`) say that the formula of `t[a]` (of `t` weakened)
and the reindexing of the formula of `t` along `⟨id, a⟩` (along `p`) have the same values.
-/

namespace TTinZFC.Model
open Fml Tac Lib Cat CwF

/-- The raw terms of the type theory. -/
abbrev Raw := TTinZFC.Tm

/-- Variable `i`: `q[p]…[p]`. -/
def varF : Nat → Fml
  | 0 => qF
  | i + 1 => compF (varF i) pF

/-- The formula `⟦t⟧⟨γ, y, u⟩` of a raw term. -/
def den : Raw → Fml
  | .var i => varF i
  | .univ => UF
  | .empty => EmpF
  | .unit => OneF
  | .star => EmpF
  | .lam A t => lamF (den A) (den t)
  | _ => BotF

/-- The formula `⟦Γ⟧⟨γ, u⟩` of a raw context: iterated extension of `{∅}`. -/
def ctx : List Raw → Fml
  | [] => unit.fml
  | A :: Γ => extF (ctx Γ) (den A)

/-! ### The substitution lemma

Over a class `P`, so that it goes under binders without premises: under a binder the class is
`upC P` and the morphism `upS σ`. The hypotheses for the variables are lifted by `liftRen` and
`liftSub`, from the renaming lemma, `assoc` and `p ∘ ⟨σ, a⟩ = σ`. -/

section
variable {P σ : Fml}

/-- The variable `0` under a binder. -/
def liftZero (hσ : FunC P σ) : FEqC (upC P) qF (compF qF (upS σ)) :=
  FEq.symm (q_pair (comp_fun (p_funC P) (p_intoC P) hσ))

/-- The variable `i + 1` under a binder: `v[σ][p] = v[p][σ↑]`. -/
def liftTail (hσ : FunC P σ) (i : Nat) :
    FEqC (upC P) (compF (compF (varF i) σ) pF) (compF (varF (i + 1)) (upS σ)) :=
  FEq.trans (FEq.symm (assoc _ _ _ _))
    (FEq.trans (FEq.symm (comp_congrR _ (p_pair (σ := compF σ pF) (q_funC P)))) (assoc _ _ _ _))

/-- The hypotheses of a renaming, under a binder. -/
def liftRen {r : Nat → Nat} (hσ : FunC P σ)
    (hr : (i : Nat) → FEqC P (varF (r i)) (compF (varF i) σ)) :
    (i : Nat) → FEqC (upC P) (varF (Fml.up r i)) (compF (varF i) (upS σ))
  | 0 => liftZero hσ
  | i + 1 => FEq.trans (comp_congrL (hr i) (p_intoC P)) (liftTail hσ i)
end

/-- Reindexing `⟦t⟧` along `σ` is `⟦t` renamed by `r⟧`, if it is so for the variables. -/
def renLemma (P σ : Fml) (r : Nat → Nat) (hσ : FunC P σ)
    (hr : (i : Nat) → FEqC P (varF (r i)) (compF (varF i) σ)) :
    (t : Raw) → FEqC P (den (t.ren r)) (compF (den t) σ)
  | .var i => hr i
  | .lam A t => lam_sub hσ (renLemma P σ r hσ hr A)
      (renLemma (upC P) (upS σ) (Fml.up r) (upS_fun hσ) (liftRen hσ hr) t)
  | .univ | .empty | .unit | .star | .prop | .bool | .pi _ _ | .sig _ _ | .id _ _ _
  | .app _ _ | .pair _ _ | .fst _ | .snd _ | .tt | .ff | .ite _ _ _ | .refl | .abort _ | .plift _
  | .all _ _ | .allI _ | .allE _ _ | .exf _ | .W _ _ | .sup _ _ | .wrec _ _ _ _ =>
    FEq.symm (const_sub _ hσ)

/-- The hypotheses of a substitution, under a binder: `s i` weakened is reindexing along `p`. -/
def liftSub {P σ : Fml} {s : Nat → Raw} (hσ : FunC P σ)
    (hs : (i : Nat) → FEqC P (den (s i)) (compF (varF i) σ)) :
    (i : Nat) → FEqC (upC P) (den (TTinZFC.Tm.ups s i)) (compF (varF i) (upS σ))
  | 0 => liftZero hσ
  | i + 1 => FEq.trans (renLemma (upC P) pF Nat.succ (p_funC P) (fun _ => FEq.refl _ _) (s i))
      (FEq.trans (comp_congrL (hs i) (p_intoC P)) (liftTail hσ i))

/-- Reindexing `⟦t⟧` along `σ` is `⟦t[s]⟧`, if it is so for the variables. -/
def subLemma (P σ : Fml) (s : Nat → Raw) (hσ : FunC P σ)
    (hs : (i : Nat) → FEqC P (den (s i)) (compF (varF i) σ)) :
    (t : Raw) → FEqC P (den (t.sub s)) (compF (den t) σ)
  | .var i => hs i
  | .lam A t => lam_sub hσ (subLemma P σ s hσ hs A)
      (subLemma (upC P) (upS σ) (TTinZFC.Tm.ups s) (upS_fun hσ) (liftSub hσ hs) t)
  | .univ | .empty | .unit | .star | .prop | .bool | .pi _ _ | .sig _ _ | .id _ _ _
  | .app _ _ | .pair _ _ | .fst _ | .snd _ | .tt | .ff | .ite _ _ _ | .refl | .abort _ | .plift _
  | .all _ _ | .allI _ | .allE _ _ | .exf _ | .W _ _ | .sup _ _ | .wrec _ _ _ _ =>
    FEq.symm (const_sub _ hσ)

/-- `t` is a term of `A` over `X`. -/
structure IsTm (X t A : Fml) where
  ex : Fun X t
  mem : IntoT X t A

section
variable {Γ : List Raw} {A a : Raw}

/-- Weakening is reindexing along `p`. -/
def weakLemma (hX : Def (ctx Γ)) (hA : Fun (ctx Γ) (den A)) (t : Raw) :
    FEq (ctx (A :: Γ)) (den t.wk) (compF (den t) pF) :=
  .lem "weak" (renLemma _ _ Nat.succ (p_fun hX hA) (fun _ => FEq.refl _ _) t)

/-- `⟨id, a⟩ : Γ → Γ.A`. -/
def instF (a : Raw) : Fml := pairF idF (den a)

def inst_fun (ha : IsTm (ctx Γ) (den a) (den A)) : Fun (ctx Γ) (instF a) :=
  pair_fun (id_fun _) ha.ex

def inst_into (hX : Def (ctx Γ)) (hA : Fun (ctx Γ) (den A)) (ha : IsTm (ctx Γ) (den a) (den A)) :
    Into (ctx Γ) (instF a) (ctx (A :: Γ)) :=
  pair_into hX hA (id_fun _) (id_into _) (ha.mem.congrTy (FEq.symm (comp_id _ _)))

/-- **The substitution lemma**: `⟦t[a]⟧ = ⟦t⟧[⟨id, a⟩]`. -/
def instLemma (ha : IsTm (ctx Γ) (den a) (den A)) (t : Raw) :
    FEq (ctx Γ) (den (t.inst a)) (compF (den t) (instF a)) :=
  .lem "subst" (subLemma _ _ (cons a .var) (inst_fun ha) (fun
    | 0 => FEq.symm (q_pair (id_fun _))
    | i + 1 => FEq.trans (FEq.symm (comp_id _ _)) (FEq.trans
        (FEq.symm (comp_congrR (varF i) (p_pair ha.ex))) (assoc _ _ _ _))) t)
end

/-! ### The meaning of a judgement -/

/-- The theorems that make the parts of a judgement types and terms over `X`. -/
def SemF (X : Fml) : J → Type
  | .ty A => Fun X (den A)
  | .tm t A => Fun X (den A) × IsTm X (den t) (den A)
  | .eqty A B => Fun X (den A) × Fun X (den B) × FEq X (den A) (den B)
  | .eqtm t s A =>
    Fun X (den A) × IsTm X (den t) (den A) × IsTm X (den s) (den A) × FEq X (den t) (den s)

/-- The meaning of `Γ ⊢ j`: `⟦Γ⟧` is a context, and the parts of `j` are types and terms over it. -/
abbrev Sem (Γ : List Raw) (j : J) : Type := Def (ctx Γ) × SemF (ctx Γ) j

section
variable {X Y σ A A' t t' φ φ' ψ ψ' : Fml} (hσ : Fun X σ) (hσm : Into X σ Y)

def reTy (e : FEq X A' (compF A σ)) (h : Fun Y A) : Fun X A' :=
  Fun.congr (FEq.symm e) (comp_fun hσ hσm h)

def reTm (eA : FEq X A' (compF A σ)) (et : FEq X t' (compF t σ)) (h : IsTm Y t A) : IsTm X t' A' :=
  ⟨Fun.congr (FEq.symm et) (comp_fun hσ hσm h.ex),
    ((sub_intoT hσm h.mem).congr (FEq.symm et)).congrTy (FEq.symm eA)⟩

def reEq (e1 : FEq X φ' (compF φ σ)) (e2 : FEq X ψ' (compF ψ σ)) (h : FEq Y φ ψ) : FEq X φ' ψ' :=
  FEq.trans e1 (FEq.trans (comp_congrL h hσm) (FEq.symm e2))

/-- Reindexing the meaning of a judgement along `σ`, for an operation `f` on raw terms that is
reindexing along `σ`. -/
def SemF.reindex (f : Raw → Raw) (hf : (t : Raw) → FEq X (den (f t)) (compF (den t) σ)) :
    (j : J) → SemF Y j → SemF X (j.map f)
  | .ty A, h => reTy hσ hσm (hf A) h
  | .tm t A, (hA, ht) => (reTy hσ hσm (hf A) hA, reTm hσ hσm (hf A) (hf t) ht)
  | .eqty A B, (hA, hB, e) => (reTy hσ hσm (hf A) hA, reTy hσ hσm (hf B) hB, reEq hσm (hf A) (hf B) e)
  | .eqtm t s A, (hA, ht, hs, e) =>
    (reTy hσ hσm (hf A) hA, reTm hσ hσm (hf A) (hf t) ht, reTm hσ hσm (hf A) (hf s) hs,
      reEq hσm (hf t) (hf s) e)
end

/-! ### The translation -/

/-- `⟦B[a]⟧ = ⟦B[a']⟧` if `⟦a⟧ = ⟦a'⟧`. -/
def instCongr {Γ : List Raw} {A a a' : Raw} (ha : IsTm (ctx Γ) (den a) (den A))
    (ha' : IsTm (ctx Γ) (den a') (den A)) (e : FEq (ctx Γ) (den a) (den a')) (B : Raw) :
    FEq (ctx Γ) (den (B.inst a)) (den (B.inst a')) :=
  FEq.trans (instLemma ha B) (FEq.trans (comp_congrR _ (pair_congr (FEq.refl _ _) e))
    (FEq.symm (instLemma ha' B)))

/-- **The translation of derivations.** It is `none` outside the fragment. -/
def translate : {Γ : List Raw} → {j : J} → Der Γ j → Option (Sem Γ j)
  | _, _, .var (A := A) dA => do
    let (hX, hA) ← translate dA
    some (ext_def hX hA, reTy (p_fun hX hA) (p_into hX hA) (weakLemma hX hA A) hA,
      ⟨q_fun hX hA, (q_into hX hA).congrTy (FEq.symm (weakLemma hX hA A))⟩)
  | _, _, .wk (j := j) dA dj => do
    let (hX, hA) ← translate dA
    let (_, sj) ← translate dj
    some (ext_def hX hA, SemF.reindex (p_fun hX hA) (p_into hX hA) _ (weakLemma hX hA) j sj)
  | _, _, .sub (j := j) dj da => do
    let (_, sj) ← translate dj
    let (hX, hA, ha) ← translate da
    some (hX, SemF.reindex (inst_fun ha) (inst_into hX hA ha) _ (instLemma ha) j sj)
  | _, _, .rflTy dA => do
    let (hX, hA) ← translate dA
    some (hX, hA, hA, FEq.refl _ _)
  | _, _, .symTy d => do
    let (hX, hA, hB, e) ← translate d
    some (hX, hB, hA, FEq.symm e)
  | _, _, .trTy d d' => do
    let (hX, hA, _, e) ← translate d
    let (_, _, hC, e') ← translate d'
    some (hX, hA, hC, FEq.trans e e')
  | _, _, .rfl d => do
    let (hX, hA, ht) ← translate d
    some (hX, hA, ht, ht, FEq.refl _ _)
  | _, _, .sym d => do
    let (hX, hA, ht, hs, e) ← translate d
    some (hX, hA, hs, ht, FEq.symm e)
  | _, _, .tr d d' => do
    let (hX, hA, ht, _, e) ← translate d
    let (_, _, _, hr, e') ← translate d'
    some (hX, hA, ht, hr, FEq.trans e e')
  | _, _, .conv d dAB => do
    let (hX, _, ht) ← translate d
    let (_, _, hB, e) ← translate dAB
    some (hX, hB, ⟨ht.ex, ht.mem.congrTy e⟩)
  | _, _, .convEq d dAB => do
    let (hX, _, ht, hs, e) ← translate d
    let (_, _, hB, eAB) ← translate dAB
    some (hX, hB, ⟨ht.ex, ht.mem.congrTy eAB⟩, ⟨hs.ex, hs.mem.congrTy eAB⟩, e)
  | _, _, .congTy (B := B) dB da da' de => do
    let (_, hB) ← translate dB
    let (hX, hA, ha) ← translate da
    let (_, _, ha') ← translate da'
    let (_, _, _, _, e) ← translate de
    some (hX, reTy (inst_fun ha) (inst_into hX hA ha) (instLemma ha B) hB,
      reTy (inst_fun ha') (inst_into hX hA ha') (instLemma ha' B) hB, instCongr ha ha' e B)
  | _, _, .cong (B := B) (t := t) dt da da' de => do
    let (_, hB, ht) ← translate dt
    let (hX, hA, ha) ← translate da
    let (_, _, ha') ← translate da'
    let (_, _, _, _, e) ← translate de
    let ht' := reTm (inst_fun ha') (inst_into hX hA ha') (instLemma ha' B) (instLemma ha' t) ht
    some (hX, reTy (inst_fun ha) (inst_into hX hA ha) (instLemma ha B) hB,
      reTm (inst_fun ha) (inst_into hX hA ha) (instLemma ha B) (instLemma ha t) ht,
      ⟨ht'.ex, ht'.mem.congrTy (FEq.symm (instCongr ha ha' e B))⟩, instCongr ha ha' e t)
  | _, _, .univ => some (unit.ex, U_fun _)
  | _, _, .el d => do
    let (hX, _, ha) ← translate d
    some (hX, ha.ex)
  | _, _, .elEq d => do
    let (hX, _, ha, hb, e) ← translate d
    some (hX, ha.ex, hb.ex, e)
  | _, _, .empty => some (unit.ex, U_fun _, ⟨Emp_fun _, Emp_intoU _⟩)
  | _, _, .abort dC dt => do
    let (hX, hC) ← translate dC
    let (_, _, ht) ← translate dt
    some (hX, hC, ⟨abort_fun ht.ex ht.mem, abort_into ht.ex ht.mem⟩)
  | _, _, .unit => some (unit.ex, U_fun _, ⟨One_fun _, One_intoU _⟩)
  | _, _, .star => some (unit.ex, One_fun _, ⟨Emp_fun _, star_into _⟩)
  | _, _, .unitEta d => do
    let (hX, hA, ht) ← translate d
    some (hX, hA, ht, ⟨Emp_fun _, star_into _⟩, unit_eta ht.ex ht.mem)
  | _, _, _ => none

/-! ### The theorem of a judgement -/

/-- The closed formula that a judgement means. For `Γ ⊢ t : A`: `∀u. GU(u) → ∀γ ∈ ⟦Γ⟧.` there is
exactly one `y` with `⟦t⟧(γ, y)`, and it is in `⟦A⟧(γ)`. For `A ≡ B` and `t ≡ s : A`: both sides have
exactly one value, and it is the same. -/
def judg (Γ : List Raw) : J → Fml
  | .ty A => fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In (ctx Γ)}⟨γ, u⟩ → ∃! y, {den A}⟨γ, y, u⟩
  | .tm t A => fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In (ctx Γ)}⟨γ, u⟩ →
      ∃ y, ({den t}⟨γ, y, u⟩ ∧ ∀ y', {den t}⟨γ, y', u⟩ → y' = y) ∧ {InT (den A)}⟨γ, y, u⟩
  | .eqty A B => fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In (ctx Γ)}⟨γ, u⟩ →
      ∃ y, ({den A}⟨γ, y, u⟩ ∧ ∀ y', {den A}⟨γ, y', u⟩ → y' = y) ∧
        ({den B}⟨γ, y, u⟩ ∧ ∀ y', {den B}⟨γ, y', u⟩ → y' = y)
  | .eqtm t s A => fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In (ctx Γ)}⟨γ, u⟩ →
      ∃ y, ({den t}⟨γ, y, u⟩ ∧ ∀ y', {den t}⟨γ, y', u⟩ → y' = y) ∧
        ({den s}⟨γ, y, u⟩ ∧ ∀ y', {den s}⟨γ, y', u⟩ → y' = y) ∧ {InT (den A)}⟨γ, y, u⟩

section
variable {X t s A B : Fml}

def tmThm (ht : IsTm X t A) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In X}⟨γ, u⟩ →
    ∃ y, ({t}⟨γ, y, u⟩ ∧ ∀ y', {t}⟨γ, y', u⟩ → y' = y) ∧ {InT A}⟨γ, y, u⟩) :=
  .lem "judg.tm" (by
  zintro u hu γ hγ
  zobtain ⟨y, hy, hyu⟩ := ht.ex u hu γ hγ
  zexists y; zsplit
  · zsplit
    · zexact hy
    · zexact hyu
  · zexact ht.mem u hu γ hγ y hy)

def eqtyThm (hA : Fun X A) (e : FEq X A B) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In X}⟨γ, u⟩ →
    ∃ y, ({A}⟨γ, y, u⟩ ∧ ∀ y', {A}⟨γ, y', u⟩ → y' = y) ∧
      ({B}⟨γ, y, u⟩ ∧ ∀ y', {B}⟨γ, y', u⟩ → y' = y)) := .lem "judg.eqty" (by
  zhave he := e
  zintro u hu γ hγ
  zobtain ⟨y, hy, hyu⟩ := hA u hu γ hγ
  zexists y; zsplit
  · zsplit
    · zexact hy
    · zexact hyu
  · zsplit
    · zapply he u hu γ hγ y; zexact hy
    · zintro y' k; zapply hyu y'; zapply he u hu γ hγ y'; zexact k)

def eqtmThm (ht : IsTm X t A) (e : FEq X t s) : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In X}⟨γ, u⟩ →
    ∃ y, ({t}⟨γ, y, u⟩ ∧ ∀ y', {t}⟨γ, y', u⟩ → y' = y) ∧
      ({s}⟨γ, y, u⟩ ∧ ∀ y', {s}⟨γ, y', u⟩ → y' = y) ∧ {InT A}⟨γ, y, u⟩) := .lem "judg.eqtm" (by
  zhave he := e
  zintro u hu γ hγ
  zobtain ⟨y, hy, hyu⟩ := ht.ex u hu γ hγ
  zexists y; zsplit
  · zsplit
    · zexact hy
    · zexact hyu
  · zsplit
    · zsplit
      · zapply he u hu γ hγ y; zexact hy
      · zintro y' k; zapply hyu y'; zapply he u hu γ hγ y'; zexact k
    · zexact ht.mem u hu γ hγ y hy)
end

/-- The ZFC theorem of a judgement, from its meaning. -/
def Sem.toThm {Γ : List Raw} : {j : J} → Sem Γ j → Thm [] (judg Γ j)
  | .ty _, (_, hA) => hA
  | .tm _ _, (_, _, ht) => tmThm ht
  | .eqty _ _, (_, hA, _, e) => eqtyThm hA e
  | .eqtm _ _ _, (_, _, ht, _, e) => eqtmThm ht e

/-- **A derivation, translated into a ZFC proof** of the closed formula `judg Γ j`. -/
def proof {Γ : List Raw} {j : J} (d : Der Γ j) : Option (Thm [] (judg Γ j)) :=
  (translate d).map Sem.toThm

/-! ### The fragment -/

/-- The derivations of the fragment. -/
inductive InFrag : {Γ : List Raw} → {j : J} → Der Γ j → Prop
  | var {Γ A} {d : Der Γ (.ty A)} : InFrag d → InFrag (.var d)
  | wk {Γ A j} {d : Der Γ (.ty A)} {d' : Der Γ j} : InFrag d → InFrag d' → InFrag (.wk d d')
  | sub {Γ A a j} {d : Der (A :: Γ) j} {d' : Der Γ (.tm a A)} :
      InFrag d → InFrag d' → InFrag (.sub d d')
  | rflTy {Γ A} {d : Der Γ (.ty A)} : InFrag d → InFrag (.rflTy d)
  | symTy {Γ A B} {d : Der Γ (.eqty A B)} : InFrag d → InFrag (.symTy d)
  | trTy {Γ A B C} {d : Der Γ (.eqty A B)} {d' : Der Γ (.eqty B C)} :
      InFrag d → InFrag d' → InFrag (.trTy d d')
  | rfl {Γ t A} {d : Der Γ (.tm t A)} : InFrag d → InFrag (.rfl d)
  | sym {Γ t s A} {d : Der Γ (.eqtm t s A)} : InFrag d → InFrag (.sym d)
  | tr {Γ t s r A} {d : Der Γ (.eqtm t s A)} {d' : Der Γ (.eqtm s r A)} :
      InFrag d → InFrag d' → InFrag (.tr d d')
  | conv {Γ t A B} {d : Der Γ (.tm t A)} {d' : Der Γ (.eqty A B)} :
      InFrag d → InFrag d' → InFrag (.conv d d')
  | convEq {Γ t s A B} {d : Der Γ (.eqtm t s A)} {d' : Der Γ (.eqty A B)} :
      InFrag d → InFrag d' → InFrag (.convEq d d')
  | congTy {Γ A B a a'} {d : Der (A :: Γ) (.ty B)} {da : Der Γ (.tm a A)} {da' : Der Γ (.tm a' A)}
      {de : Der Γ (.eqtm a a' A)} :
      InFrag d → InFrag da → InFrag da' → InFrag de → InFrag (.congTy d da da' de)
  | cong {Γ A B t a a'} {d : Der (A :: Γ) (.tm t B)} {da : Der Γ (.tm a A)}
      {da' : Der Γ (.tm a' A)} {de : Der Γ (.eqtm a a' A)} :
      InFrag d → InFrag da → InFrag da' → InFrag de → InFrag (.cong d da da' de)
  | univ : InFrag .univ
  | el {Γ A} {d : Der Γ (.tm A .univ)} : InFrag d → InFrag (.el d)
  | elEq {Γ A B} {d : Der Γ (.eqtm A B .univ)} : InFrag d → InFrag (.elEq d)
  | empty : InFrag .empty
  | abort {Γ C t} {d : Der Γ (.ty C)} {d' : Der Γ (.tm t .empty)} :
      InFrag d → InFrag d' → InFrag (.abort d d')
  | unit : InFrag .unit
  | star : InFrag .star
  | unitEta {Γ t} {d : Der Γ (.tm t .unit)} : InFrag d → InFrag (.unitEta d)

/-- The translation is total on the fragment. -/
theorem translate_total {Γ : List Raw} {j : J} {d : Der Γ j} (h : InFrag d) :
    ∃ s, translate d = some s := by
  induction h with
  | univ | empty | unit | star => exact ⟨_, rfl⟩
  | var _ ih | rflTy _ ih | symTy _ ih | rfl _ ih | sym _ ih | el _ ih | elEq _ ih
  | unitEta _ ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, by simp only [translate, h]; rfl⟩
  | wk _ _ ih ih' | sub _ _ ih ih' | trTy _ _ ih ih' | tr _ _ ih ih' | conv _ _ ih ih'
  | convEq _ _ ih ih' | abort _ _ ih ih' =>
    obtain ⟨_, h⟩ := ih
    obtain ⟨_, h'⟩ := ih'
    exact ⟨_, by simp only [translate, h, h']; rfl⟩
  | congTy _ _ _ _ i1 i2 i3 i4 | cong _ _ _ _ i1 i2 i3 i4 =>
    obtain ⟨_, h1⟩ := i1
    obtain ⟨_, h2⟩ := i2
    obtain ⟨_, h3⟩ := i3
    obtain ⟨_, h4⟩ := i4
    exact ⟨_, by simp only [translate, h1, h2, h3, h4]; rfl⟩

/-- The proof of a derivation of the fragment checks. -/
theorem proof_check {Γ : List Raw} {j : J} {d : Der Γ j} (h : InFrag d) :
    ∃ t, proof d = some t ∧ check t.pf [] (judg Γ j) = true := by
  obtain ⟨s, hs⟩ := translate_total h
  exact ⟨s.toThm, by simp [proof, hs], decide_eq_true (s.toThm.ok _)⟩

end TTinZFC.Model
