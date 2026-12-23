import TTinZFC.Pi
import TTinZFC.TT
/-!
# The interpretation of the type theory in the category with families

Raw terms and contexts are interpreted by formulas, built from exactly the formulas of the CwF
operations (`den`, `ctx`). Variable `i` is `snd(fst^i γ)`: `q` reindexed `i` times along `p`.
Outside the fragment a term is interpreted by `⊥`.

The meaning of a derivation (`Sem`) is data of the category with families `CwF.sets`: an object
with formula `⟦Γ⟧`, and types and terms of the CwF whose formulas are `⟦A⟧` and `⟦t⟧`.
`translate` computes it by recursion on the derivation, with the operations of the CwF (`ext`,
`p`, `q`, `pair`, reindexing, `conv`, `El`, `abort`, `⋆`), and `Sem.toThm` gives a ZFC theorem of
the closed formula `judg Γ j`: for `Γ ⊢ t : A`, `∀u. GU(u) → ∀γ ∈ ⟦Γ⟧. ∃y. (⟦t⟧(γ, y) ∧ ∀y'. ⟦t⟧(γ, y') → y' = y) ∧ y ∈ ⟦A⟧(γ)`: exactly one
`y` with `⟦t⟧(γ, y)`, and it is in `⟦A⟧(γ)`. For `A ≡ B` and `t ≡ s : A`, both sides have exactly
one value, and it is the same.

The fragment: the structural rules (`var`, `wk`, `sub`), the equality rules, `Type` (`univ`,
`el`, `elEq`), `0` (`empty`, `abort`), `1` (`unit`, `star`, `unitEta`) and `Π` (`pi`, `piEq`,
`lam`, `lamEq`, `app`, `beta`, `eta`; not `piU`). The substitution lemma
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
  | .pi A B => piF (den A) (den B)
  | .lam A t => lamF (den A) (den t)
  | .app f a => appF (den f) (den a)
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
def liftTail (i : Nat) :
    FEqC (upC P) (compF (compF (varF i) σ) pF) (compF (varF (i + 1)) (upS σ)) :=
  FEq.trans (FEq.symm (assoc _ _ _ _))
    (FEq.trans (FEq.symm (comp_congrR _ (p_pair (σ := compF σ pF) (q_funC P)))) (assoc _ _ _ _))

/-- The hypotheses of a renaming, under a binder. -/
def liftRen {r : Nat → Nat} (hσ : FunC P σ)
    (hr : (i : Nat) → FEqC P (varF (r i)) (compF (varF i) σ)) :
    (i : Nat) → FEqC (upC P) (varF (Fml.up r i)) (compF (varF i) (upS σ))
  | 0 => liftZero hσ
  | i + 1 => FEq.trans (comp_congrL (hr i) (p_intoC P)) (liftTail i)
end

/-- Reindexing `⟦t⟧` along `σ` is `⟦t` renamed by `r⟧`, if it is so for the variables. -/
def renLemma (P σ : Fml) (r : Nat → Nat) (hσ : FunC P σ)
    (hr : (i : Nat) → FEqC P (varF (r i)) (compF (varF i) σ)) :
    (t : Raw) → FEqC P (den (t.ren r)) (compF (den t) σ)
  | .var i => hr i
  | .pi A B => pi_sub hσ (renLemma P σ r hσ hr A)
      (renLemma (upC P) (upS σ) (Fml.up r) (upS_fun hσ) (liftRen hσ hr) B)
  | .lam A t => lam_sub hσ (renLemma P σ r hσ hr A)
      (renLemma (upC P) (upS σ) (Fml.up r) (upS_fun hσ) (liftRen hσ hr) t)
  | .app f a => app_sub hσ (renLemma P σ r hσ hr f) (renLemma P σ r hσ hr a)
  | .univ | .empty | .unit | .star | .prop | .bool | .sig _ _ | .id _ _ _
  | .pair _ _ | .fst _ | .snd _ | .tt | .ff | .ite _ _ _ | .refl | .abort _ | .plift _
  | .all _ _ | .allI _ | .allE _ _ | .exf _ | .W _ _ | .sup _ _ | .wrec _ _ _ _ =>
    FEq.symm (const_sub _ hσ)

/-- The hypotheses of a substitution, under a binder: `s i` weakened is reindexing along `p`. -/
def liftSub {P σ : Fml} {s : Nat → Raw} (hσ : FunC P σ)
    (hs : (i : Nat) → FEqC P (den (s i)) (compF (varF i) σ)) :
    (i : Nat) → FEqC (upC P) (den (TTinZFC.Tm.ups s i)) (compF (varF i) (upS σ))
  | 0 => liftZero hσ
  | i + 1 => FEq.trans (renLemma (upC P) pF Nat.succ (p_funC P) (fun _ => FEq.refl _ _) (s i))
      (FEq.trans (comp_congrL (hs i) (p_intoC P)) (liftTail i))

/-- Reindexing `⟦t⟧` along `σ` is `⟦t[s]⟧`, if it is so for the variables. -/
def subLemma (P σ : Fml) (s : Nat → Raw) (hσ : FunC P σ)
    (hs : (i : Nat) → FEqC P (den (s i)) (compF (varF i) σ)) :
    (t : Raw) → FEqC P (den (t.sub s)) (compF (den t) σ)
  | .var i => hs i
  | .pi A B => pi_sub hσ (subLemma P σ s hσ hs A)
      (subLemma (upC P) (upS σ) (TTinZFC.Tm.ups s) (upS_fun hσ) (liftSub hσ hs) B)
  | .lam A t => lam_sub hσ (subLemma P σ s hσ hs A)
      (subLemma (upC P) (upS σ) (TTinZFC.Tm.ups s) (upS_fun hσ) (liftSub hσ hs) t)
  | .app f a => app_sub hσ (subLemma P σ s hσ hs f) (subLemma P σ s hσ hs a)
  | .univ | .empty | .unit | .star | .prop | .bool | .sig _ _ | .id _ _ _
  | .pair _ _ | .fst _ | .snd _ | .tt | .ff | .ite _ _ _ | .refl | .abort _ | .plift _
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

/-- **The substitution lemma**: `⟦t[a]⟧ = ⟦t⟧[⟨id, a⟩]`. -/
def instLemma (ha : IsTm (ctx Γ) (den a) (den A)) (t : Raw) :
    FEq (ctx Γ) (den (t.inst a)) (compF (den t) (instF a)) :=
  .lem "subst" (subLemma _ _ (cons a .var) (inst_fun ha) (fun
    | 0 => FEq.symm (q_pair (id_fun _))
    | i + 1 => FEq.trans (FEq.symm (comp_id _ _)) (FEq.trans
        (FEq.symm (comp_congrR (varF i) (p_pair ha.ex))) (assoc _ _ _ _))) t)
end

/-! ### The meaning of a judgement

`Sem Γ j` consists of data of the category with families `CwF.sets`: the object `⟨⟦Γ⟧, hX⟩`, types
of the CwF over it whose formulas are `⟦A⟧` (`STy`), terms of the CwF whose formulas are `⟦t⟧`
(`STm`), and equalities `TyEq`, `TmEq` of the CwF between them. -/

/-- A type of the CwF over `X` whose formula is `⟦A⟧`. -/
structure STy (X : Obj) (A : Raw) where
  ty : Ty X
  fml : ty.fml = den A

/-- A term of the CwF, of the type `T`, whose formula is `⟦t⟧`. -/
structure STm {X : Obj} {A : Raw} (T : STy X A) (t : Raw) where
  tm : CwF.Tm X T.ty
  fml : tm.fml = den t

/-- The parts of a judgement, over the object `X`. -/
def SemF (X : Obj) : J → Type
  | .ty A => STy X A
  | .tm t A => (T : STy X A) × STm T t
  | .eqty A B => (T : STy X A) × (T' : STy X B) × TyEq T.ty T'.ty
  | .eqtm t s A => (T : STy X A) × (a : STm T t) × (b : STm T s) × TmEq a.tm b.tm

/-- The object of the CwF with formula `⟦Γ⟧`. -/
abbrev obj (Γ : List Raw) (hX : Def (ctx Γ)) : Obj := ⟨ctx Γ, hX⟩

/-- The meaning of `Γ ⊢ j`: an object of the CwF with formula `⟦Γ⟧`, and the parts of `j` over it. -/
abbrev Sem (Γ : List Raw) (j : J) : Type := (hX : Def (ctx Γ)) × SemF (obj Γ hX) j

/-! The theorems of the parts, read along the equations of formulas. -/

section
variable {X : Obj} {A B t s : Raw}

def STy.ex (T : STy X A) : Fun X.fml (den A) := match T with | ⟨⟨_, h⟩, rfl⟩ => h
def STm.ex {T : STy X A} (a : STm T t) : Fun X.fml (den t) := match a with | ⟨⟨_, h, _⟩, rfl⟩ => h
def STm.mem {T : STy X A} (a : STm T t) : IntoT X.fml (den t) (den A) :=
  match T, a with | ⟨⟨_, _⟩, rfl⟩, ⟨⟨_, _, m⟩, rfl⟩ => m
def STy.eqv (T : STy X A) (T' : STy X B) (e : TyEq T.ty T'.ty) : FEq X.fml (den A) (den B) :=
  match T, T', e with | ⟨⟨_, _⟩, rfl⟩, ⟨⟨_, _⟩, rfl⟩, e => e
def STm.eqv {T : STy X A} (a : STm T t) (b : STm T s) (e : TmEq a.tm b.tm) :
    FEq X.fml (den t) (den s) :=
  match a, b, e with | ⟨⟨_, _, _⟩, rfl⟩, ⟨⟨_, _, _⟩, rfl⟩, e => e

/-- The type `T`, with the formula `⟦A⟧` itself. -/
def STy.cty (T : STy X A) : Ty X := ⟨den A, T.ex⟩
theorem STy.cty_eq (T : STy X A) : T.cty = T.ty := by
  obtain ⟨⟨_, _⟩, e⟩ := T
  dsimp only at e
  subst e
  rfl

/-- The type with formula `⟦A⟧` that is equal to `T`. -/
def STy.of (T : Ty X) (e : FEq X.fml T.fml (den A)) : STy X A := ⟨⟨den A, Fun.congr e T.ex⟩, rfl⟩
/-- The term with formula `⟦t⟧` that is equal to `a`, converted along `T₀ = T`. -/
def STm.of {T₀ : Ty X} {T : STy X A} (a : CwF.Tm X T₀) (eT : TyEq T₀ T.ty)
    (e : FEq X.fml a.fml (den t)) : STm T t :=
  ⟨⟨den t, Fun.congr e a.ex, (a.mem.congr e).congrTy eT⟩, rfl⟩
/-- A term of an equal type. -/
def STm.conv {T : STy X A} {T' : STy X B} (a : STm T t) (e : TyEq T.ty T'.ty) : STm T' t := ⟨a.tm.conv e, a.fml⟩
/-- The term `a`, with the formula `⟦t⟧` itself. -/
def STm.ctm {T : STy X A} (a : STm T t) : CwF.Tm X T.cty := ⟨den t, a.ex, a.mem⟩
end

/-! An object is given by its formula: the same type or term over `⟨φ, h⟩` and `⟨φ, h'⟩`. -/

section
variable {φ : Fml} {h h' : Def φ} {A t : Raw}

def STy.canon (T : STy ⟨φ, h⟩ A) : STy ⟨φ, h'⟩ A := ⟨⟨den A, T.ex⟩, rfl⟩
def STm.canon {T : STy ⟨φ, h⟩ A} (a : STm T t) (T' : STy ⟨φ, h'⟩ A) :
    STm (T'.canon (h' := h')) t :=
  ⟨⟨den t, a.ex, a.mem⟩, rfl⟩
/-- The type `T`, over another object with the same formula. -/
def STy.over (T : STy ⟨φ, h⟩ A) : Ty ⟨φ, h'⟩ := ⟨den A, T.ex⟩
/-- The term `a`, over another object with the same formula. -/
def STm.over {T : STy ⟨φ, h⟩ A} (a : STm T t) : CwF.Tm ⟨φ, h'⟩ (T.over (h' := h')) :=
  ⟨den t, a.ex, a.mem⟩
end

/-! ### Reindexing -/

/-- An equality, reindexed along `σ`. -/
def reEq {X Y σ φ φ' ψ ψ' : Fml} (hσm : Into X σ Y) (e1 : FEq X φ' (compF φ σ))
    (e2 : FEq X ψ' (compF ψ σ)) (h : FEq Y φ ψ) : FEq X φ' ψ' :=
  FEq.trans e1 (FEq.trans (comp_congrL h hσm) (FEq.symm e2))

section
variable {X : Obj} {φ : Fml} {h h' : Def φ} (σ : Hom X ⟨φ, h⟩) {A A' t t' : Raw}

/-- `T[σ]`, with the formula `⟦A'⟧`. -/
def STy.sub (e : FEq X.fml (den A') (compF (den A) σ.fml)) (T : STy ⟨φ, h'⟩ A) : STy X A' :=
  .of ((T.canon (h' := h)).ty.sub σ) (FEq.symm e)

/-- `a[σ]`, with the formula `⟦t'⟧`. -/
def STm.sub (eA : FEq X.fml (den A') (compF (den A) σ.fml))
    (et : FEq X.fml (den t') (compF (den t) σ.fml)) (T : STy ⟨φ, h'⟩ A) (a : STm T t) :
    STm (T.sub σ eA) t' :=
  .of ((a.canon (T.canon (h' := h))).tm.sub σ) (FEq.symm eA) (FEq.symm et)

/-- The parts of a judgement, reindexed along `σ`, for an operation `f` on raw terms that is
reindexing along `σ`. -/
def SemF.reindex (f : Raw → Raw) (hf : (t : Raw) → FEq X.fml (den (f t)) (compF (den t) σ.fml)) :
    (j : J) → SemF ⟨φ, h'⟩ j → SemF X (j.map f)
  | .ty A, T => T.sub σ (hf A)
  | .tm t A, ⟨T, a⟩ => ⟨T.sub σ (hf A), STm.sub σ (hf A) (hf t) T a⟩
  | .eqty A B, ⟨T, T', e⟩ =>
    let e := STy.eqv T T' e
    ⟨T.sub σ (hf A), T'.sub σ (hf B), reEq σ.mem (hf A) (hf B) e⟩
  | .eqtm t s A, ⟨T, a, b, e⟩ =>
    let e := STm.eqv a b e
    ⟨T.sub σ (hf A), STm.sub σ (hf A) (hf t) T a, STm.sub σ (hf A) (hf s) T b,
      reEq σ.mem (hf t) (hf s) e⟩
end

/-! ### The translation -/

section
variable {Γ : List Raw} {hX : Def (ctx Γ)} {A a a' : Raw}

/-- `⟨id, a⟩ : Γ → Γ.A`, a morphism of the CwF. Its formula is `instF a`. -/
def instH (T : STy (obj Γ hX) A) (ha : IsTm (ctx Γ) (den a) (den A)) :
    Hom (obj Γ hX) (ext (obj Γ hX) T.cty) :=
  inst (⟨den a, ha.ex, ha.mem⟩ : CwF.Tm (obj Γ hX) T.cty)

/-- `⟦B[a]⟧ = ⟦B[a']⟧` if `⟦a⟧ = ⟦a'⟧`. -/
def instCongr (ha : IsTm (ctx Γ) (den a) (den A)) (ha' : IsTm (ctx Γ) (den a') (den A))
    (e : FEq (ctx Γ) (den a) (den a')) (B : Raw) :
    FEq (ctx Γ) (den (B.inst a)) (den (B.inst a')) :=
  FEq.trans (instLemma ha B) (FEq.trans (comp_congrR _ (pair_congr (FEq.refl _ _) e))
    (FEq.symm (instLemma ha' B)))
end

/-- **The translation of derivations**, into the CwF. It is `none` outside the fragment. -/
def translate : {Γ : List Raw} → {j : J} → Der Γ j → Option (Sem Γ j)
  | _, _, .var (A := A) dA => do
    let ⟨hX, T⟩ ← translate dA
    let w := weakLemma hX T.ex A
    some ⟨(ext _ T.cty).ex, .of (T.cty.sub (p T.cty)) (FEq.symm w),
      ⟨(q T.cty).conv (FEq.symm w), rfl⟩⟩
  | _, _, .wk (j := j) dA dj => do
    let ⟨hX, T⟩ ← translate dA
    let ⟨_, sj⟩ ← translate dj
    some ⟨(ext _ T.cty).ex, SemF.reindex (p T.cty) _ (weakLemma hX T.ex) j sj⟩
  | _, _, .sub (j := j) dj da => do
    let ⟨_, sj⟩ ← translate dj
    let ⟨hX, T, a⟩ ← translate da
    let ha : IsTm _ _ _ := ⟨a.ex, a.mem⟩
    some ⟨hX, SemF.reindex (instH T ha) _ (instLemma ha) j sj⟩
  | _, _, .rflTy dA => do
    let ⟨hX, T⟩ ← translate dA
    some ⟨hX, T, T, FEq.refl _ _⟩
  | _, _, .symTy d => do
    let ⟨hX, T, T', e⟩ ← translate d
    some ⟨hX, T', T, FEq.symm e⟩
  | _, _, .trTy d d' => do
    let ⟨hX, T, T₁, e⟩ ← translate d
    let ⟨_, T₂, T', e'⟩ ← translate d'
    let e := STy.eqv T T₁ e
    let e' := STy.eqv T₂ T' e'
    some ⟨hX, T.canon, T'.canon, FEq.trans e e'⟩
  | _, _, .rfl d => do
    let ⟨hX, T, a⟩ ← translate d
    some ⟨hX, T, a, a, FEq.refl _ _⟩
  | _, _, .sym d => do
    let ⟨hX, T, a, b, e⟩ ← translate d
    some ⟨hX, T, b, a, FEq.symm e⟩
  | _, _, .tr d d' => do
    let ⟨hX, T, a, b, e⟩ ← translate d
    let ⟨_, _, b', c, e'⟩ ← translate d'
    let e := STm.eqv a b e
    let e' := STm.eqv b' c e'
    some ⟨hX, T.canon, a.canon T, c.canon T, FEq.trans e e'⟩
  | _, _, .conv d dAB => do
    let ⟨hX, T, a⟩ ← translate d
    let ⟨_, T₁, T', e⟩ ← translate dAB
    let e := STy.eqv T₁ T' e
    some ⟨hX, T'.canon, (a.canon T).conv (T' := T'.canon) e⟩
  | _, _, .convEq d dAB => do
    let ⟨hX, T, a, b, e⟩ ← translate d
    let ⟨_, T₁, T', eAB⟩ ← translate dAB
    let eAB := STy.eqv T₁ T' eAB
    let e := STm.eqv a b e
    some ⟨hX, T'.canon, (a.canon T).conv (T' := T'.canon) eAB, (b.canon T).conv (T' := T'.canon) eAB,
      e⟩
  | _, _, .congTy (B := B) dB da da' de => do
    let ⟨_, TB⟩ ← translate dB
    let ⟨hX, T, a⟩ ← translate da
    let ⟨_, _, a'⟩ ← translate da'
    let ⟨_, _, e₁, e₂, e⟩ ← translate de
    let ha : IsTm _ _ _ := ⟨a.ex, a.mem⟩
    let ha' : IsTm _ _ _ := ⟨a'.ex, a'.mem⟩
    some ⟨hX, TB.sub (instH T ha) (instLemma ha B), TB.sub (instH T ha') (instLemma ha' B),
      instCongr ha ha' (STm.eqv e₁ e₂ e) B⟩
  | _, _, .cong (B := B) (t := t) dt da da' de => do
    let ⟨_, TB, b⟩ ← translate dt
    let ⟨hX, T, a⟩ ← translate da
    let ⟨_, _, a'⟩ ← translate da'
    let ⟨_, _, e₁, e₂, e⟩ ← translate de
    let ha : IsTm _ _ _ := ⟨a.ex, a.mem⟩
    let ha' : IsTm _ _ _ := ⟨a'.ex, a'.mem⟩
    let e := STm.eqv e₁ e₂ e
    let σ := instH T ha
    let σ' := instH T ha'
    some ⟨hX, TB.sub σ (instLemma ha B), STm.sub σ (instLemma ha B) (instLemma ha t) TB b,
      (STm.sub σ' (instLemma ha' B) (instLemma ha' t) TB b).conv (T' := TB.sub σ (instLemma ha B))
        (FEq.symm (instCongr ha ha' e B)),
      instCongr ha ha' e t⟩
  | _, _, .univ => some ⟨unit.ex, ⟨U _, rfl⟩⟩
  | _, _, .el d => do
    let ⟨hX, _, a⟩ ← translate d
    some ⟨hX, ⟨El ⟨_, a.ex, a.mem⟩, rfl⟩⟩
  | _, _, .elEq d => do
    let ⟨hX, _, a, b, e⟩ ← translate d
    let e := STm.eqv a b e
    some ⟨hX, ⟨El ⟨_, a.ex, a.mem⟩, rfl⟩, ⟨El ⟨_, b.ex, b.mem⟩, rfl⟩, e⟩
  | _, _, .empty => some ⟨unit.ex, ⟨U _, rfl⟩, ⟨emptyU _, rfl⟩⟩
  | _, _, .abort dC dt => do
    let ⟨hX, TC⟩ ← translate dC
    let ⟨_, _, t⟩ ← translate dt
    some ⟨hX, TC, ⟨abort TC.ty ⟨_, t.ex, t.mem⟩, rfl⟩⟩
  | _, _, .unit => some ⟨unit.ex, ⟨U _, rfl⟩, ⟨unitU _, rfl⟩⟩
  | _, _, .star => some ⟨unit.ex, ⟨Unit _, rfl⟩, ⟨star _, rfl⟩⟩
  | _, _, .unitEta d => do
    let ⟨hX, T, a⟩ ← translate d
    some ⟨hX, T.canon, a.canon T, ⟨⟨_, (star _).ex, (star _).mem⟩, rfl⟩, unit_eta a.ex a.mem⟩
  | _, _, .pi dA dB => do
    let ⟨hX, TA⟩ ← translate dA
    let ⟨_, TB⟩ ← translate dB
    some ⟨hX, ⟨Pi TA.cty TB.over, rfl⟩⟩
  | _, _, .piEq dA dB => do
    let ⟨hX, TA, TA', eA⟩ ← translate dA
    let ⟨_, TB, TB', eB⟩ ← translate dB
    let eA := STy.eqv TA TA' eA
    let eB := STy.eqv TB TB' eB
    let T := Pi TA.cty TB.over
    let e := pi_congr hX TA.ex eA eB
    some ⟨hX, ⟨T, rfl⟩, .of T e, e⟩
  | _, _, .lam dA dt => do
    let ⟨hX, TA⟩ ← translate dA
    let ⟨_, TB, t⟩ ← translate dt
    some ⟨hX, ⟨Pi TA.cty TB.over, rfl⟩, ⟨CwF.lam t.over, rfl⟩⟩
  | _, _, .lamEq dA dt => do
    let ⟨hX, TA, TA', eA⟩ ← translate dA
    let ⟨_, TB, t, t', et⟩ ← translate dt
    let eA := STy.eqv TA TA' eA
    let et := STm.eqv t t' et
    let l := CwF.lam (A := TA.cty) (B := TB.over) t.over
    let e := lam_congr hX TA.ex eA et
    some ⟨hX, ⟨Pi TA.cty TB.over, rfl⟩, ⟨l, rfl⟩,
      ⟨⟨_, Fun.congr e l.ex, l.mem.congr e⟩, rfl⟩, e⟩
  | _, _, .app (A := A) (B := B) dA dB df da => do
    let ⟨_, SA⟩ ← translate dA
    let ⟨_, SB⟩ ← translate dB
    let ⟨hX, _, f⟩ ← translate df
    let ⟨_, _, a⟩ ← translate da
    let TA : Ty (obj _ hX) := SA.over
    let TB : Ty (ext _ TA) := SB.over
    let a₀ : CwF.Tm _ TA := ⟨_, a.ex, a.mem⟩
    let f₀ : CwF.Tm _ (Pi TA TB) := ⟨_, f.ex, f.mem⟩
    let e := instLemma (A := A) ⟨a.ex, a.mem⟩ B
    some ⟨hX, .of (TB.sub (inst a₀)) (FEq.symm e), ⟨(CwF.app f₀ a₀).conv (FEq.symm e), rfl⟩⟩
  | _, _, .beta (B := B) (t := t) dt da => do
    let ⟨_, TB, b⟩ ← translate dt
    let ⟨hX, TA, a⟩ ← translate da
    let ha : IsTm _ _ _ := ⟨a.ex, a.mem⟩
    let σ := instH TA ha
    let l := CwF.lam (A := TA.cty) (B := TB.over) b.over
    let a₀ : CwF.Tm (obj _ hX) TA.cty := ⟨_, a.ex, a.mem⟩
    some ⟨hX, TB.sub σ (instLemma ha B),
      ⟨(CwF.app l a₀).conv (FEq.symm (instLemma ha B)), rfl⟩,
      STm.sub σ (instLemma ha B) (instLemma ha t) TB b,
      FEq.trans (pi_beta l.ex a₀.mem) (FEq.symm (instLemma ha t))⟩
  | _, _, .eta (A := A) (f := f) dA _ df => do
    let ⟨_, SA⟩ ← translate dA
    let ⟨hX, TP, b⟩ ← translate df
    let hA := SA.ex
    let e := pi_eta hX hA b.ex b.mem (weakLemma hX hA f)
    let e' := FEq.symm e
    some ⟨hX, TP.canon, ⟨⟨_, Fun.congr e' b.ex, b.mem.congr e'⟩, rfl⟩, b.canon TP, e⟩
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
  | .ty _, ⟨_, T⟩ => T.ex
  | .tm _ _, ⟨_, _, a⟩ => tmThm ⟨a.ex, a.mem⟩
  | .eqty _ _, ⟨_, T, T', e⟩ => eqtyThm T.ex (STy.eqv T T' e)
  | .eqtm _ _ _, ⟨_, _, a, b, e⟩ => eqtmThm ⟨a.ex, a.mem⟩ (STm.eqv a b e)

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
  | pi {Γ A B} {d : Der Γ (.ty A)} {d' : Der (A :: Γ) (.ty B)} :
      InFrag d → InFrag d' → InFrag (.pi d d')
  | piEq {Γ A A' B B'} {d : Der Γ (.eqty A A')} {d' : Der (A :: Γ) (.eqty B B')} :
      InFrag d → InFrag d' → InFrag (.piEq d d')
  | lam {Γ A B t} {d : Der Γ (.ty A)} {d' : Der (A :: Γ) (.tm t B)} :
      InFrag d → InFrag d' → InFrag (.lam d d')
  | lamEq {Γ A A' B t t'} {d : Der Γ (.eqty A A')} {d' : Der (A :: Γ) (.eqtm t t' B)} :
      InFrag d → InFrag d' → InFrag (.lamEq d d')
  | app {Γ A B f a} {dA : Der Γ (.ty A)} {dB : Der (A :: Γ) (.ty B)} {d : Der Γ (.tm f (.pi A B))}
      {d' : Der Γ (.tm a A)} : InFrag dA → InFrag dB → InFrag d → InFrag d' → InFrag (.app dA dB d d')
  | beta {Γ A B t a} {d : Der (A :: Γ) (.tm t B)} {d' : Der Γ (.tm a A)} :
      InFrag d → InFrag d' → InFrag (.beta d d')
  | eta {Γ A B f} {dA : Der Γ (.ty A)} {dB : Der (A :: Γ) (.ty B)} {d : Der Γ (.tm f (.pi A B))} :
      InFrag dA → InFrag dB → InFrag d → InFrag (.eta dA dB d)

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
  | convEq _ _ ih ih' | abort _ _ ih ih' | pi _ _ ih ih' | piEq _ _ ih ih' | lam _ _ ih ih'
  | lamEq _ _ ih ih' | beta _ _ ih ih' =>
    obtain ⟨_, h⟩ := ih
    obtain ⟨_, h'⟩ := ih'
    exact ⟨_, by simp only [translate, h, h']; rfl⟩
  | eta _ _ _ i1 _ i3 =>
    obtain ⟨_, h1⟩ := i1
    obtain ⟨_, h3⟩ := i3
    exact ⟨_, by simp only [translate, h1, h3]; rfl⟩
  | congTy _ _ _ _ i1 i2 i3 i4 | cong _ _ _ _ i1 i2 i3 i4 | app _ _ _ _ i1 i2 i3 i4 =>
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

/-- **The interpretation of the fragment.** A derivation of the fragment gives a ZFC proof of the
closed formula `judg Γ j`: the proof `proof d`, computed from `d`, checks. -/
theorem interpretation {Γ : List Raw} {j : J} {d : Der Γ j} (h : InFrag d) :
    Prf ZFC [] (judg Γ j) := by
  obtain ⟨t, _, ht⟩ := proof_check h
  exact check_sound ht

end TTinZFC.Model
