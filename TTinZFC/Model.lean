import TTinZFC.W
import TTinZFC.TT
/-!
# The interpretation of the type theory in the category with families

Raw terms and contexts are interpreted by formulas, built from exactly the formulas of the CwF
operations (`den`, `ctx`). Variable `i` is `snd(fst^i γ)`: `q` reindexed `i` times along `p`.

The meaning of a derivation (`Sem`) is data of the category with families `CwF.sets`: an object
with formula `⟦Γ⟧`, and types and terms of the CwF whose formulas are `⟦A⟧` and `⟦t⟧`.
`translate` computes it by recursion on the derivation, with the operations of the CwF (`ext`,
`p`, `q`, `pair`, reindexing, `conv`, `El`, `abort`, `⋆`), and `Sem.toThm` gives a ZFC theorem of
the closed formula `judg Γ j`. For `Γ ⊢ t : A` it is
`∀u. GU(u) → ∀γ ∈ ⟦Γ⟧. ∃y. (⟦t⟧(γ, y) ∧ ∀y'. ⟦t⟧(γ, y') → y' = y) ∧ y ∈ ⟦A⟧(γ)`: exactly one
`y` with `⟦t⟧(γ, y)`, and it is in `⟦A⟧(γ)`. For `A ≡ B` and `t ≡ s : A`, both sides have exactly
one value, and it is the same. `proof` gives the proof term, and `interpretation` the theorem.

The substitution lemma (`instLemma`) and the weakening lemma (`weakLemma`) say that the formula of
`t[a]` (of `t` weakened) and the reindexing of the formula of `t` along `⟨id, a⟩` (along `p`) have
the same values.

The type `0` is interpreted by `∅`, so a closed term of `0` gives a ZFC proof that there is no
universe (`noUniverse`). Hence `0` has no closed term if ZFC with a universe is consistent
(`consistency`).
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
  | .sig A B => sigF (den A) (den B)
  | .pair a b => pairF (den a) (den b)
  | .fst p => compF pF (den p)
  | .snd p => compF qF (den p)
  | .id _ a b => compF IdOp (pairF (den a) (den b))
  | .refl => EmpF
  | .abort _ => BotF
  | .bool => BoolF
  | .tt => OneF
  | .ff => EmpF
  | .ite c t e => IteF (den c) (den t) (den e)
  | .prop => BoolF
  | .plift p => den p
  | .all A P => allF (den A) (den P)
  | .allI _ => EmpF
  | .allE _ _ => EmpF
  | .exf _ => BotF
  | .W A B => wF (den A) (den B)
  | .sup a f => supF (den a) (den f)
  | .wrec A B d w => recF (den A) (den B) (den d) (den w)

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
  | .sig A B => op_sub SigOp (lam_sub hσ (renLemma P σ r hσ hr A)
      (renLemma (upC P) (upS σ) (Fml.up r) (upS_fun hσ) (liftRen hσ hr) B))
  | .pair a b => pair_sub hσ (renLemma P σ r hσ hr a) (renLemma P σ r hσ hr b)
  | .fst p => op_sub pF (renLemma P σ r hσ hr p)
  | .snd p => op_sub qF (renLemma P σ r hσ hr p)
  | .id _ a b => op_sub IdOp (pair_sub hσ (renLemma P σ r hσ hr a) (renLemma P σ r hσ hr b))
  | .ite c t e => ite_sub hσ (renLemma P σ r hσ hr c) (renLemma P σ r hσ hr t)
      (renLemma P σ r hσ hr e)
  | .plift p => renLemma P σ r hσ hr p
  | .all A Q => op_sub AllOp (lam_sub hσ (renLemma P σ r hσ hr A)
      (renLemma (upC P) (upS σ) (Fml.up r) (upS_fun hσ) (liftRen hσ hr) Q))
  | .W A B => op_sub WOp (lam_sub hσ (renLemma P σ r hσ hr A)
      (renLemma (upC P) (upS σ) (Fml.up r) (upS_fun hσ) (liftRen hσ hr) B))
  | .sup a f => op_sub SupOp (pair_sub hσ (renLemma P σ r hσ hr a) (renLemma P σ r hσ hr f))
  | .wrec A B d w => rec_sub hσ (renLemma P σ r hσ hr A)
      (renLemma (upC P) (upS σ) (Fml.up r) (upS_fun hσ) (liftRen hσ hr) B)
      (renLemma (upC (upC (upC P))) (upS (upS (upS σ))) (Fml.up (Fml.up (Fml.up r)))
        (upS_fun (upS_fun (upS_fun hσ)))
        (liftRen (upS_fun (upS_fun hσ)) (liftRen (upS_fun hσ) (liftRen hσ hr))) d)
      (renLemma P σ r hσ hr w)
  | .univ | .empty | .unit | .star | .refl | .abort _ | .bool | .tt | .ff | .prop | .allI _
  | .allE _ _ | .exf _ => FEq.symm (const_sub _ hσ)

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
  | .sig A B => op_sub SigOp (lam_sub hσ (subLemma P σ s hσ hs A)
      (subLemma (upC P) (upS σ) (TTinZFC.Tm.ups s) (upS_fun hσ) (liftSub hσ hs) B))
  | .pair a b => pair_sub hσ (subLemma P σ s hσ hs a) (subLemma P σ s hσ hs b)
  | .fst p => op_sub pF (subLemma P σ s hσ hs p)
  | .snd p => op_sub qF (subLemma P σ s hσ hs p)
  | .id _ a b => op_sub IdOp (pair_sub hσ (subLemma P σ s hσ hs a) (subLemma P σ s hσ hs b))
  | .ite c t e => ite_sub hσ (subLemma P σ s hσ hs c) (subLemma P σ s hσ hs t)
      (subLemma P σ s hσ hs e)
  | .plift p => subLemma P σ s hσ hs p
  | .all A Q => op_sub AllOp (lam_sub hσ (subLemma P σ s hσ hs A)
      (subLemma (upC P) (upS σ) (TTinZFC.Tm.ups s) (upS_fun hσ) (liftSub hσ hs) Q))
  | .W A B => op_sub WOp (lam_sub hσ (subLemma P σ s hσ hs A)
      (subLemma (upC P) (upS σ) (TTinZFC.Tm.ups s) (upS_fun hσ) (liftSub hσ hs) B))
  | .sup a f => op_sub SupOp (pair_sub hσ (subLemma P σ s hσ hs a) (subLemma P σ s hσ hs f))
  | .wrec A B d w => rec_sub hσ (subLemma P σ s hσ hs A)
      (subLemma (upC P) (upS σ) (TTinZFC.Tm.ups s) (upS_fun hσ) (liftSub hσ hs) B)
      (subLemma (upC (upC (upC P))) (upS (upS (upS σ)))
        (TTinZFC.Tm.ups (TTinZFC.Tm.ups (TTinZFC.Tm.ups s))) (upS_fun (upS_fun (upS_fun hσ)))
        (liftSub (upS_fun (upS_fun hσ)) (liftSub (upS_fun hσ) (liftSub hσ hs))) d)
      (subLemma P σ s hσ hs w)
  | .univ | .empty | .unit | .star | .refl | .abort _ | .bool | .tt | .ff | .prop | .allI _
  | .allE _ _ | .exf _ => FEq.symm (const_sub _ hσ)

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

/-! ### The context of the step of `wrec`

Its types are equal to the formulas of `W.lean`: `B → W` is `Π B W[p][p]` (`weakLemma`), and
`Π b : B. C(f b)` is `Π B[p] C[subF]` (`subLemma`, at `⟨p³, app(var 1, var 0)⟩`). The type of the
step is `C[supH]` (`subLemma`, at `⟨p³, sup(var 2, var 1)⟩`). -/

section
variable {Γ : List Raw} {A B C : Raw}

/-- `Γ, x : A, f : B → W`. -/
def wfCtx (hX : Def (ctx Γ)) (hA : Fun (ctx Γ) (den A)) (hB : Fun (ctx (A :: Γ)) (den B)) :
    WF (ctx Γ) (den A) (den B) (den (.pi B (TTinZFC.Tm.W A B).wk.wk)) :=
  ⟨hX, hA, hB, CwF.pi_congr (ext_def hX hA) hB (FEq.refl _ _)
    (FEq.trans (weakLemma (Γ := A :: Γ) (ext_def hX hA) hB (TTinZFC.Tm.W A B).wk)
      (comp_congrL (weakLemma hX hA (.W A B)) (p_into (ext_def hX hA) hB)))⟩

/-- `B[p]` over `Γ, x : A, f : B → W`. -/
def wfB (hX : Def (ctx Γ)) (hA : Fun (ctx Γ) (den A)) (hB : Fun (ctx (A :: Γ)) (den B)) :
    FEq (ctx (.pi B (TTinZFC.Tm.W A B).wk.wk :: A :: Γ)) (den B.wk) (compF (den B) pF) :=
  weakLemma (Γ := A :: Γ) (wfCtx hX hA hB).hX1 (wfCtx hX hA hB).hFW B
def wfBfun (hX : Def (ctx Γ)) (hA : Fun (ctx Γ) (den A)) (hB : Fun (ctx (A :: Γ)) (den B)) :
    Fun (ctx (.pi B (TTinZFC.Tm.W A B).wk.wk :: A :: Γ)) (den B.wk) :=
  Fun.congr (FEq.symm (wfB hX hA hB))
    (comp_fun (p_fun (wfCtx hX hA hB).hX1 (wfCtx hX hA hB).hFW)
      (p_into (wfCtx hX hA hB).hX1 (wfCtx hX hA hB).hFW) hB)

/-- `Γ, x : A, f : B → W, h : Π b : B. C(f b)`. -/
def whCtx (hX : Def (ctx Γ)) (hA : Fun (ctx Γ) (den A)) (hB : Fun (ctx (A :: Γ)) (den B))
    (hC : Fun (ctx (.W A B :: Γ)) (den C)) :
    WH (ctx Γ) (den A) (den B) (den C) (den (.pi B (TTinZFC.Tm.W A B).wk.wk))
      (den (.pi B.wk C.atSub)) :=
  let S := wfCtx hX hA hB
  let hBw := wfBfun hX hA hB
  let eBw := wfB hX hA hB
  let happ := S.app_fun2 hBw eBw
  { S with
    hC := hC
    eFH := CwF.pi_congr S.hX2 hBw eBw (subLemma _ subF
      (cons (.app (.var 1) (.var 0)) fun n => .var (n + 3)) (S.subF_fun hBw eBw) (fun
      | 0 => FEq.symm (q_pair (S.rho3_fun2 hBw eBw))
      | i + 1 => var3_sub (t := varF i) happ (p_into S.hX2 hBw)) C) }

/-- The type of the step is `C[supH]`. -/
def whSup (hX : Def (ctx Γ)) (hA : Fun (ctx Γ) (den A)) (hB : Fun (ctx (A :: Γ)) (den B))
    (hC : Fun (ctx (.W A B :: Γ)) (den C)) :
    FEq (ctx (TTinZFC.Tm.stepCtx A B C Γ)) (den C.atSup) (compF (den C) supH) :=
  let S := whCtx hX hA hB hC
  subLemma _ supH (cons (.sup (.var 2) (.var 1)) fun n => .var (n + 3))
    (pair_fun S.rho3_fun3 S.supc_fun3) (fun
    | 0 => FEq.symm (q_pair S.rho3_fun3)
    | i + 1 => var3_sub (t := varF i) S.supc_fun3 (p_into S.hX2 S.hFH)) C
end

/-- **The translation of derivations**, into the CwF. -/
def translate : {Γ : List Raw} → {j : J} → Der Γ j → Sem Γ j
  | _, _, .var (A := A) dA =>
    let ⟨hX, T⟩ := translate dA
    let w := weakLemma hX T.ex A
    ⟨(ext _ T.cty).ex, .of (T.cty.sub (p T.cty)) (FEq.symm w),
      ⟨(q T.cty).conv (FEq.symm w), rfl⟩⟩
  | _, _, .wk (j := j) dA dj =>
    let ⟨hX, T⟩ := translate dA
    let ⟨_, sj⟩ := translate dj
    ⟨(ext _ T.cty).ex, SemF.reindex (p T.cty) _ (weakLemma hX T.ex) j sj⟩
  | _, _, .sub (j := j) dj da =>
    let ⟨_, sj⟩ := translate dj
    let ⟨hX, T, a⟩ := translate da
    let ha : IsTm _ _ _ := ⟨a.ex, a.mem⟩
    ⟨hX, SemF.reindex (instH T ha) _ (instLemma ha) j sj⟩
  | _, _, .rflTy dA =>
    let ⟨hX, T⟩ := translate dA
    ⟨hX, T, T, FEq.refl _ _⟩
  | _, _, .symTy d =>
    let ⟨hX, T, T', e⟩ := translate d
    ⟨hX, T', T, FEq.symm e⟩
  | _, _, .trTy d d' =>
    let ⟨hX, T, T₁, e⟩ := translate d
    let ⟨_, T₂, T', e'⟩ := translate d'
    let e := STy.eqv T T₁ e
    let e' := STy.eqv T₂ T' e'
    ⟨hX, T.canon, T'.canon, FEq.trans e e'⟩
  | _, _, .rfl d =>
    let ⟨hX, T, a⟩ := translate d
    ⟨hX, T, a, a, FEq.refl _ _⟩
  | _, _, .sym d =>
    let ⟨hX, T, a, b, e⟩ := translate d
    ⟨hX, T, b, a, FEq.symm e⟩
  | _, _, .tr d d' =>
    let ⟨hX, T, a, b, e⟩ := translate d
    let ⟨_, _, b', c, e'⟩ := translate d'
    let e := STm.eqv a b e
    let e' := STm.eqv b' c e'
    ⟨hX, T.canon, a.canon T, c.canon T, FEq.trans e e'⟩
  | _, _, .conv d dAB =>
    let ⟨hX, T, a⟩ := translate d
    let ⟨_, T₁, T', e⟩ := translate dAB
    let e := STy.eqv T₁ T' e
    ⟨hX, T'.canon, (a.canon T).conv (T' := T'.canon) e⟩
  | _, _, .convEq d dAB =>
    let ⟨hX, T, a, b, e⟩ := translate d
    let ⟨_, T₁, T', eAB⟩ := translate dAB
    let eAB := STy.eqv T₁ T' eAB
    let e := STm.eqv a b e
    ⟨hX, T'.canon, (a.canon T).conv (T' := T'.canon) eAB, (b.canon T).conv (T' := T'.canon) eAB,
      e⟩
  | _, _, .congTy (B := B) dB da da' de =>
    let ⟨_, TB⟩ := translate dB
    let ⟨hX, T, a⟩ := translate da
    let ⟨_, _, a'⟩ := translate da'
    let ⟨_, _, e₁, e₂, e⟩ := translate de
    let ha : IsTm _ _ _ := ⟨a.ex, a.mem⟩
    let ha' : IsTm _ _ _ := ⟨a'.ex, a'.mem⟩
    ⟨hX, TB.sub (instH T ha) (instLemma ha B), TB.sub (instH T ha') (instLemma ha' B),
      instCongr ha ha' (STm.eqv e₁ e₂ e) B⟩
  | _, _, .cong (B := B) (t := t) dt da da' de =>
    let ⟨_, TB, b⟩ := translate dt
    let ⟨hX, T, a⟩ := translate da
    let ⟨_, _, a'⟩ := translate da'
    let ⟨_, _, e₁, e₂, e⟩ := translate de
    let ha : IsTm _ _ _ := ⟨a.ex, a.mem⟩
    let ha' : IsTm _ _ _ := ⟨a'.ex, a'.mem⟩
    let e := STm.eqv e₁ e₂ e
    let σ := instH T ha
    let σ' := instH T ha'
    ⟨hX, TB.sub σ (instLemma ha B), STm.sub σ (instLemma ha B) (instLemma ha t) TB b,
      (STm.sub σ' (instLemma ha' B) (instLemma ha' t) TB b).conv (T' := TB.sub σ (instLemma ha B))
        (FEq.symm (instCongr ha ha' e B)),
      instCongr ha ha' e t⟩
  | _, _, .univ => ⟨unit.ex, ⟨U _, rfl⟩⟩
  | _, _, .el d =>
    let ⟨hX, _, a⟩ := translate d
    ⟨hX, ⟨El ⟨_, a.ex, a.mem⟩, rfl⟩⟩
  | _, _, .elEq d =>
    let ⟨hX, _, a, b, e⟩ := translate d
    let e := STm.eqv a b e
    ⟨hX, ⟨El ⟨_, a.ex, a.mem⟩, rfl⟩, ⟨El ⟨_, b.ex, b.mem⟩, rfl⟩, e⟩
  | _, _, .empty => ⟨unit.ex, ⟨U _, rfl⟩, ⟨emptyU _, rfl⟩⟩
  | _, _, .abort dC dt =>
    let ⟨hX, TC⟩ := translate dC
    let ⟨_, _, t⟩ := translate dt
    ⟨hX, TC, ⟨abort TC.ty ⟨_, t.ex, t.mem⟩, rfl⟩⟩
  | _, _, .unit => ⟨unit.ex, ⟨U _, rfl⟩, ⟨unitU _, rfl⟩⟩
  | _, _, .star => ⟨unit.ex, ⟨Unit _, rfl⟩, ⟨star _, rfl⟩⟩
  | _, _, .unitEta d =>
    let ⟨hX, T, a⟩ := translate d
    ⟨hX, T.canon, a.canon T, ⟨⟨_, (star _).ex, (star _).mem⟩, rfl⟩, unit_eta a.ex a.mem⟩
  | _, _, .pi dA dB =>
    let ⟨hX, TA⟩ := translate dA
    let ⟨_, TB⟩ := translate dB
    ⟨hX, ⟨Pi TA.cty TB.over, rfl⟩⟩
  | _, _, .piU dA dB =>
    let ⟨hX, _, a⟩ := translate dA
    let ⟨_, _, b⟩ := translate dB
    ⟨hX, ⟨U _, rfl⟩, ⟨⟨_, pi_fun hX a.ex b.ex, pi_intoU hX a.ex a.mem b.ex b.mem⟩, rfl⟩⟩
  | _, _, .piEq dA dB =>
    let ⟨hX, TA, TA', eA⟩ := translate dA
    let ⟨_, TB, TB', eB⟩ := translate dB
    let eA := STy.eqv TA TA' eA
    let eB := STy.eqv TB TB' eB
    let T := Pi TA.cty TB.over
    let e := pi_congr hX TA.ex eA eB
    ⟨hX, ⟨T, rfl⟩, .of T e, e⟩
  | _, _, .lam dA dt =>
    let ⟨hX, TA⟩ := translate dA
    let ⟨_, TB, t⟩ := translate dt
    ⟨hX, ⟨Pi TA.cty TB.over, rfl⟩, ⟨CwF.lam t.over, rfl⟩⟩
  | _, _, .lamEq dA dt =>
    let ⟨hX, TA, TA', eA⟩ := translate dA
    let ⟨_, TB, t, t', et⟩ := translate dt
    let eA := STy.eqv TA TA' eA
    let et := STm.eqv t t' et
    let l := CwF.lam (A := TA.cty) (B := TB.over) t.over
    let e := lam_congr hX TA.ex eA et
    ⟨hX, ⟨Pi TA.cty TB.over, rfl⟩, ⟨l, rfl⟩,
      ⟨⟨_, Fun.congr e l.ex, l.mem.congr e⟩, rfl⟩, e⟩
  | _, _, .app (A := A) (B := B) dA dB df da =>
    let ⟨_, SA⟩ := translate dA
    let ⟨_, SB⟩ := translate dB
    let ⟨hX, _, f⟩ := translate df
    let ⟨_, _, a⟩ := translate da
    let TA : Ty (obj _ hX) := SA.over
    let TB : Ty (ext _ TA) := SB.over
    let a₀ : CwF.Tm _ TA := ⟨_, a.ex, a.mem⟩
    let f₀ : CwF.Tm _ (Pi TA TB) := ⟨_, f.ex, f.mem⟩
    let e := instLemma (A := A) ⟨a.ex, a.mem⟩ B
    ⟨hX, .of (TB.sub (inst a₀)) (FEq.symm e), ⟨(CwF.app f₀ a₀).conv (FEq.symm e), rfl⟩⟩
  | _, _, .beta (B := B) (t := t) dt da =>
    let ⟨_, TB, b⟩ := translate dt
    let ⟨hX, TA, a⟩ := translate da
    let ha : IsTm _ _ _ := ⟨a.ex, a.mem⟩
    let σ := instH TA ha
    let l := CwF.lam (A := TA.cty) (B := TB.over) b.over
    let a₀ : CwF.Tm (obj _ hX) TA.cty := ⟨_, a.ex, a.mem⟩
    ⟨hX, TB.sub σ (instLemma ha B),
      ⟨(CwF.app l a₀).conv (FEq.symm (instLemma ha B)), rfl⟩,
      STm.sub σ (instLemma ha B) (instLemma ha t) TB b,
      FEq.trans (pi_beta l.ex a₀.mem) (FEq.symm (instLemma ha t))⟩
  | _, _, .eta (A := A) (f := f) dA _ df =>
    let ⟨_, SA⟩ := translate dA
    let ⟨hX, TP, b⟩ := translate df
    let hA := SA.ex
    let e := pi_eta hX hA b.ex b.mem (weakLemma hX hA f)
    let e' := FEq.symm e
    ⟨hX, TP.canon, ⟨⟨_, Fun.congr e' b.ex, b.mem.congr e'⟩, rfl⟩, b.canon TP, e⟩
  | _, _, .sig dA dB =>
    let ⟨hX, TA⟩ := translate dA
    let ⟨_, TB⟩ := translate dB
    ⟨hX, ⟨Sig TA.cty TB.over, rfl⟩⟩
  | _, _, .sigU dA dB =>
    let ⟨hX, _, a⟩ := translate dA
    let ⟨_, _, b⟩ := translate dB
    ⟨hX, ⟨U _, rfl⟩, ⟨⟨_, sig_fun hX a.ex b.ex, sig_intoU hX a.ex a.mem b.ex b.mem⟩, rfl⟩⟩
  | _, _, .sigEq dA dB =>
    let ⟨hX, TA, TA', eA⟩ := translate dA
    let ⟨_, TB, TB', eB⟩ := translate dB
    let eA := STy.eqv TA TA' eA
    let eB := STy.eqv TB TB' eB
    let T := Sig TA.cty TB.over
    let e : FEq _ T.fml (sigF (den _) (den _)) := comp_congrR SigOp (lam_congr hX TA.ex eA eB)
    ⟨hX, ⟨T, rfl⟩, .of T e, e⟩
  | _, _, .pair (B := B) dB da db =>
    let ⟨_, SB⟩ := translate dB
    let ⟨hX, TA, a⟩ := translate da
    let ⟨_, _, b⟩ := translate db
    let e := instLemma ⟨a.ex, a.mem⟩ B
    let T := Sig TA.cty SB.over
    ⟨hX, ⟨T, rfl⟩, ⟨⟨_, pair_fun a.ex b.ex, pair_intoSig a.ex a.mem (b.mem.congrTy e) T.ex⟩, rfl⟩⟩
  | _, _, .fst dA _ dp =>
    let ⟨_, SA⟩ := translate dA
    let ⟨hX, _, p⟩ := translate dp
    ⟨hX, SA.canon, ⟨⟨_, fst_fun p.ex p.mem, fst_into p.mem⟩, rfl⟩⟩
  | _, _, .snd (B := B) dA dB dp =>
    let ⟨_, SA⟩ := translate dA
    let ⟨_, SB⟩ := translate dB
    let ⟨hX, _, p⟩ := translate dp
    let TA : Ty (obj _ hX) := SA.over
    let TB : Ty (ext _ TA) := SB.over
    let f₀ : CwF.Tm _ TA := ⟨_, fst_fun p.ex p.mem, fst_into p.mem⟩
    let e := instLemma ⟨f₀.ex, f₀.mem⟩ B
    ⟨hX, .of (TB.sub (inst f₀)) (FEq.symm e),
      ⟨⟨_, snd_fun p.ex p.mem, (snd_into p.mem).congrTy (FEq.symm e)⟩, rfl⟩⟩
  | _, _, .fstB _ da db =>
    let ⟨hX, T, a⟩ := translate da
    let ⟨_, _, b⟩ := translate db
    let e := p_pair (σ := den _) b.ex
    ⟨hX, T.canon, ⟨⟨_, Fun.congr (FEq.symm e) a.ex, a.mem.congr (FEq.symm e)⟩, rfl⟩, a.canon T, e⟩
  | _, _, .sndB _ da db =>
    let ⟨_, _, a⟩ := translate da
    let ⟨hX, T, b⟩ := translate db
    let e := q_pair (a := den _) a.ex
    ⟨hX, T.canon, ⟨⟨_, Fun.congr (FEq.symm e) b.ex, b.mem.congr (FEq.symm e)⟩, rfl⟩, b.canon T, e⟩
  | _, _, .sigEta _ _ dp =>
    let ⟨hX, T, p⟩ := translate dp
    let e := sig_eta p.ex p.mem
    ⟨hX, T.canon, ⟨⟨_, Fun.congr (FEq.symm e) p.ex, p.mem.congr (FEq.symm e)⟩, rfl⟩, p.canon T, e⟩
  | _, _, .id _ da db =>
    let ⟨hX, _, a⟩ := translate da
    let ⟨_, _, b⟩ := translate db
    ⟨hX, ⟨⟨_, op_fun IdOp_op (pair_fun a.ex b.ex)⟩, rfl⟩⟩
  | _, _, .idU _ da db =>
    let ⟨hX, _, a⟩ := translate da
    let ⟨_, _, b⟩ := translate db
    ⟨hX, ⟨U _, rfl⟩, ⟨⟨_, op_fun IdOp_op (pair_fun a.ex b.ex), id_intoU _⟩, rfl⟩⟩
  | _, _, .idEq _ da db =>
    let ⟨hX, _, a, a', ea⟩ := translate da
    let ⟨_, _, b, b', eb⟩ := translate db
    let ea := STm.eqv a a' ea
    let eb := STm.eqv b b' eb
    ⟨hX, ⟨⟨_, op_fun IdOp_op (pair_fun a.ex b.ex)⟩, rfl⟩,
      ⟨⟨_, op_fun IdOp_op (pair_fun a'.ex b'.ex)⟩, rfl⟩, comp_congrR IdOp (pair_congr ea eb)⟩
  | _, _, .refl da =>
    let ⟨hX, _, a⟩ := translate da
    ⟨hX, ⟨⟨_, op_fun IdOp_op (pair_fun a.ex a.ex)⟩, rfl⟩, ⟨⟨_, Emp_fun _, refl_into a.ex⟩, rfl⟩⟩
  | _, _, .reflect dp da db =>
    let ⟨_, _, q⟩ := translate dp
    let ⟨hX, T, a⟩ := translate da
    let ⟨_, _, b⟩ := translate db
    ⟨hX, T.canon, a.canon T, b.canon T, id_reflect a.ex b.ex q.ex q.mem⟩
  | _, _, .uip dp =>
    let ⟨hX, T, q⟩ := translate dp
    let e := id_uip q.ex q.mem
    ⟨hX, T.canon, q.canon T, ⟨⟨_, Fun.congr e q.ex, q.mem.congr e⟩, rfl⟩, e⟩
  | _, _, .bool => ⟨unit.ex, ⟨U _, rfl⟩, ⟨BoolT.U _, rfl⟩⟩
  | _, _, .tt => ⟨unit.ex, ⟨BoolT _, rfl⟩, ⟨BoolT.tt _, rfl⟩⟩
  | _, _, .ff => ⟨unit.ex, ⟨BoolT _, rfl⟩, ⟨BoolT.ff _, rfl⟩⟩
  | _, _, .ite (C := C) dC dc dt de =>
    let ⟨_, SC⟩ := translate dC
    let ⟨hX, _, c⟩ := translate dc
    let ⟨_, _, t⟩ := translate dt
    let ⟨_, _, e⟩ := translate de
    let TC : Ty (ext (obj _ hX) (BoolT _)) := SC.over
    let c₀ : CwF.Tm _ (BoolT _) := ⟨_, c.ex, c.mem⟩
    let et := instLemma (a := .tt) (A := .bool) ⟨One_fun _, tt_into _⟩ C
    let ee := instLemma (a := .ff) (A := .bool) ⟨Emp_fun _, ff_into _⟩ C
    let ec := instLemma (A := .bool) ⟨c.ex, c.mem⟩ C
    let t₀ : CwF.Tm _ (TC.sub (inst (BoolT.tt _))) := ⟨_, t.ex, t.mem.congrTy et⟩
    let e₀ : CwF.Tm _ (TC.sub (inst (BoolT.ff _))) := ⟨_, e.ex, e.mem.congrTy ee⟩
    ⟨hX, .of (TC.sub (inst c₀)) (FEq.symm ec), ⟨(BoolT.ite c₀ t₀ e₀).conv (FEq.symm ec), rfl⟩⟩
  | _, _, .iteT _ dt de =>
    let ⟨hX, T, t⟩ := translate dt
    let ⟨_, _, e⟩ := translate de
    let r := ite_tt (P := In (ctx _)) (den _) (den _)
    ⟨hX, T.canon, ⟨⟨_, ite_fun (One_fun _) t.ex e.ex, t.mem.congr (FEq.symm r)⟩, rfl⟩,
      t.canon T, r⟩
  | _, _, .iteF _ dt de =>
    let ⟨_, _, t⟩ := translate dt
    let ⟨hX, T, e⟩ := translate de
    let r := ite_ff (P := In (ctx _)) (den _) (den _)
    ⟨hX, T.canon, ⟨⟨_, ite_fun (Emp_fun _) t.ex e.ex, e.mem.congr (FEq.symm r)⟩, rfl⟩,
      e.canon T, r⟩
  | _, _, .prop => ⟨unit.ex, ⟨U _, rfl⟩, ⟨PropT.U _, rfl⟩⟩
  | _, _, .plift dp =>
    let ⟨hX, _, p⟩ := translate dp
    ⟨hX, ⟨U _, rfl⟩, ⟨⟨_, p.ex, prop_intoU p.mem⟩, rfl⟩⟩
  | _, _, .all dA dP =>
    let ⟨hX, TA⟩ := translate dA
    let ⟨_, _, P⟩ := translate dP
    ⟨hX, ⟨PropT _, rfl⟩, ⟨⟨_, op_fun AllOp_op (lam_fun hX TA.ex P.ex), all_intoProp _⟩, rfl⟩⟩
  | _, _, .allEq dA dP =>
    let ⟨hX, TA, TA', eA⟩ := translate dA
    let ⟨_, _, P, P', eP⟩ := translate dP
    let eA := STy.eqv TA TA' eA
    let eP := STm.eqv P P' eP
    let l : CwF.Tm (obj _ hX) (PropT _) :=
      ⟨_, op_fun AllOp_op (lam_fun hX TA.ex P.ex), all_intoProp _⟩
    let e : FEq _ l.fml (allF (den _) (den _)) := comp_congrR AllOp (lam_congr hX TA.ex eA eP)
    ⟨hX, ⟨PropT _, rfl⟩, ⟨l, rfl⟩, ⟨⟨_, Fun.congr e l.ex, l.mem.congr e⟩, rfl⟩, e⟩
  | _, _, .allI dA dP dt =>
    let ⟨hX, TA⟩ := translate dA
    let ⟨_, _, P⟩ := translate dP
    let ⟨_, _, t⟩ := translate dt
    ⟨hX, ⟨⟨_, op_fun AllOp_op (lam_fun hX TA.ex P.ex)⟩, rfl⟩,
      ⟨⟨_, Emp_fun _, all_intro hX TA.ex P.ex P.mem t.ex t.mem⟩, rfl⟩⟩
  | _, _, .allE (P := P) dP dh da =>
    let ⟨_, _, SP⟩ := translate dP
    let ⟨_, _, k⟩ := translate dh
    let ⟨hX, TA, a⟩ := translate da
    let TP : Ty (ext (obj _ hX) TA.cty) := ⟨den P, SP.ex⟩
    let a₀ : CwF.Tm _ TA.cty := ⟨_, a.ex, a.mem⟩
    let e := instLemma ⟨a.ex, a.mem⟩ P
    ⟨hX, .of (TP.sub (inst a₀)) (FEq.symm e),
      ⟨⟨_, Emp_fun _, (all_elim hX TA.ex SP.ex k.ex k.mem a.ex a.mem).congrTy (FEq.symm e)⟩, rfl⟩⟩
  | _, _, .irr dp ds dt =>
    let ⟨_, _, p⟩ := translate dp
    let ⟨hX, T, s⟩ := translate ds
    let ⟨_, _, t⟩ := translate dt
    ⟨hX, T.canon, s.canon T, t.canon T, prop_irr p.mem s.ex s.mem t.ex t.mem⟩
  | _, _, .exf dh =>
    let ⟨hX, _, k⟩ := translate dh
    ⟨hX, ⟨Empty _, rfl⟩, ⟨abort (Empty _) ⟨_, k.ex, bot_empty k.mem⟩, rfl⟩⟩
  | _, _, .W dA dB =>
    let ⟨hX, TA⟩ := translate dA
    let ⟨_, TB⟩ := translate dB
    ⟨hX, ⟨WT TA.cty TB.over, rfl⟩⟩
  | _, _, .WU dA dB =>
    let ⟨hX, _, a⟩ := translate dA
    let ⟨_, _, b⟩ := translate dB
    ⟨hX, ⟨U _, rfl⟩, ⟨⟨_, W_fun hX a.ex b.ex, W_intoU hX a.ex a.mem b.ex b.mem⟩, rfl⟩⟩
  | _, _, .WEq dA dB =>
    let ⟨hX, TA, TA', eA⟩ := translate dA
    let ⟨_, TB, TB', eB⟩ := translate dB
    let eA := STy.eqv TA TA' eA
    let eB := STy.eqv TB TB' eB
    let T := WT TA.cty TB.over
    let e : FEq _ T.fml (wF (den _) (den _)) := comp_congrR WOp (lam_congr hX TA.ex eA eB)
    ⟨hX, ⟨T, rfl⟩, .of T e, e⟩
  | _, _, .sup (A := A) (B := B) dB da df =>
    let ⟨_, SB⟩ := translate dB
    let ⟨hX, TA, a⟩ := translate da
    let ⟨_, _, f⟩ := translate df
    let a₀ : CwF.Tm (obj _ hX) TA.cty := ⟨_, a.ex, a.mem⟩
    let TB : Ty (ext _ TA.cty) := SB.over
    let eBa := instLemma (A := A) ⟨a.ex, a.mem⟩ B
    let hBa := Fun.congr (FEq.symm eBa) (TB.sub (inst a₀)).ex
    let e := CwF.pi_congr hX hBa eBa (weakLemma hX hBa (.W A B))
    ⟨hX, ⟨WT TA.cty TB, rfl⟩, ⟨⟨_, sup_fun hX TA.ex SB.ex a.ex a.mem f.ex (f.mem.congrTy e),
      sup_into hX TA.ex SB.ex a.ex a.mem (f.mem.congrTy e)⟩, rfl⟩⟩
  | _, _, .wrec (A := A) (B := B) (C := C) dA dB dC dd dw =>
    let ⟨_, SA⟩ := translate dA
    let ⟨_, SB⟩ := translate dB
    let ⟨_, SC⟩ := translate dC
    let ⟨_, _, sd⟩ := translate dd
    let ⟨hX, _, sw⟩ := translate dw
    let S := whCtx hX SA.ex SB.ex SC.ex
    let hdm := sd.mem.congrTy (whSup hX SA.ex SB.ex SC.ex)
    let TW : Ty (obj _ hX) := ⟨wF (den A) (den B), W_fun hX SA.ex SB.ex⟩
    let TC : Ty (ext _ TW) := SC.over
    let w₀ : CwF.Tm _ TW := ⟨_, sw.ex, sw.mem⟩
    let ew := instLemma (A := .W A B) ⟨sw.ex, sw.mem⟩ C
    ⟨hX, .of (TC.sub (inst w₀)) (FEq.symm ew), ⟨⟨_, S.rec_fun sd.ex hdm sw.ex sw.mem,
      (S.rec_into sd.ex hdm sw.mem).congrTy (FEq.symm ew)⟩, rfl⟩⟩
  | _, _, .wrecEq (C := C) (w := w) dC dA dB dd de dw =>
    let ⟨_, SC⟩ := translate dC
    let ⟨_, TA, TA', eA⟩ := translate dA
    let ⟨_, TB, TB', eB⟩ := translate dB
    let ⟨_, _, sd⟩ := translate dd
    let ⟨_, _, e₁, e₂, ed⟩ := translate de
    let ⟨hX, _, sw⟩ := translate dw
    let eA := STy.eqv TA TA' eA
    let eB := STy.eqv TB TB' eB
    let ed := STm.eqv e₁ e₂ ed
    let S := whCtx hX TA.ex TB.ex SC.ex
    let hdm := sd.mem.congrTy (whSup hX TA.ex TB.ex SC.ex)
    let TW : Ty (obj _ hX) := ⟨wF (den _) (den _), W_fun hX TA.ex TB.ex⟩
    let TC : Ty (ext _ TW) := SC.over
    let w₀ : CwF.Tm _ TW := ⟨_, sw.ex, sw.mem⟩
    let ew := instLemma (A := .W _ _) ⟨sw.ex, sw.mem⟩ C
    let T : STy (obj _ hX) (C.inst w) := .of (TC.sub (inst w₀)) (FEq.symm ew)
    let l : CwF.Tm (obj _ hX) T.ty := ⟨_, S.rec_fun sd.ex hdm sw.ex sw.mem,
      (S.rec_into sd.ex hdm sw.mem).congrTy (FEq.symm ew)⟩
    let e := S.rec_eq sd.ex hdm ed eA eB sw.mem
    ⟨hX, T, ⟨l, rfl⟩, ⟨⟨_, Fun.congr e l.ex, l.mem.congr e⟩, rfl⟩, e⟩
  | _, _, .wrecB (Γ := Γ) (A := A) (B := B) (C := C) (d := d) (a := a) (f := f)
      dA dB dC dd da df =>
    let ⟨_, SA⟩ := translate dA
    let ⟨_, SB⟩ := translate dB
    let ⟨_, SC⟩ := translate dC
    let ⟨_, _, sd⟩ := translate dd
    let ⟨hX, _, sa⟩ := translate da
    let ⟨_, _, sf⟩ := translate df
    let S := whCtx hX SA.ex SB.ex SC.ex
    let hdm := sd.mem.congrTy (whSup hX SA.ex SB.ex SC.ex)
    -- `B[a]`, the type of `f`, and `sup a f`
    let TA : Ty (obj _ hX) := ⟨den A, SA.ex⟩
    let TB : Ty (ext _ TA) := SB.over
    let a₀ : CwF.Tm _ TA := ⟨_, sa.ex, sa.mem⟩
    let eBa := instLemma (A := A) ⟨sa.ex, sa.mem⟩ B
    let hBa := Fun.congr (FEq.symm eBa) (TB.sub (inst a₀)).ex
    let hfm := sf.mem.congrTy (CwF.pi_congr hX hBa eBa (weakLemma hX hBa (.W A B)))
    let hs := sup_fun hX SA.ex SB.ex sa.ex sa.mem sf.ex hfm
    let hsm := sup_into hX SA.ex SB.ex sa.ex sa.mem hfm
    let TW : Ty (obj _ hX) := ⟨wF (den A) (den B), W_fun hX SA.ex SB.ex⟩
    let TC : Ty (ext _ TW) := SC.over
    let s₀ : CwF.Tm _ TW := ⟨_, hs, hsm⟩
    let es := instLemma (A := .W A B) ⟨hs, hsm⟩ C
    let T : STy (obj _ hX) (C.inst (.sup a f)) := .of (TC.sub (inst s₀)) (FEq.symm es)
    let l : CwF.Tm (obj _ hX) T.ty := ⟨_, S.rec_fun sd.ex hdm hs hsm,
      (S.rec_into sd.ex hdm hsm).congrTy (FEq.symm es)⟩
    -- `A`, `B`, `d` and `f`, weakened along `p : Γ.B[a] → Γ`
    let P' := In (ctx (B.inst a :: Γ))
    let hp := p_fun hX hBa
    let hr : (i : Nat) → FEqC P' (varF (Nat.succ i)) (compF (varF i) pF) := fun _ => FEq.refl _ _
    let eA' := renLemma P' pF Nat.succ hp hr A
    let eB' := renLemma (upC P') (upS pF) (Fml.up Nat.succ) (upS_fun hp) (liftRen hp hr) B
    let ed' := renLemma (upC (upC (upC P'))) (upS (upS (upS pF)))
      (Fml.up (Fml.up (Fml.up Nat.succ))) (upS_fun (upS_fun (upS_fun hp)))
      (liftRen (upS_fun (upS_fun hp)) (liftRen (upS_fun hp) (liftRen hp hr))) d
    let ef' := renLemma P' pF Nat.succ hp hr f
    let eβ := S.rec_betaR sd.ex hdm sa.ex sa.mem sf.ex hfm hBa eBa eA' eB' ed' ef'
    -- the right side is `d` reindexed along `⟨⟨⟨id, a⟩, f⟩, recs⟩`
    let hR := lam_fun hX hBa (S.body_fun sd.ex hdm sa.ex sa.mem sf.ex hfm hBa eBa eA' eB' ed' ef')
    let h1 := pair_fun (id_fun _) sa.ex
    let h2 := pair_fun h1 sf.ex
    let eR := subLemma (In (ctx Γ)) _ (cons (TTinZFC.Tm.recs A B d a f) (cons f (cons a .var)))
      (pair_fun h2 hR) (fun
      | 0 => FEq.symm (q_pair h2)
      | 1 => FEq.symm (FEq.trans (peel hR) (q_pair h1))
      | 2 => FEq.symm (FEq.trans (peel hR) (FEq.trans (peel sf.ex) (q_pair (id_fun _))))
      | i + 3 => FEq.symm (FEq.trans (peel (t := compF (compF (varF i) pF) pF) hR)
          (FEq.trans (peel sf.ex) (FEq.trans (peel sa.ex) (comp_id _ _))))) d
    let e := FEq.trans eβ (FEq.symm eR)
    ⟨hX, T, ⟨l, rfl⟩, ⟨⟨_, Fun.congr e l.ex, l.mem.congr e⟩, rfl⟩, e⟩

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
def proof {Γ : List Raw} {j : J} (d : Der Γ j) : Thm [] (judg Γ j) := (translate d).toThm

/-- The proof of a derivation checks. -/
theorem proof_check {Γ : List Raw} {j : J} (d : Der Γ j) : check (proof d).pf [] (judg Γ j) = true :=
  decide_eq_true ((proof d).ok _)

/-- **The interpretation.** A derivation gives a ZFC proof of the closed formula `judg Γ j`: the
proof `proof d`, computed from `d`, checks. -/
theorem interpretation {Γ : List Raw} {j : J} (d : Der Γ j) : Prf ZFC [] (judg Γ j) :=
  check_sound (proof_check d)

/-- ZFC proves that `⟦Γ⟧` defines exactly one set: the first component of `translate d`. -/
theorem interpretation_ctx {Γ : List Raw} {j : J} (d : Der Γ j) :
    Prf ZFC [] (fml% ∀ u, GUf⟨u⟩ → ∃! x, {ctx Γ}⟨x, u⟩) :=
  check_sound (decide_eq_true ((translate d).1.ok _))

/-! ### Consistency

The type `0` is interpreted by `∅`. A closed term of `0` therefore gives a ZFC proof that there is no
universe. -/

/-- **A closed term of `0` refutes the universe.** From `⊢ t : 0`, a ZFC proof of `¬∃U. GU(U)`: at
`γ = ∅ ∈ {∅} = ⟦[]⟧`, the value of `⟦t⟧(γ)` would be an element of `∅`. -/
def noUniverse {t : Raw} (d : Der [] (.tm t .empty)) : Thm [] (fml% ¬ ∃ u, GUf⟨u⟩) :=
  have p : Thm [] (fml% ∀ u, GUf⟨u⟩ → ∀ γ, {In unit.fml}⟨γ, u⟩ →
      ∃ y, ({den t}⟨γ, y, u⟩ ∧ ∀ y', {den t}⟨γ, y', u⟩ → y' = y) ∧ {InT EmpF}⟨γ, y, u⟩) := proof d
  .lem "noUniverse" (by
  zintro h
  zobtain ⟨u, hu⟩ := h
  zobtain ⟨e, he⟩ := empEx
  zobtain ⟨o, ho⟩ := oneEx
  zhave hγ : fml% {In unit.fml}⟨e, u⟩
  · zunfold In
    zexists o; zsplit
    · zexact ho
    · zunfold One_def at ho
      zapply ho e; zexact he
  zobtain ⟨y, _, m⟩ := p u hu e hγ
  zunfold InT EmpF at m
  zobtain ⟨s, hs, hys⟩ := m
  zunfold Emp_def at hs
  zexact hs y hys)

/-- ZFC with the axiom `∃U. GU(U)`: there is a Grothendieck universe with an infinite element. -/
def ZFCU (φ : Fml) : Prop := ZFC φ ∨ φ = fml% ∃ u, GUf⟨u⟩

/-- **Consistency.** If ZFC with a universe is consistent, then `0` has no closed term. -/
theorem consistency : ¬ Prf ZFCU [] .bot → ¬ ∃ t, Nonempty (Der [] (.tm t .empty)) := by
  rintro hc ⟨t, ⟨d⟩⟩
  have hn : Prf ZFCU [] (fml% ¬ ∃ u, GUf⟨u⟩) :=
    Prf.mono (fun _ h => Or.inl h) (check_sound (decide_eq_true ((noUniverse d).ok _)))
  have hu : Prf ZFCU [] (fml% ∃ u, GUf⟨u⟩) := by
    have := Prf.ax (T := ZFCU) (Γ := []) id (Or.inr rfl)
    simpa [Fml.ren_id] using this
  exact hc (.impE hn hu)

end TTinZFC.Model
