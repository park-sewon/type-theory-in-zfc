import TTinZFC.TypeTheory
/-!
# Admissible rules: renaming

A derivation can be renamed. If `r` sends every variable `i` of `Γ` to a variable `r i` of a well
formed context `Δ` that has the renamed type (`RenD Γ Δ r`), then a derivation of `Γ ⊢ j` gives
one of `Δ ⊢ j[r]` (`renD`). Weakening under binders is the special case `wkUnder`. These are
functions on derivations: no rule is added to the type theory.

`renD` is a recursion on the derivation. Under a binder `A` it needs a derivation of `Γ ⊢ A type`.
Some rules have it as a premise; for the others it is found in the premise over `Γ, A`
(`headTy`), which is smaller than that premise. So the recursion is well founded on the size of the
derivation, not structural.
-/

namespace TTinZFC
open Raw

/-! ## Renaming and substitution of raw terms -/

namespace Raw

theorem upR_comp (f g : Nat → Nat) : (fun i => upR f (upR g i)) = upR (fun i => f (g i)) := by
  funext i; cases i <;> rfl

theorem ren_ren (t : Raw) :
    ∀ (r r' : Nat → Nat), (t.ren r).ren r' = t.ren (fun i => r' (r i)) := by
  induction t <;> intro r r' <;> simp only [ren, upR_comp, *]

theorem upR_idR : upR (fun i => i) = fun i => i := by funext i; cases i <;> rfl

theorem ren_idR (t : Raw) : t.ren (fun i => i) = t := by
  induction t <;> simp only [ren, upR_idR, *]

theorem ups_ren (s : Nat → Raw) (r : Nat → Nat) :
    (fun i => (ups s i).ren (upR r)) = ups (fun i => (s i).ren r) := by
  funext i; cases i with
  | zero => rfl
  | succ i => simp only [ups, wk, ren_ren]; rfl

theorem ren_sub (t : Raw) : ∀ (s : Nat → Raw) (r : Nat → Nat),
    (t.sub s).ren r = t.sub (fun i => (s i).ren r) := by
  induction t <;> intro s r <;> simp only [sub, ren, *] <;> simp only [ups_ren]

theorem ups_upR (s : Nat → Raw) (r : Nat → Nat) :
    (fun i => ups s (upR r i)) = ups (fun i => s (r i)) := by
  funext i; cases i <;> rfl

theorem sub_ren (t : Raw) : ∀ (r : Nat → Nat) (s : Nat → Raw),
    (t.ren r).sub s = t.sub (fun i => s (r i)) := by
  induction t <;> intro r s <;> simp only [ren, sub, ups_upR, *]

theorem sub_congr (t : Raw) {s s' : Nat → Raw} (h : ∀ i, s i = s' i) : t.sub s = t.sub s' := by
  have : s = s' := funext h
  rw [this]

theorem ren_congr (t : Raw) {r r' : Nat → Nat} (h : ∀ i, r i = r' i) : t.ren r = t.ren r' := by
  have : r = r' := funext h
  rw [this]

/-- Weakening commutes with renaming under a binder. -/
theorem wk_ren (t : Raw) (r : Nat → Nat) : t.wk.ren (upR r) = (t.ren r).wk := by
  simp only [wk, ren_ren]; rfl

/-- `B[a]` renamed is `B` renamed under the binder, at `a` renamed. -/
theorem inst_ren (B a : Raw) (r : Nat → Nat) :
    (B.inst a).ren r = (B.ren (upR r)).inst (a.ren r) := by
  simp only [inst, ren_sub, sub_ren]
  apply sub_congr; intro i; cases i <;> rfl

/-! Tactics for equalities of renamed raw terms. -/

/-- Normalizes the value of a nested `upR` at a numeral or a successor. -/
macro "upr_simp" : tactic =>
  `(tactic| simp only [upR, Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd])
/-- Two renamings of the same term that agree pointwise. -/
macro "ren_pw" : tactic =>
  `(tactic| (apply ren_congr; intro i; rcases i with _ | _ | _ | _ | _ | _ | i <;>
    (try upr_simp) <;> omega))
/-- Equal raw terms built from renamings that agree pointwise. -/
macro "rcongr" : tactic =>
  `(tactic| repeat' (first | with_reducible rfl | ren_pw | omega | congr 1))
/-- Normalizes renamings of raw terms and compares them. -/
macro "rsimp" : tactic => `(tactic| (simp only [ren, wk, ren_ren, upR]; rcongr))

/-! The renaming of the terms of the rules of W-types and of η. -/
variable (A B C d a f : Raw) (r : Nat → Nat)

theorem eta_ren : (lam A B (app A.wk (B.ren (upR .succ)) f.wk (var 0))).ren r =
    lam (A.ren r) (B.ren (upR r))
      (app (A.ren r).wk ((B.ren (upR r)).ren (upR .succ)) (f.ren r).wk (var 0)) := by
  rsimp

theorem Wwkwk_ren : ((W A B).wk.wk).ren (upR (upR r)) = (W (A.ren r) (B.ren (upR r))).wk.wk := by
  rsimp

theorem atSub_ren : (atSub A B C).ren (upR (upR (upR r))) =
    atSub (A.ren r) (B.ren (upR r)) (C.ren (upR r)) := by
  simp only [atSub, ren_sub, sub_ren]
  apply sub_congr; intro i; rcases i with _ | i
  · simp only [at3]; rsimp
  · rfl

theorem atSup_ren : (atSup A B C).ren (upR (upR (upR r))) =
    atSup (A.ren r) (B.ren (upR r)) (C.ren (upR r)) := by
  simp only [atSup, ren_sub, sub_ren]
  apply sub_congr; intro i; rcases i with _ | i
  · simp only [at3]; rsimp
  · rfl

theorem supTy_ren : (pi (B.inst a) (W A B).wk).ren r =
    pi ((B.ren (upR r)).inst (a.ren r)) (W (A.ren r) (B.ren (upR r))).wk := by
  simp only [ren, inst_ren]; exact congrArg _ (wk_ren (W A B) r)

theorem step1_ren :
    (pi B (W A B).wk.wk).ren (upR r) = pi (B.ren (upR r)) (W (A.ren r) (B.ren (upR r))).wk.wk := by
  rsimp

theorem step2_ren : (pi B.wk (atSub A B C)).ren (upR (upR r)) =
    pi (B.ren (upR r)).wk (atSub (A.ren r) (B.ren (upR r)) (C.ren (upR r))) := by
  simp only [ren, atSub_ren, wk_ren]

theorem recArg_ren :
    (recArg A B a f).ren (upR r) = recArg (A.ren r) (B.ren (upR r)) (a.ren r) (f.ren r) := by
  simp only [recArg, ren, wk_ren, inst_ren]
  rsimp

theorem recs_ren : (recs A B C d a f).ren r =
    recs (A.ren r) (B.ren (upR r)) (C.ren (upR r)) (d.ren (upR (upR (upR r)))) (a.ren r)
      (f.ren r) := by
  show lam _ (((C.ren (upR .succ)).inst (recArg A B a f)).ren (upR r))
    (wrec _ _ _ _ ((recArg A B a f).ren (upR r))) = _
  rw [inst_ren, inst_ren, recArg_ren]
  simp only [recs]
  congr 2
  · rsimp
  · rsimp
  · rsimp
  · rsimp
  · rsimp

theorem wrecB_ren : (d.sub (sub3 a f (recs A B C d a f))).ren r =
    (d.ren (upR (upR (upR r)))).sub (sub3 (a.ren r) (f.ren r)
      (recs (A.ren r) (B.ren (upR r)) (C.ren (upR r)) (d.ren (upR (upR (upR r)))) (a.ren r)
        (f.ren r))) := by
  simp only [ren_sub, sub_ren]
  apply sub_congr; intro i; rcases i with _ | _ | _ | i
  · exact recs_ren A B C d a f r
  · rfl
  · rfl
  · rfl

end Raw

/-! ## Judgements -/

theorem J.map_map (j : J) (f g : Raw → Raw) : (j.map f).map g = j.map (fun t => g (f t)) := by
  cases j <;> rfl

theorem J.map_congr (j : J) {f g : Raw → Raw} (h : ∀ t, f t = g t) : j.map f = j.map g := by
  cases j <;> simp only [J.map, h]

theorem J.wk_ren (j : J) (r : Nat → Nat) :
    j.map (ren (fun i => r (i + 1))) = (j.map wk).map (ren r) := by
  rw [J.map_map]; apply J.map_congr; intro t; simp only [Raw.wk, ren_ren]

theorem J.inst_ren (j : J) (a : Raw) (r : Nat → Nat) :
    (j.map (ren (upR r))).map (inst · (a.ren r)) = (j.map (inst · a)).map (ren r) := by
  rw [J.map_map, J.map_map]; apply J.map_congr; intro t; simp only [Raw.inst_ren]

/-- A derivation of an equal judgement. -/
def Der.castJ {Γ : List Raw} {j j' : J} (h : j = j') (d : Der Γ j) : Der Γ j' := h ▸ d
/-- A derivation in an equal context. -/
def Der.castCtx {Γ Γ' : List Raw} {j : J} (h : Γ = Γ') (d : Der Γ j) : Der Γ' j := h ▸ d

/-- An equality of renamed judgements, by the lemmas on the renamed terms of the rules. -/
macro "jeq1" : tactic => `(tactic| ((simp only [TTinZFC.J.map, TTinZFC.Raw.inst_ren,
  TTinZFC.Raw.wk_ren, TTinZFC.Raw.eta_ren, TTinZFC.Raw.atSup_ren, TTinZFC.Raw.wrecB_ren,
  TTinZFC.Raw.step1_ren, TTinZFC.Raw.step2_ren, TTinZFC.Raw.supTy_ren]) <;> rfl))
/-- An equality of renamed judgements, renaming inside the term formers. -/
macro "jeq2" : tactic => `(tactic| ((simp only [TTinZFC.J.map, TTinZFC.Raw.ren,
  TTinZFC.Raw.inst_ren, TTinZFC.Raw.wk_ren]) <;> rfl))
/-- An equality of renamed judgements. -/
macro "jeq" : tactic => `(tactic| first | rfl | jeq1 | jeq2)

/-! ## The data of a renaming -/

/-- The type of the variable `i` of `Γ`, as a type over `Γ`. -/
def ctxTy : List Raw → Nat → Raw
  | [], _ => .univ
  | A :: _, 0 => A.wk
  | _ :: Γ, i + 1 => (ctxTy Γ i).wk

/-- `r` renames `Γ` into `Δ`: `Δ` is well formed, and the variable `r i` of `Δ` has the type of the
variable `i` of `Γ`, renamed. -/
structure RenD (Γ Δ : List Raw) (r : Nat → Nat) : Type where
  ctx : Ctx Δ
  var : (i : Nat) → i < Γ.length → Der Δ (.tm (.var (r i)) ((ctxTy Γ i).ren r))

/-- Under a binder. -/
def RenD.up {Γ Δ : List Raw} {r : Nat → Nat} {A : Raw} (R : RenD Γ Δ r)
    (dA : Der Δ (.ty (A.ren r))) : RenD (A :: Γ) (A.ren r :: Δ) (upR r) where
  ctx := .cons R.ctx dA
  var
    | 0, _ => Der.castJ (by simp only [ctxTy, wk_ren]; rfl) (Der.var dA)
    | i + 1, h => Der.castJ (by simp only [ctxTy, J.map, wk_ren]; rfl)
        (Der.wk dA (R.var i (by simp at h; omega)))

/-- The renaming without the first variable. -/
def RenD.tail {Γ Δ : List Raw} {r : Nat → Nat} {A : Raw} (R : RenD (A :: Γ) Δ r) :
    RenD Γ Δ (fun i => r (i + 1)) where
  ctx := R.ctx
  var i h := Der.castJ (by simp only [ctxTy, wk, ren_ren]) (R.var (i + 1) (by simp; omega))

/-- The identity renaming of a well-formed context. -/
def RenD.id {Γ : List Raw} : Ctx Γ → RenD Γ Γ (fun i => i)
  | .nil => ⟨.nil, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | .cons c dA =>
    let R := RenD.id c
    let R' := R.up (A := _) (Der.castJ (by simp only [ren_idR]) dA)
    ⟨.cons c dA, fun i h => Der.castCtx (by simp only [ren_idR])
      (Der.castJ (by simp only [ren_idR, upR_idR]) (R'.var i h))⟩

/-- The weakening `succ`, from `Γ` to `A :: Γ`. -/
def RenD.wk {Γ : List Raw} {A : Raw} (c : Ctx Γ) (dA : Der Γ (.ty A)) :
    RenD Γ (A :: Γ) Nat.succ where
  ctx := .cons c dA
  var i h := Der.castJ (by simp only [J.map, ren_idR, Raw.wk]; rfl)
    (Der.wk dA ((RenD.id c).var i h))

/-- A closed judgement in the empty context holds in every well-formed context. -/
def liftC {j : J} (h : j.map wk = j) (d : Der [] j) : {Δ : List Raw} → Ctx Δ → Der Δ j
  | _, .nil => d
  | _, .cons c dA => Der.castJ h (.wk dA (liftC h d c))

/-! ## The type of the head of the context -/

/-- The derivation of `Γ ⊢ A type` in a derivation over `A :: Γ`, with its size. -/
def headTy : {A : Raw} → {Γ : List Raw} → {j : J} → (d : Der (A :: Γ) j) →
    {e : Der Γ (.ty A) // sizeOf e < sizeOf d}
  | _, _, _, .var dA => ⟨dA, by simp; omega⟩
  | _, _, _, .wk dA _ => ⟨dA, by simp; omega⟩
  | _, _, _, .sub _ d => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .rflTy d => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .symTy d => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .trTy d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .rfl d => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .sym d => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .tr d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .conv d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .convEq d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .congTy _ d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .cong _ d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .el d => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .elEq d => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .abort d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .abortEq d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .unitEta d => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .pi d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .piU d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .piEq d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .lam d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .lamEq d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .app d _ _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .appEq d _ _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .beta _ d => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .eta d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .sig d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .sigU d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .sigEq d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .pair _ d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .pairEq d _ _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .fst d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .fstEq d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .snd d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .sndEq d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .fstB _ d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .sndB _ d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .sigEta d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .id d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .idU d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .idEq d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .refl d => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .reflEq d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .reflect d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .uip d => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .ite _ d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .iteEq _ d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .iteT _ d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .iteF _ d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .plift d => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .all d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .allEq d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .allI d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .allIEq d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .allE _ d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .allEEq d _ _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .irr d _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .exf d => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .W d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .WU d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .WEq d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .sup _ d _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .supEq d _ _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .wrec d _ _ _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .wrecEq _ d _ _ _ _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩
  | _, _, _, .wrecB d _ _ _ _ _ => let e := headTy d; ⟨e.1, by have := e.2; simp; omega⟩

/-! ## Renaming -/

/-- **Renaming.** A derivation of `Γ ⊢ j` gives one of `Δ ⊢ j[r]`, if `r` renames `Γ` into `Δ`. -/
def renD {Γ Δ : List Raw} {j : J} {r : Nat → Nat} (d : Der Γ j) (R : RenD Γ Δ r) :
    Der Δ (j.map (ren r)) :=
  match d, R with
  -- structure
  | .var _, R => R.var 0 (by simp)
  | .wk _ d, R => Der.castJ (J.wk_ren _ _) (renD d R.tail)
  | .sub d da, R =>
    have := (headTy d).2
    Der.castJ (J.inst_ren _ _ _) (.sub (renD d (R.up (renD (headTy d).1 R))) (renD da R))
  -- equality
  | .rflTy d, R => .rflTy (renD d R)
  | .symTy d, R => .symTy (renD d R)
  | .trTy d e, R => .trTy (renD d R) (renD e R)
  | .rfl d, R => .rfl (renD d R)
  | .sym d, R => .sym (renD d R)
  | .tr d e, R => .tr (renD d R) (renD e R)
  | .conv d e, R => .conv (renD d R) (renD e R)
  | .convEq d e, R => .convEq (renD d R) (renD e R)
  | .congTy dB da da' de, R =>
    have := (headTy dB).2
    Der.castJ (by jeq)
      (.congTy (renD dB (R.up (renD (headTy dB).1 R))) (renD da R) (renD da' R) (renD de R))
  | .cong dt da da' de, R =>
    have := (headTy dt).2
    Der.castJ (by jeq)
      (.cong (renD dt (R.up (renD (headTy dt).1 R))) (renD da R) (renD da' R) (renD de R))
  -- Type
  | .univ, R => liftC rfl .univ R.ctx
  | .el d, R => .el (renD d R)
  | .elEq d, R => .elEq (renD d R)
  -- 0
  | .empty, R => liftC rfl .empty R.ctx
  | .abort dC dt, R => .abort (renD dC R) (renD dt R)
  | .abortEq dC dt, R => .abortEq (renD dC R) (renD dt R)
  -- 1
  | .unit, R => liftC rfl .unit R.ctx
  | .star, R => liftC rfl .star R.ctx
  | .unitEta d, R => .unitEta (renD d R)
  -- Π
  | .pi dA dB, R => .pi (renD dA R) (renD dB (R.up (renD dA R)))
  | .piU dA dB, R => .piU (renD dA R) (renD dB (R.up (.el (renD dA R))))
  | .piEq dA dB, R =>
    have := (headTy dB).2
    .piEq (renD dA R) (renD dB (R.up (renD (headTy dB).1 R)))
  | .lam dA dt, R => .lam (renD dA R) (renD dt (R.up (renD dA R)))
  | .lamEq dA dB dt, R =>
    have := (headTy dB).2
    let R' := R.up (renD (headTy dB).1 R)
    .lamEq (renD dA R) (renD dB R') (renD dt R')
  | .app dA dB df da, R =>
    Der.castJ (by jeq)
      (.app (renD dA R) (renD dB (R.up (renD dA R))) (renD df R) (renD da R))
  | .appEq dA dB df da, R =>
    have := (headTy dB).2
    Der.castJ (by jeq)
      (.appEq (renD dA R) (renD dB (R.up (renD (headTy dB).1 R))) (renD df R) (renD da R))
  | .beta dt da, R =>
    have := (headTy dt).2
    Der.castJ (by jeq)
      (.beta (renD dt (R.up (renD (headTy dt).1 R))) (renD da R))
  | .eta dA dB df, R =>
    Der.castJ (by jeq)
      (.eta (renD dA R) (renD dB (R.up (renD dA R))) (renD df R))
  -- Σ
  | .sig dA dB, R => .sig (renD dA R) (renD dB (R.up (renD dA R)))
  | .sigU dA dB, R => .sigU (renD dA R) (renD dB (R.up (.el (renD dA R))))
  | .sigEq dA dB, R =>
    have := (headTy dB).2
    .sigEq (renD dA R) (renD dB (R.up (renD (headTy dB).1 R)))
  | .pair dB da db, R =>
    have := (headTy dB).2
    .pair (renD dB (R.up (renD (headTy dB).1 R))) (renD da R)
      (Der.castJ (by jeq) (renD db R))
  | .pairEq dA dB da db, R =>
    have := (headTy dB).2
    .pairEq (renD dA R) (renD dB (R.up (renD (headTy dB).1 R))) (renD da R)
      (Der.castJ (by jeq) (renD db R))
  | .fst dA dB dp, R => .fst (renD dA R) (renD dB (R.up (renD dA R))) (renD dp R)
  | .fstEq dA dB dp, R =>
    have := (headTy dB).2
    .fstEq (renD dA R) (renD dB (R.up (renD (headTy dB).1 R))) (renD dp R)
  | .snd dA dB dp, R =>
    Der.castJ (by jeq)
      (.snd (renD dA R) (renD dB (R.up (renD dA R))) (renD dp R))
  | .sndEq dA dB dp, R =>
    have := (headTy dB).2
    Der.castJ (by jeq)
      (.sndEq (renD dA R) (renD dB (R.up (renD (headTy dB).1 R))) (renD dp R))
  | .fstB dB da db, R =>
    have := (headTy dB).2
    .fstB (renD dB (R.up (renD (headTy dB).1 R))) (renD da R)
      (Der.castJ (by jeq) (renD db R))
  | .sndB dB da db, R =>
    have := (headTy dB).2
    Der.castJ (by jeq)
      (.sndB (renD dB (R.up (renD (headTy dB).1 R))) (renD da R)
        (Der.castJ (by jeq) (renD db R)))
  | .sigEta dA dB dp, R => .sigEta (renD dA R) (renD dB (R.up (renD dA R))) (renD dp R)
  -- Id
  | .id dA da db, R => .id (renD dA R) (renD da R) (renD db R)
  | .idU dA da db, R => .idU (renD dA R) (renD da R) (renD db R)
  | .idEq dA da db, R => .idEq (renD dA R) (renD da R) (renD db R)
  | .refl da, R => .refl (renD da R)
  | .reflEq dA da, R => .reflEq (renD dA R) (renD da R)
  | .reflect dp da db, R => .reflect (renD dp R) (renD da R) (renD db R)
  | .uip dp, R => .uip (renD dp R)
  -- 2
  | .bool, R => liftC rfl .bool R.ctx
  | .tt, R => liftC rfl .tt R.ctx
  | .ff, R => liftC rfl .ff R.ctx
  | .ite dC dc dt de, R =>
    let R' := R.up (A := bool) (liftC rfl (.el .bool) R.ctx)
    Der.castJ (by jeq)
      (.ite (renD dC R') (renD dc R) (Der.castJ (by jeq) (renD dt R))
        (Der.castJ (by jeq) (renD de R)))
  | .iteEq dC dc dt de, R =>
    let R' := R.up (A := bool) (liftC rfl (.el .bool) R.ctx)
    Der.castJ (by jeq)
      (.iteEq (renD dC R') (renD dc R) (Der.castJ (by jeq) (renD dt R))
        (Der.castJ (by jeq) (renD de R)))
  | .iteT dC dt de, R =>
    let R' := R.up (A := bool) (liftC rfl (.el .bool) R.ctx)
    Der.castJ (by jeq)
      (.iteT (renD dC R') (Der.castJ (by jeq) (renD dt R))
        (Der.castJ (by jeq) (renD de R)))
  | .iteF dC dt de, R =>
    let R' := R.up (A := bool) (liftC rfl (.el .bool) R.ctx)
    Der.castJ (by jeq)
      (.iteF (renD dC R') (Der.castJ (by jeq) (renD dt R))
        (Der.castJ (by jeq) (renD de R)))
  -- Prop
  | .prop, R => liftC rfl .prop R.ctx
  | .plift d, R => .plift (renD d R)
  | .all dA dP, R => .all (renD dA R) (renD dP (R.up (renD dA R)))
  | .allEq dA dP, R =>
    have := (headTy dP).2
    .allEq (renD dA R) (renD dP (R.up (renD (headTy dP).1 R)))
  | .allI dA dP dt, R =>
    let R' := R.up (renD dA R)
    .allI (renD dA R) (renD dP R') (renD dt R')
  | .allIEq dA dP dt, R =>
    have := (headTy dP).2
    let R' := R.up (renD (headTy dP).1 R)
    .allIEq (renD dA R) (renD dP R') (renD dt R')
  | .allE dP dh da, R =>
    have := (headTy dP).2
    Der.castJ (by jeq)
      (.allE (renD dP (R.up (renD (headTy dP).1 R))) (renD dh R) (renD da R))
  | .allEEq dA dP dh da, R =>
    have := (headTy dP).2
    Der.castJ (by jeq)
      (.allEEq (renD dA R) (renD dP (R.up (renD (headTy dP).1 R))) (renD dh R) (renD da R))
  | .irr dp ds dt, R => .irr (renD dp R) (renD ds R) (renD dt R)
  | .exf dh, R => .exf (renD dh R)
  -- W
  | .W dA dB, R => .W (renD dA R) (renD dB (R.up (renD dA R)))
  | .WU dA dB, R => .WU (renD dA R) (renD dB (R.up (.el (renD dA R))))
  | .WEq dA dB, R =>
    have := (headTy dB).2
    .WEq (renD dA R) (renD dB (R.up (renD (headTy dB).1 R)))
  | .sup dB da df, R =>
    have := (headTy dB).2
    .sup (renD dB (R.up (renD (headTy dB).1 R))) (renD da R)
      (Der.castJ (by jeq) (renD df R))
  | .supEq dA dB da df, R =>
    have := (headTy dB).2
    .supEq (renD dA R) (renD dB (R.up (renD (headTy dB).1 R))) (renD da R)
      (Der.castJ (by jeq) (renD df R))
  | .wrec dA dB dC dd dw, R =>
    have h3 := (headTy dd).2
    have h2 := (headTy (headTy dd).1).2
    let R1 := R.up (renD dA R)
    let dB' := renD dB R1
    let R2 := R1.up (renD (headTy (headTy dd).1).1 R1)
    let R3 := R2.up (renD (headTy dd).1 R2)
    Der.castJ (by jeq)
      (.wrec (renD dA R) dB' (renD dC (R.up (.W (renD dA R) dB')))
        (Der.castCtx (by jeq)
          (Der.castJ (by jeq) (renD dd R3)))
        (renD dw R))
  | .wrecEq dC dA dB dC' dd dd' dw, R =>
    have h3 := (headTy dd).2
    have h2 := (headTy (headTy dd).1).2
    have hB := (headTy dB).2
    have hC := (headTy dC).2
    let R1 := R.up (renD (headTy dB).1 R)
    let R2 := R1.up (renD (headTy (headTy dd).1).1 R1)
    let R3 := R2.up (renD (headTy dd).1 R2)
    let RW := R.up (renD (headTy dC).1 R)
    Der.castJ (by jeq)
      (.wrecEq (renD dC RW) (renD dA R) (renD dB R1) (renD dC' RW)
        (Der.castCtx (by jeq)
          (Der.castJ (by jeq) (renD dd R3)))
        (Der.castCtx (by jeq)
          (Der.castJ (by jeq) (renD dd' R3)))
        (renD dw R))
  | .wrecB dA dB dC dd da df, R =>
    have h3 := (headTy dd).2
    have h2 := (headTy (headTy dd).1).2
    let R1 := R.up (renD dA R)
    let dB' := renD dB R1
    let R2 := R1.up (renD (headTy (headTy dd).1).1 R1)
    let R3 := R2.up (renD (headTy dd).1 R2)
    Der.castJ (by jeq)
      (.wrecB (renD dA R) dB' (renD dC (R.up (.W (renD dA R) dB')))
        (Der.castCtx (by jeq)
          (Der.castJ (by jeq) (renD dd R3)))
        (renD da R)
        (Der.castJ (by jeq) (renD df R)))
termination_by sizeOf d
decreasing_by all_goals (simp_wf; first | omega | (simp; omega))

/-- The context of a derivation is well formed: a computable form of `Der.ctx`. -/
def ctxD : {Γ : List Raw} → {j : J} → Der Γ j → Ctx Γ
  | [], _, _ => .nil
  | _ :: _, _, d => have := (headTy d).2; .cons (ctxD (headTy d).1) (headTy d).1
termination_by _ _ d => sizeOf d

/-- **Weakening**: from `Γ ⊢ j` to `Γ, A ⊢ j` (renamed by `succ`), as an instance of `renD`. -/
def wkD {Γ : List Raw} {A : Raw} {j : J} (dA : Der Γ (.ty A)) (d : Der Γ j) :
    Der (A :: Γ) (j.map (ren .succ)) :=
  renD d (RenD.wk (ctxD dA) dA)

/-- **Weakening under a binder**: from `Γ, B ⊢ j` to `Γ, A, B ⊢ j` (renamed by `upR succ`). -/
def wkUnder {Γ : List Raw} {A B : Raw} {j : J} (dA : Der Γ (.ty A)) (d : Der (B :: Γ) j) :
    Der (B.wk :: A :: Γ) (j.map (ren (upR .succ))) :=
  let R := RenD.wk (ctxD dA) dA
  renD d (R.up (renD (headTy d).1 R))

end TTinZFC
