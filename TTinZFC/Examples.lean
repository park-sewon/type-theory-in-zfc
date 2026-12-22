import TTinZFC.Main
/-! # Derivations, and what they become in ZFC -/

namespace TTinZFC.Examples
open Tm

/-- `⊢ λh. exf h : PLift ⊥ → 0`. -/
theorem bot_empty : Der [] (.tm (lam (plift bot) (exf (var 0))) (pi (plift bot) empty)) :=
  have pr : Der [prop] (.tm (var 0) prop) := .var (.el .prop)
  have b : Der [] (.ty (plift bot)) := .el (.plift (.all (.el .prop) pr))
  .lam b (.exf (.var b))

/-- Impredicativity: `∀ p : Prop. p → p` is a proposition, and is proved. -/
abbrev idP : Tm := all prop (all (plift (var 0)) (var 1))

theorem p_var : Der [prop] (.tm (var 0) prop) := .var (.el .prop)
theorem pp_ty : Der [prop] (.ty (plift (var 0))) := .el (.plift p_var)
theorem q_var : Der [plift (var 0), prop] (.tm (var 1) prop) := .wk pp_ty p_var
theorem idP_prop : Der [] (.tm idP prop) := .all (.el .prop) (.all pp_ty q_var)
theorem idP_true : Der [] (.tm (allI (allI (var 0))) (plift idP)) :=
  .allI (.el .prop) (.all pp_ty q_var) (.allI pp_ty q_var (.var pp_ty))

/-- `⊢ Id₂(tt, ff) → 0`, by large elimination and reflection. -/
theorem tt_ne_ff : Der [] (.tm (lam (id bool tt ff) star) (pi (id bool tt ff) empty)) := by
  have I : Der [] (.ty (id bool tt ff)) := .id (.el .bool) .tt .ff
  have w : ∀ {j}, Der [] j → Der [id bool tt ff] (j.map .wk) := .wk I
  have r : Der [id bool tt ff] (.eqtm tt ff bool) := .reflect (.var I)
  have b : Der [id bool tt ff] (.ty bool) := .el (w .bool)
  have bb : Der [bool, id bool tt ff] (.ty bool) := .wk b b
  have U : Der [bool, bool, id bool tt ff] (.ty univ) := .wk bb (.wk b (w .univ))
  have U' : Der [bool, id bool tt ff] (.ty univ) := .wk b (w .univ)
  have C : Der [bool, id bool tt ff] (.tm (ite (var 0) unit empty) univ) :=
    .ite (C := univ) U (.var b) (.wk b (w .unit)) (.wk b (w .empty))
  have e1 : Der [id bool tt ff] (.eqtm (ite tt unit empty) unit univ) :=
    .iteT (C := univ) U' (w .unit) (w .empty)
  have e2 : Der [id bool tt ff] (.eqtm (ite ff unit empty) empty univ) :=
    .iteF (C := univ) U' (w .unit) (w .empty)
  have e : Der [id bool tt ff] (.eqtm unit empty univ) :=
    .tr (.sym e1) (.tr (.cong C (w .tt) (w .ff) r) e2)
  exact .lam I (.conv (w .star) (.elEq e))

/-! ### Natural numbers, as `W b : 2. if b then 1 else 0` -/

abbrev Br : Tm := ite (var 0) unit empty
abbrev N : Tm := W bool Br
abbrev zero : Tm := sup ff (lam (ite ff unit empty) (abort (var 0)))
abbrev succ (n : Tm) : Tm := sup tt (lam (ite tt unit empty) n.wk)

theorem bool_ty : Der [] (.ty bool) := .el .bool
theorem br : Der [bool] (.tm Br univ) :=
  .ite (C := univ) (.wk (.wk bool_ty bool_ty) (.wk bool_ty .univ)) (.var bool_ty)
    (.wk bool_ty .unit) (.wk bool_ty .empty)
theorem N_type : Der [] (.tm N univ) := .WU .bool br
theorem N_ty : Der [] (.ty N) := .el N_type

theorem brF : Der [] (.ty (ite ff unit empty)) := .el (.sub br .ff)
theorem brF_eq : Der [] (.eqty (ite ff unit empty) empty) :=
  .elEq (.iteF (C := univ) (.wk bool_ty .univ) .unit .empty)
theorem zero_f : Der [] (.tm (lam (ite ff unit empty) (abort (var 0))) (pi (ite ff unit empty) N)) :=
  .lam brF (.abort (.wk brF N_ty) (.conv (.var brF) (.wk brF brF_eq)))
theorem zero_N : Der [] (.tm zero N) := .sup (.el br) .ff zero_f

/-- `⊢ λn. succ n : N → N`. -/
theorem succ_N : Der [] (.tm (lam N (succ (var 0))) (pi N N)) := by
  have w : ∀ {j}, Der [] j → Der [N] (j.map .wk) := .wk N_ty
  have b : Der [N] (.ty bool) := w bool_ty
  have br' : Der [bool, N] (.tm Br univ) :=
    .ite (C := univ) (.wk (.wk b b) (.wk b (w .univ))) (.var b) (.wk b (w .unit)) (.wk b (w .empty))
  have brT : Der [N] (.ty (ite tt unit empty)) := .el (.sub br' (w .tt))
  exact .lam N_ty (.sup (.el br') (w .tt) (.lam brT (.wk brT (.var N_ty))))

/-- `isZero n`, by recursion, and `isZero 0 ≡ tt`. -/
abbrev isZero (n : Tm) : Tm := wrec bool Br (ite (var 2) ff tt) n

theorem isZero_step : Der (stepCtx bool Br bool []) (.tm (ite (var 2) ff tt) bool) := by
  have h1 : Der [bool] (.ty (pi Br N.wk.wk)) := .pi (.el br) (.wk (.el br) (.wk bool_ty N_ty))
  have b2 : Der [pi Br N.wk.wk, bool] (.ty bool) := .wk h1 (.wk bool_ty bool_ty)
  have br2 : Der [pi Br N.wk.wk, bool] (.ty Br.wk) := .wk h1 (.el br)
  have h2 : Der [pi Br N.wk.wk, bool] (.ty (pi Br.wk bool)) := .pi br2 (.wk br2 b2)
  have w : ∀ {j}, Der [] j → Der (stepCtx bool Br bool []) (((j.map .wk).map .wk).map .wk) :=
    fun d => .wk h2 (.wk h1 (.wk bool_ty d))
  have b3 := w bool_ty
  exact .ite (C := bool) (.wk b3 b3) (.wk h2 (.wk h1 (.var bool_ty))) (w .ff) (w .tt)

theorem isZero_zero : Der [] (.eqtm (isZero zero) tt bool) :=
  .tr (.wrecB (C := bool) (.wk N_ty bool_ty) isZero_step .ff zero_f)
    (.iteF (C := bool) (.wk bool_ty bool_ty) .ff .tt)

/-- The same facts, as theorems of ZFC. -/
theorem zfc_isZero_zero : Prf ZFC [] (stmt [] (.eqtm (isZero zero) tt bool)) :=
  interpretation isZero_zero
theorem zfc_tt_ne_ff :
    Prf ZFC [] (stmt [] (.tm (lam (id bool tt ff) star) (pi (id bool tt ff) empty))) :=
  interpretation tt_ne_ff

/-! ### Looking at the output -/

/-- Number of connectives, quantifiers and atoms. -/
def size : Fml → Nat
  | .mem _ _ | .eq _ _ | .bot => 1
  | .imp φ ψ => size φ + size ψ + 1
  | .all φ => size φ + 1

/-- Print with names: the variable bound at depth `d` is `xd`. -/
def pp (d : Nat) : Fml → String
  | .mem i j => s!"x{d - 1 - i}∈x{d - 1 - j}"
  | .eq i j => s!"x{d - 1 - i}=x{d - 1 - j}"
  | .bot => "⊥"
  | .imp (.all (.imp φ .bot)) .bot => s!"(∃x{d}. {pp (d + 1) φ})"
  | .imp (.imp φ (.imp ψ .bot)) .bot => s!"({pp d φ} ∧ {pp d ψ})"
  | .imp φ .bot => s!"¬{pp d φ}"
  | .imp (.imp φ .bot) ψ => s!"({pp d φ} ∨ {pp d ψ})"
  | .imp φ ψ => s!"({pp d φ} → {pp d ψ})"
  | .all φ => s!"(∀x{d}. {pp (d + 1) φ})"

-- the ZFC formula defining `Id 2 x y`, with `x0 = y`, `x1 = x`, `x2 = U` and `x3` the value
#eval pp 4 (tr (id bool (var 0) (var 1)))
#eval size (stmt [] (.tm star unit))
#eval size (stmt [] (.tm (allI (allI (var 0))) (plift idP)))
#eval size (stmt [] (.tm zero N))
#eval size (stmt [] (.eqtm (isZero zero) tt bool))
#eval size (stmt [] (.tm (lam (id bool tt ff) star) (pi (id bool tt ff) empty)))

/-! ### Axioms used by the main theorems -/
#print axioms interpretation
#print axioms consistency
#print axioms zfc_isZero_zero

end TTinZFC.Examples
