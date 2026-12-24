import TTinZFC.ArithmeticSoundness
import TTinZFC.Print
/-!
# Examples of arithmetic

Three formulas of arithmetic, their derivations in the type theory, the formulas `φ.zfc` that
`arithmetic` proves in ZFC from `∃U. GU(U)`, and those statements.

* (a) `∀n. 0 + n = n`, by induction on `n`.
* (b) `¬ 0 = 1`: `λp. ⋆`. Under `p : 0 = 1`, reflection gives `0 ≡ 1`, so the labels of `0` and `1`
  (`lab`, by `wrec`) are equal: `ff ≡ tt`, so `1 ≡ ite tt 1 0 ≡ ite ff 1 0 ≡ 0`.
* (c) `∀n. ∃k. n = k + k ∨ n = succ (k + k)`, by induction on `n`, adapted from `evenOdd` of the
  branch `even-odd` with `k + k` for `double k`. The odd case uses `succ a + b = succ (a + b)`
  (`dSuccPlus`), by induction on `b`.

The ZFC proofs of the three are not computed. Their parts that use `wrec` need more memory than
the machine of the measurements (16 GB) had free, about 9 GB. Each part alone, as `report`:
`lab n : 2` over `n : ℕ`, 190471 steps, 6.8 GB; `lab 0 ≡ ff`, 495072 steps, 8.3 GB;
`lab 1 ≡ tt`, 630039 steps, 6.1 GB; `lab 0 ≡ ff` weakened to `p : 0 = 1`, 683440 steps, 6.6 GB;
`lab n : 2` over `n : ℕ, p : 0 = 1`, stopped by the system at 8.3 GB. The bridge for (b) alone
(`bridge exB`) has 120403 steps and 1945 lemmas and takes 7 s and 2.5 GB.
-/

namespace TTinZFC.ArithmeticExamples
open Raw ModelExamples Arithmetic

/-! ## The formulas -/

/-- (a) `∀n. 0 + n = n`. -/
def exA : AFml 0 := .all (.eq (.add .zero (.var 0)) (.var 0))
/-- (b) `¬ 0 = 1`. -/
def exB : AFml 0 := .neg (.eq .zero (.succ .zero))
/-- (c) `∀n. ∃k. n = k + k ∨ n = succ (k + k)`. -/
def exC : AFml 0 :=
  .all (.ex (.or (.eq (.var 1) (.add (.var 0) (.var 0)))
    (.eq (.var 1) (.succ (.add (.var 0) (.var 0))))))

/-! ## Tools -/

section
variable {Γ : List Raw} (c : Ctx Γ)

/-- `refl b : Id ℕ a b`, from `a ≡ b`. -/
def reflN {a b : Raw} (db : Der Γ (.tm b N)) (e : Der Γ (.eqtm a b N)) :
    Der Γ (.tm (refl N b) (id N a b)) :=
  .conv (.refl db) (.idEq (.rflTy (natG c)) (.sym e) (.rfl db))

/-- `refl x : Id ℕ a b`, from `a ≡ x` and `b ≡ x`. -/
def reflN2 {a b x : Raw} (dx : Der Γ (.tm x N)) (ea : Der Γ (.eqtm a x N))
    (eb : Der Γ (.eqtm b x N)) : Der Γ (.tm (refl N x) (id N a b)) :=
  .conv (.refl dx) (.idEq (.rflTy (natG c)) (.sym ea) (.sym eb))

/-- `succ a ≡ succ b`, from `a ≡ b`. -/
def succCong {a b : Raw} (da : Der Γ (.tm a N)) (db : Der Γ (.tm b N))
    (e : Der Γ (.eqtm a b N)) : Der Γ (.eqtm (succ a) (succ b) N) :=
  have cN := c.cons (natG c)
  castD (by closed) (.cong (succG cN (.var (natG c))) da db e)

end

/-! ## (b) `¬ 0 = 1` -/

/-- The label `x` of `n = sup x f`, by `wrec`. -/
abbrev lab (n : Raw) : Raw := wrec bool Br bool (var 2) n

section
variable {Γ : List Raw} (c : Ctx Γ)

/-- The step `x` of `lab`, in the context `x : 2, f : ite x 1 0 → ℕ, h`. -/
def labStep : Der (stepCtx bool Br bool Γ) (.tm (var 2) (atSup bool Br bool)) :=
  have c1 := c.cons (boolG c)
  have tyB := brTy c
  have tyF : Der (bool :: Γ) (.ty (pi Br N)) := .pi tyB (natG (c1.cons tyB))
  have c2 := c1.cons tyF
  have tyBw : Der (pi Br N :: bool :: Γ) (.ty Br.wk) := .wk tyF tyB
  have tyH : Der (pi Br N :: bool :: Γ) (.ty (pi Br.wk bool)) := .pi tyBw (boolG (c2.cons tyBw))
  castC (by closed) (castD (by closed) (.wk tyH (.wk tyF (.var (boolG c)))))

/-- `lab n : 2`. -/
def labG {n : Raw} (dn : Der Γ (.tm n N)) : Der Γ (.tm (lab n) bool) :=
  castD (by closed) (.wrec (boolG c) (brTy c) (boolG (c.cons (natG c))) (labStep c) dn)

end

/-- `1 = succ 0`. -/
def dOne : Der [] (.tm (succ zero) N) := succG .nil dZero

/-- `lab 0 ≡ ff`. -/
def labZero : Der [] (.eqtm (lab zero) ff bool) :=
  castD (by closed)
    (.wrecB (C := bool) bool_ty (.el br) (.wk N_ty bool_ty) (labStep .nil) .ff zero_f)

/-- `lab 1 ≡ tt`. -/
def labOne : Der [] (.eqtm (lab (succ zero)) tt bool) :=
  have f : Der [] (.tm (lam Brt N zero.wk) (pi (Br.inst tt) (W bool Br).wk)) :=
    castD (by closed) (.lam brT (.wk brT dZero))
  castD (by closed) (.wrecB (C := bool) bool_ty (.el br) (.wk N_ty bool_ty) (labStep .nil) .tt f)

/-- The type `0 = 1`. -/
abbrev I01 : Raw := id N zero (succ zero)

/-- (b) `⊢ λp. ⋆ : ¬ 0 = 1`. -/
def dB : Der [] (.tm (lam I01 empty star) exB.ty) :=
  have I : Der [] (.ty I01) := .id N_ty dZero dOne
  have cI : Ctx [I01] := .cons .nil I
  have w : ∀ {j}, Der [] j → Der [I01] (j.map wk) := .wk I
  have z : Der [I01] (.tm zero N) := liftC rfl dZero cI
  have o : Der [I01] (.tm (succ zero) N) := liftC (by closed) dOne cI
  have r : Der [I01] (.eqtm zero (succ zero) N) := .reflect (castD (by closed) (.var I)) z o
  have e1 : Der [I01] (.eqtm (lab zero) (lab (succ zero)) bool) :=
    castD (by closed) (.cong (labG (cI.cons (natG cI)) (.var (natG cI))) z o r)
  have e2 : Der [I01] (.eqtm ff tt bool) :=
    .tr (.sym (liftC (by closed) labZero cI)) (.tr e1 (liftC (by closed) labOne cI))
  have b : Der [I01] (.ty bool) := .el (w .bool)
  have U' : Der [bool, I01] (.ty univ) := .wk b (w .univ)
  have C : Der [bool, I01] (.tm (ite univ (var 0) unit empty) univ) :=
    .ite (C := univ) (.wk (.wk b b) U') (.var b) (.wk b (w .unit)) (.wk b (w .empty))
  have eT : Der [I01] (.eqtm (ite univ tt unit empty) unit univ) :=
    .iteT (C := univ) U' (w .unit) (w .empty)
  have eF : Der [I01] (.eqtm (ite univ ff unit empty) empty univ) :=
    .iteF (C := univ) U' (w .unit) (w .empty)
  have e : Der [I01] (.eqtm unit empty univ) :=
    .tr (.sym eT) (.tr (castD (by closed) (.sym (.cong C (w .ff) (w .tt) e2))) eF)
  castD (by closed) (.lam I (.conv (w .star) (.elEq e)))

/-! ## (a) `∀n. 0 + n = n` -/

/-- The family `λn. Id ℕ (0 + n) n`. -/
abbrev PA : Raw := lam N univ (id N (plus zero (var 0)) (var 0))

section
variable {Γ : List Raw} (c : Ctx Γ)

/-- `Id ℕ (0 + t) t : Type`. -/
def idAU {t : Raw} (dt : Der Γ (.tm t N)) : Der Γ (.tm (id N (plus zero t) t) univ) :=
  .idU (liftC rfl dN c) (plusG c (liftC rfl dZero c) dt) dt

/-- `PA t ≡ Id ℕ (0 + t) t`. -/
def famPA {t : Raw} (dt : Der Γ (.tm t N)) : Der Γ (.eqty (fam PA t) (id N (plus zero t) t)) :=
  have hA := addR_closed
  .elEq (castD (by closed) (.beta (idAU (c.cons (natG c)) (.var (natG c))) dt))

end

def dPA : Der [] (.tm PA (pi N univ)) := .lam N_ty (idAU c1 (.var N_ty))

theorem PA_closed : Closed PA := .of_sub fun _ => have hA := addR_closed; by closed

/-- The case `zero`: `refl 0 : 0 + 0 = 0`. -/
def dzA : Der [] (.tm (refl N zero) (fam PA zero)) :=
  .conv (reflN .nil dZero (plus_zero .nil dZero)) (.symTy (famPA .nil dZero))

/-- The context `n : ℕ, ih : PA n`. -/
abbrev ΔA : List Raw := [fam PA (var 0), N]
def tyPA0 : Der [N] (.ty (fam PA (var 0))) := famTy c1 PA_closed dPA (.var N_ty)
def cA : Ctx ΔA := .cons c1 tyPA0

/-- The case `succ`: `refl (succ n) : 0 + succ n = succ n`, since `0 + succ n ≡ succ (0 + n)` and
`0 + n ≡ n` by reflection of `ih`. -/
def dSA : Der ΔA (.tm (refl N (succ (var 1))) (fam PA (succ (var 1)))) :=
  have hA := addR_closed
  have n : Der ΔA (.tm (var 1) N) := .wk tyPA0 (.var N_ty)
  have z : Der ΔA (.tm zero N) := liftC rfl dZero cA
  have ih : Der ΔA (.tm (var 0) (id N (plus zero (var 1)) (var 1))) :=
    .conv (castD (by closed) (.var tyPA0)) (famPA cA n)
  have r : Der ΔA (.eqtm (plus zero (var 1)) (var 1) N) := .reflect ih (plusG cA z n) n
  have e : Der ΔA (.eqtm (plus zero (succ (var 1))) (succ (var 1)) N) :=
    .tr (plus_succ cA z n) (succCong cA (plusG cA z n) n r)
  .conv (reflN cA (succG cA n) e) (.symTy (famPA cA (succG cA n)))

/-- The case `succ`, as a closed term. -/
abbrev SA : Raw := lam N (pi (fam PA (var 0)) (fam PA (succ (var 1))))
  (lam (fam PA (var 0)) (fam PA (succ (var 1))) (refl N (succ (var 1))))

/-- The data of the induction (a). -/
def indA : Ind where
  P := PA
  z := refl N zero
  S := SA
  hP := PA_closed
  hz := .of_sub fun _ => by closed
  hS := .of_sub fun _ => have hA := addR_closed; by closed
  dP := dPA
  dz := dzA
  dS := .lam N_ty (.lam tyPA0 dSA)

/-- (a) `⊢ λn. natRec PA (refl 0) SA n : ∀n. 0 + n = n`. -/
def dA : Der [] (.tm (lam N (id N (plus zero (var 0)) (var 0)) (natRec PA (refl N zero) SA (var 0)))
    exA.ty) :=
  have hA := addR_closed
  castD (by closed) (.lam N_ty (.conv (natInd c1 indA (.var N_ty)) (famPA c1 (.var N_ty))))

/-! ## `succ a + b = succ (a + b)`

By induction on `b`, with the closed family `PL b = Π a:ℕ. succ a + b = succ (a + b)`. -/

/-- `Id ℕ (succ a + b) (succ (a + b))`. -/
abbrev idL (a b : Raw) : Raw := id N (plus (succ a) b) (succ (plus a b))
/-- The family `λb. Π a:ℕ. succ a + b = succ (a + b)`. -/
abbrev PL : Raw := lam N univ (pi N (idL (var 0) (var 1)))

section
variable {Γ : List Raw} (c : Ctx Γ)

def idLU {a b : Raw} (da : Der Γ (.tm a N)) (db : Der Γ (.tm b N)) :
    Der Γ (.tm (idL a b) univ) :=
  .idU (liftC rfl dN c) (plusG c (succG c da) db) (succG c (plusG c da db))

/-- `Π a:ℕ. succ a + t = succ (a + t) : Type`. -/
def piLU {t : Raw} (dt : Der Γ (.tm t N)) : Der Γ (.tm (pi N (idL (var 0) t.wk)) univ) :=
  have cN := c.cons (natG c)
  .piU (liftC rfl dN c) (idLU cN (.var (natG c)) (.wk (natG c) dt))

/-- `PL t ≡ Π a:ℕ. succ a + t = succ (a + t)`. -/
def famPL {t : Raw} (dt : Der Γ (.tm t N)) : Der Γ (.eqty (fam PL t) (pi N (idL (var 0) t.wk))) :=
  have hA := addR_closed
  .elEq (castD (by closed) (.beta (piLU (c.cons (natG c)) (.var (natG c))) dt))

end

def dPL : Der [] (.tm PL (pi N univ)) := .lam N_ty (castD (by closed) (piLU c1 (.var N_ty)))

theorem PL_closed : Closed PL := .of_sub fun _ => have hA := addR_closed; by closed

/-- The case `zero`: `λa. refl (succ a)`, since `succ a + 0 ≡ succ a ≡ succ (a + 0)`. -/
abbrev zL : Raw := lam N (idL (var 0) zero) (refl N (succ (var 0)))

def dzL : Der [] (.tm zL (fam PL zero)) :=
  have hA := addR_closed
  have a : Der [N] (.tm (var 0) N) := .var N_ty
  have z : Der [N] (.tm zero N) := liftC rfl dZero c1
  have sa := succG c1 a
  have body : Der [N] (.tm (refl N (succ (var 0))) (idL (var 0) zero)) :=
    reflN2 c1 sa (plus_zero c1 sa) (succCong c1 (plusG c1 a z) a (plus_zero c1 a))
  .conv (castD (by closed) (.lam N_ty body)) (.symTy (famPL .nil dZero))

/-- The context `b : ℕ, ih : PL b`. -/
abbrev ΔL : List Raw := [fam PL (var 0), N]
def tyPL0 : Der [N] (.ty (fam PL (var 0))) := famTy c1 PL_closed dPL (.var N_ty)
def cL : Ctx ΔL := .cons c1 tyPL0

/-- The case `succ`, over `b, ih`: `λa. refl (succ (succ (a + b)))`, since
`succ a + succ b ≡ succ (succ a + b) ≡ succ (succ (a + b))` by reflection of `ih a`, and
`succ (a + succ b) ≡ succ (succ (a + b))`. -/
def dSL : Der ΔL
    (.tm (lam N (idL (var 0) (succ (var 2))) (refl N (succ (succ (plus (var 0) (var 2))))))
    (fam PL (succ (var 1)))) :=
  have hA := addR_closed
  have b : Der ΔL (.tm (var 1) N) := .wk tyPL0 (.var N_ty)
  have ih : Der ΔL (.tm (var 0) (pi N (idL (var 0) (var 2)))) :=
    .conv (castD (by closed) (.var tyPL0)) (castD (by closed) (famPL cL b))
  have c3 := cL.cons (natG cL)
  have a : Der (N :: ΔL) (.tm (var 0) N) := .var (natG cL)
  have b3 : Der (N :: ΔL) (.tm (var 2) N) := .wk (natG cL) b
  have ih3 : Der (N :: ΔL) (.tm (var 1) (pi N (idL (var 0) (var 3)))) :=
    castD (by closed) (.wk (natG cL) ih)
  have tyI : Der (N :: N :: ΔL) (.ty (idL (var 0) (var 3))) :=
    .el (idLU (c3.cons (natG c3)) (.var (natG c3)) (.wk (natG c3) b3))
  have iha : Der (N :: ΔL)
      (.tm (app N (idL (var 0) (var 3)) (var 1) (var 0)) (idL (var 0) (var 2))) :=
    castD (by closed) (.app (natG c3) tyI ih3 a)
  have sa := succG c3 a
  have ab := plusG c3 a b3
  have r : Der (N :: ΔL) (.eqtm (plus (succ (var 0)) (var 2)) (succ (plus (var 0) (var 2))) N) :=
    .reflect iha (plusG c3 sa b3) (succG c3 ab)
  have e1 : Der (N :: ΔL) (.eqtm (plus (succ (var 0)) (succ (var 2)))
      (succ (succ (plus (var 0) (var 2)))) N) :=
    .tr (plus_succ c3 sa b3) (succCong c3 (plusG c3 sa b3) (succG c3 ab) r)
  have e2 : Der (N :: ΔL) (.eqtm (succ (plus (var 0) (succ (var 2))))
      (succ (succ (plus (var 0) (var 2)))) N) :=
    succCong c3 (plusG c3 a (succG c3 b3)) (succG c3 ab) (plus_succ c3 a b3)
  .conv (castD (by closed) (.lam (natG cL) (reflN2 c3 (succG c3 (succG c3 ab)) e1 e2)))
    (.symTy (castD (by closed) (famPL cL (succG cL b))))

/-- The case `succ`, as a closed term. -/
abbrev SL : Raw := lam N (pi (fam PL (var 0)) (fam PL (succ (var 1))))
  (lam (fam PL (var 0)) (fam PL (succ (var 1)))
    (lam N (idL (var 0) (succ (var 2))) (refl N (succ (succ (plus (var 0) (var 2)))))))

/-- The data of the induction. -/
def indL : Ind where
  P := PL
  z := zL
  S := SL
  hP := PL_closed
  hz := .of_sub fun _ => have hA := addR_closed; by closed
  hS := .of_sub fun _ => have hA := addR_closed; by closed
  dP := dPL
  dz := dzL
  dS := .lam N_ty (.lam tyPL0 dSL)

/-- **`succ a + b ≡ succ (a + b)`**, by reflection of `(natRec PL zL SL b) a`. -/
def dSuccPlus {Γ : List Raw} (c : Ctx Γ) {a b : Raw} (da : Der Γ (.tm a N)) (db : Der Γ (.tm b N)) :
    Der Γ (.eqtm (plus (succ a) b) (succ (plus a b)) N) :=
  have hA := addR_closed
  have h : Der Γ (.tm (natRec PL zL SL b) (pi N (idL (var 0) b.wk))) :=
    .conv (natInd c indL db) (famPL c db)
  have cN := c.cons (natG c)
  have tyI : Der (N :: Γ) (.ty (idL (var 0) b.wk)) :=
    .el (idLU cN (.var (natG c)) (.wk (natG c) db))
  .reflect (castD (by closed) (.app (natG c) tyI h da)) (plusG c (succG c da) db)
    (succG c (plusG c da db))

/-! ## (c) `∀n. ∃k. n = k + k ∨ n = succ (k + k)` -/

/-- `ite b (n = k + k) (n = succ (k + k))`, over `b : 2`; `n` and `k` are in the context of `b`'s
binder. -/
abbrev EO (n k : Raw) : Raw :=
  ite univ (var 0) (id N n.wk (plus k.wk k.wk)) (id N n.wk (succ (plus k.wk k.wk)))
/-- `Σ k:ℕ. Σ b:2. ite b (n = k + k) (n = succ (k + k))`. -/
abbrev QC (n : Raw) : Raw := sig N (sig bool (EO n.wk (var 0)))
/-- The family `λn. QC n`. -/
abbrev PC : Raw := lam N univ (QC (var 0))

section
variable {Γ : List Raw} (c : Ctx Γ)

def EOU {n k : Raw} (dn : Der Γ (.tm n N)) (dk : Der Γ (.tm k N)) :
    Der (bool :: Γ) (.tm (EO n k) univ) :=
  have cB := c.cons (boolG c)
  have nB : Der (bool :: Γ) (.tm n.wk N) := .wk (boolG c) dn
  have kB : Der (bool :: Γ) (.tm k.wk N) := .wk (boolG c) dk
  .ite (C := univ) (univG (cB.cons (boolG cB))) (.var (boolG c))
    (.idU (liftC rfl dN cB) nB (plusG cB kB kB))
    (.idU (liftC rfl dN cB) nB (succG cB (plusG cB kB kB)))

def QCU {n : Raw} (dn : Der Γ (.tm n N)) : Der Γ (.tm (QC n) univ) :=
  have cN := c.cons (natG c)
  .sigU (liftC rfl dN c) (.sigU (liftC rfl .bool cN) (EOU cN (.wk (natG c) dn) (.var (natG c))))

/-- `PC t ≡ QC t`. -/
def famPC {t : Raw} (dt : Der Γ (.tm t N)) : Der Γ (.eqty (fam PC t) (QC t)) :=
  have hA := addR_closed
  .elEq (castD (by closed) (.beta (QCU (c.cons (natG c)) (.var (natG c))) dt))

/-- `ite tt A B ≡ A` and `ite ff A B ≡ B`, for `EO n k`. -/
def eoT {n k : Raw} (dn : Der Γ (.tm n N)) (dk : Der Γ (.tm k N)) :
    Der Γ (.eqty ((EO n k).inst tt) (id N n (plus k k))) :=
  have hA := addR_closed
  have cB := c.cons (boolG c)
  castD (by closed) (.elEq (.iteT (C := univ) (univG cB) (.idU (liftC rfl dN c) dn (plusG c dk dk))
    (.idU (liftC rfl dN c) dn (succG c (plusG c dk dk)))))

def eoF {n k : Raw} (dn : Der Γ (.tm n N)) (dk : Der Γ (.tm k N)) :
    Der Γ (.eqty ((EO n k).inst ff) (id N n (succ (plus k k)))) :=
  have hA := addR_closed
  have cB := c.cons (boolG c)
  castD (by closed) (.elEq (.iteF (C := univ) (univG cB) (.idU (liftC rfl dN c) dn (plusG c dk dk))
    (.idU (liftC rfl dN c) dn (succG c (plusG c dk dk)))))

/-- `⟨k, ⟨b, refl x⟩⟩ : QC n`, from `refl x : (EO n k).inst b`. -/
def pairQC {n k b x : Raw} (dn : Der Γ (.tm n N)) (dk : Der Γ (.tm k N))
    (dbool : Der Γ (.tm b bool))
    (dr : Der Γ (.tm (refl N x) ((EO n k).inst b))) :
    Der Γ (.tm (pair N (sig bool (EO n.wk (var 0))) k (pair bool (EO n k) b (refl N x))) (QC n)) :=
  have hA := addR_closed
  have cN := c.cons (natG c)
  have tyS : Der (N :: Γ) (.ty (sig bool (EO n.wk (var 0)))) :=
    .el (.sigU (liftC rfl .bool cN) (EOU cN (.wk (natG c) dn) (.var (natG c))))
  .pair tyS dk (castD (by closed) (.pair (.el (EOU c dn dk)) dbool dr))

end

def dPC : Der [] (.tm PC (pi N univ)) := .lam N_ty (QCU c1 (.var N_ty))

theorem PC_closed : Closed PC := .of_sub fun _ => have hA := addR_closed; by closed

/-- The case `zero`: `⟨0, ⟨tt, refl 0⟩⟩ : QC 0`, since `0 + 0 ≡ 0`. -/
abbrev zC : Raw :=
  pair N (sig bool (EO zero.wk (var 0))) zero (pair bool (EO zero zero) tt (refl N zero))

def dzC : Der [] (.tm zC (fam PC zero)) :=
  have r : Der [] (.tm (refl N zero) (id N zero (plus zero zero))) :=
    reflN2 .nil dZero (.rfl dZero) (plus_zero .nil dZero)
  .conv (pairQC .nil dZero dZero .tt (.conv r (.symTy (eoT .nil dZero dZero))))
    (.symTy (famPC .nil dZero))

/-! ### The case `succ`

In the context `n : ℕ, ih : PC n`: `k = fst ih`, `q = snd ih`, `b = fst q` and `p = snd q`; by
cases on `b`, with the motive `M b = ite b (n = k + k) (n = succ (k + k)) → QC (succ n)`, applied
to `p`. -/

/-- The context `n : ℕ, ih : PC n`. -/
abbrev ΔC : List Raw := [fam PC (var 0), N]
def tyPC0 : Der [N] (.ty (fam PC (var 0))) := famTy c1 PC_closed dPC (.var N_ty)
def cC : Ctx ΔC := .cons c1 tyPC0

/-- `Σ b:2. ite b (n = k + k) (n = succ (k + k))`, over `k`. -/
abbrev KT : Raw := sig bool (EO (var 2) (var 0))
abbrev kC : Raw := fst N KT (var 0)
abbrev qC : Raw := snd N KT (var 0)
abbrev bC : Raw := fst bool (EO (var 1) kC) qC
abbrev pC : Raw := snd bool (EO (var 1) kC) qC
/-- The motive, over `b`. -/
abbrev MC : Raw := pi (EO (var 1) kC) (QC (succ (var 3)))

/-- The case `b = tt`: from `p : n = k + k`, `⟨k, ⟨ff, refl (succ n)⟩⟩ : QC (succ n)`. -/
abbrev caseE : Raw := lam ((EO (var 1) kC).inst tt) (QC (succ (var 2)))
  (pair N (sig bool (EO (succ (var 2)).wk (var 0))) kC.wk
    (pair bool (EO (succ (var 2)) kC.wk) ff (refl N (succ (var 2)))))

/-- The case `b = ff`: from `p : n = succ (k + k)`, `⟨succ k, ⟨tt, refl (succ n)⟩⟩ : QC (succ n)`,
since `succ k + succ k ≡ succ (succ k + k) ≡ succ (succ (k + k))`. -/
abbrev caseO : Raw := lam ((EO (var 1) kC).inst ff) (QC (succ (var 2)))
  (pair N (sig bool (EO (succ (var 2)).wk (var 0))) (succ kC.wk)
    (pair bool (EO (succ (var 2)) (succ kC.wk)) tt (refl N (succ (var 2)))))

/-- The body of the case `succ`: `(ite b caseE caseO) p`. -/
abbrev bodyC : Raw :=
  app ((EO (var 1) kC).inst bC) (QC (succ (var 2))) (ite MC bC caseE caseO) pC

def nC : Der ΔC (.tm (var 1) N) := .wk tyPC0 (.var N_ty)

/-- `ih : QC n`. -/
def ihC : Der ΔC (.tm (var 0) (sig N KT)) :=
  have hA := addR_closed
  .conv (castD (by closed) (.var tyPC0)) (castD (by closed) (famPC cC nC))

def tyKT : Der (N :: ΔC) (.ty KT) :=
  have cN := cC.cons (natG cC)
  .el (.sigU (liftC rfl .bool cN) (castD (by closed) (EOU cN (.wk (natG cC) nC) (.var (natG cC)))))

def dkC : Der ΔC (.tm kC N) := .fst (natG cC) tyKT ihC

def tyBT : Der (bool :: ΔC) (.ty (EO (var 1) kC)) := .el (EOU cC nC dkC)

def dqC : Der ΔC (.tm qC (sig bool (EO (var 1) kC))) :=
  have hA := addR_closed
  castD (by closed) (.snd (natG cC) tyKT ihC)

def dbC : Der ΔC (.tm bC bool) := .fst (boolG cC) tyBT dqC

def dpC : Der ΔC (.tm pC ((EO (var 1) kC).inst bC)) := .snd (boolG cC) tyBT dqC

/-- The type of `p` at `b`, and the context `ΔC, p`. -/
def tyPb {b : Raw} (db : Der ΔC (.tm b bool)) : Der ΔC (.ty ((EO (var 1) kC).inst b)) :=
  have hA := addR_closed
  .el (castD (by closed) (.sub (EOU cC nC dkC) db))

/-- The case `b = tt`. -/
def dCaseE : Der ΔC (.tm caseE (MC.inst tt)) :=
  have hA := addR_closed
  have tyP := tyPb (ttG cC)
  have c := cC.cons tyP
  have n : Der _ (.tm (var 2) N) := .wk tyP nC
  have k : Der _ (.tm kC.wk N) := .wk tyP dkC
  have p : Der _ (.tm (var 0) (id N (var 2) (plus kC.wk kC.wk))) :=
    .conv (castD (by closed) (.var tyP)) (castD (by closed) (.wk tyP (eoT cC nC dkC)))
  have r : Der _ (.eqtm (var 2) (plus kC.wk kC.wk) N) := .reflect p n (plusG c k k)
  have sn := succG c n
  have e : Der _ (.eqtm (succ (plus kC.wk kC.wk)) (succ (var 2)) N) :=
    .sym (succCong c n (plusG c k k) r)
  have rf : Der _ (.tm (refl N (succ (var 2))) (id N (succ (var 2)) (succ (plus kC.wk kC.wk)))) :=
    reflN2 c sn (.rfl sn) e
  castD (by closed) (.lam tyP (pairQC c sn k (ffG c) (.conv rf (.symTy (eoF c sn k)))))

/-- The case `b = ff`. -/
def dCaseO : Der ΔC (.tm caseO (MC.inst ff)) :=
  have hA := addR_closed
  have tyP := tyPb (ffG cC)
  have c := cC.cons tyP
  have n : Der _ (.tm (var 2) N) := .wk tyP nC
  have k : Der _ (.tm kC.wk N) := .wk tyP dkC
  have p : Der _ (.tm (var 0) (id N (var 2) (succ (plus kC.wk kC.wk)))) :=
    .conv (castD (by closed) (.var tyP)) (castD (by closed) (.wk tyP (eoF cC nC dkC)))
  have kk := plusG c k k
  have r : Der _ (.eqtm (var 2) (succ (plus kC.wk kC.wk)) N) := .reflect p n (succG c kk)
  have sn := succG c n
  have sk := succG c k
  -- `succ k + succ k ≡ succ (succ k + k) ≡ succ (succ (k + k)) ≡ succ n`
  have e : Der _ (.eqtm (plus (succ kC.wk) (succ kC.wk)) (succ (var 2)) N) :=
    .tr (plus_succ c sk k) (.tr (succCong c (plusG c sk k) (succG c kk) (dSuccPlus c k k))
      (.sym (succCong c n (succG c kk) r)))
  have rf : Der _
      (.tm (refl N (succ (var 2))) (id N (succ (var 2)) (plus (succ kC.wk) (succ kC.wk)))) :=
    reflN2 c sn (.rfl sn) e
  castD (by closed) (.lam tyP (pairQC c sn sk (ttG c) (.conv rf (.symTy (eoT c sn sk)))))

/-- `n : ℕ, ih : PC n ⊢ (ite b caseE caseO) p : PC (succ n)`. -/
def dBodyC : Der ΔC (.tm bodyC (fam PC (succ (var 1)))) :=
  have hA := addR_closed
  have cB := (cC.cons (boolG cC)).cons tyBT
  have tyM : Der (bool :: ΔC) (.ty MC) :=
    .pi tyBT (.el (QCU cB (succG cB (.wk tyBT (.wk (boolG cC) nC)))))
  have dIte : Der ΔC (.tm (ite MC bC caseE caseO)
      (pi ((EO (var 1) kC).inst bC) (QC (succ (var 2))))) :=
    castD (by closed) (.ite tyM dbC dCaseE dCaseO)
  have tyD := tyPb dbC
  have cD := cC.cons tyD
  have dApp : Der ΔC (.tm bodyC (QC (succ (var 1)))) :=
    castD (by closed) (.app tyD (.el (QCU cD (succG cD (.wk tyD nC)))) dIte dpC)
  .conv dApp (.symTy (famPC cC (succG cC nC)))

/-- The case `succ`, as a closed term. -/
abbrev SC : Raw := lam N (pi (fam PC (var 0)) (fam PC (succ (var 1))))
  (lam (fam PC (var 0)) (fam PC (succ (var 1))) bodyC)

/-- The data of the induction (c). -/
def indC : Ind where
  P := PC
  z := zC
  S := SC
  hP := PC_closed
  hz := .of_sub fun _ => have hA := addR_closed; by closed
  hS := .of_sub fun _ => have hA := addR_closed; by closed
  dP := dPC
  dz := dzC
  dS := .lam N_ty (.lam tyPC0 dBodyC)

theorem exC_ty : exC.ty = pi N (QC (var 0)) := by
  have hA := addR_closed
  simp only [exC, AFml.ty, ATm.tm]; closed

/-- (c) `⊢ λn. natRec PC zC SC n : ∀n. ∃k. n = k + k ∨ n = succ (k + k)`. -/
def dC : Der [] (.tm (lam N (QC (var 0)) (natRec PC zC SC (var 0))) exC.ty) :=
  castD (by rw [exC_ty]; rfl)
    (.lam N_ty (.conv (natInd c1 indC (.var N_ty)) (famPC c1 (.var N_ty))))

/-! ## The statements in ZFC

`arithmetic` turns the three derivations into ZFC theorems `(∃U. GU(U)) → φ.zfc`. -/

section
open Fml Tac Lib Bridge

theorem exA_zfc : Prf ZFC [] (.imp (fml% ∃ u, GUf⟨u⟩) exA.zfc) := arithmetic exA ⟨dA⟩
theorem exB_zfc : Prf ZFC [] (.imp (fml% ∃ u, GUf⟨u⟩) exB.zfc) := arithmetic exB ⟨dB⟩
theorem exC_zfc : Prf ZFC [] (.imp (fml% ∃ u, GUf⟨u⟩) exC.zfc) := arithmetic exC ⟨dC⟩

#print axioms arithmetic
#print axioms arithContradiction
#print axioms exC_zfc

/-! ## The formulas `φ.zfc`, printed

`o = ω`, `c = a + b` and `c = a · b` are abbreviated by templates. `Omega`, `Add` and `Mul` are
printed in full below them. -/

/-- The templates of `ω`, `+` and `×`. -/
def arithT : List Print.Tmpl :=
  [⟨Omega.ap [0], 1, .defn 0 fun _ => "ω"⟩,
   ⟨Add.ap [0, 1, 2], 3, .defn 0 fun v => s!"{v[1]!} + {v[2]!}"⟩,
   ⟨Mul.ap [0, 1, 2], 3, .defn 0 fun v => s!"{v[1]!} · {v[2]!}"⟩]

#eval Print.fml arithT [] exA.zfc
#eval Print.fml arithT [] exB.zfc
#eval Print.fml arithT [] exC.zfc

-- `x0 = ω`, `x0 = x1 + x2` and `x0 = x1 · x2`, in full (`·` refers to `+`)
#eval Print.fml [] [] (Omega.ap [0])
#eval Print.fml [] [] (Add.ap [0, 1, 2])
#eval Print.fml (arithT.drop 1 |>.take 1) [] (Mul.ap [0, 1, 2])

end

end TTinZFC.ArithmeticExamples
