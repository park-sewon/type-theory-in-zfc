import Coherence.Coherent
/-!
# (e) Soundness

A derivation of `Γ ⊢ j` gives an interpretation of `Γ` and one of `j` over it
(`SoundnessStatement`). It is derived from a stronger statement, proved by recursion on the
derivation: `Γ` has an interpretation, and `j` has one over *every* interpretation of `Γ`
(`sound`). A rule whose premises extend `Γ` by `A` takes the interpretation of `A` from the
premise `Γ ⊢ A type`.

The rules use reindexing (c) for weakening and substitution, and coherence (d) wherever two
premises interpret the same raw term: the interpretations of `A` in `t : A` and in `A ≡ B` are
equal.
-/

namespace TTinZFC.Coherence

universe u v w u' v' w'

variable {C : ECat.{u, v, w}} {M : ECwF.{u, v, w, u', v', w'} C}

/-! ## Raw lemmas -/

theorem Raw.upR_id : Raw.upR id = id := by
  funext i; cases i <;> rfl

theorem Raw.ren_id : ∀ t : Raw, t.ren id = t
  | .var _ => rfl
  | .univ => rfl
  | .pi A B => by rw [Raw.ren, Raw.upR_id, Raw.ren_id A, Raw.ren_id B]
  | .lam A B t => by rw [Raw.ren, Raw.upR_id, Raw.ren_id A, Raw.ren_id B, Raw.ren_id t]
  | .app A B f a => by
    rw [Raw.ren, Raw.upR_id, Raw.ren_id A, Raw.ren_id B, Raw.ren_id f, Raw.ren_id a]

/-! ## Morphisms -/

section
variable {X : C.Obj}

/-- Sections of equal terms are equal. -/
def secCongr {A : M.Ty X} {a a' : M.Tm X A} (h : TmH M a a') : C.Eq (sec M a) (sec M a') :=
  homExt (C.trans (sec_p a) (C.symm (sec_p a'))) (TmH.trans (sec_q a) (TmH.trans h (TmH.symm (sec_q a'))))

/-- For `A = A'`, `liftE id E : X.A' → X.A` is inverse to `extEq : X.A → X.A'`. -/
def swapE {A A' : M.Ty X} (eA : M.TyEq A A') : M.TyEq A' (M.subTy A (C.id X)) :=
  M.tyTrans (M.tySymm eA) (M.tySymm (M.subTy_id A))

def swap_extEq {A A' : M.Ty X} (eA : M.TyEq A A') :
    C.Eq (C.comp (liftE (C.id X) (swapE eA)) (extEq M eA)) (C.id (M.ext X A)) :=
  homExt
    (C.trans (pComp (liftE_p (C.id X) (swapE eA)) _)
      (C.trans (C.comp_congr (C.id_comp _) (C.refl _))
        (C.trans (extEq_p eA) (C.symm (C.comp_id _)))))
    (TmH.trans (qComp (liftE_q (C.id X) (swapE eA)) _)
      (TmH.trans (extEq_q eA) (TmH.symm (TmH.subId _))))

/-- A type over `X.A'` equal to `T` along `liftE id` is equal to it along `extEq`. -/
def swapTyEq {A A' : M.Ty X} (eA : M.TyEq A A') {T : M.Ty (M.ext X A)} {T' : M.Ty (M.ext X A')}
    (h : M.TyEq T' (M.subTy T (liftE (C.id X) (swapE eA)))) :
    M.TyEq T (M.subTy T' (extEq M eA)) :=
  M.tyTrans (M.tySymm (M.subTy_id T))
    (M.tyTrans (tyHom T (C.symm (swap_extEq eA))) (M.tyTrans (M.subTy_comp T _ _) (tySub (M.tySymm h) _)))

/-- A term over `X.A'` equal to `u` along `liftE id` is equal to it along `extEq`. -/
def swapTmEq {A A' : M.Ty X} (eA : M.TyEq A A') {T : M.Ty (M.ext X A)} {T' : M.Ty (M.ext X A')}
    {u : M.Tm (M.ext X A) T} {u' : M.Tm (M.ext X A') T'}
    (h : TmH M u' (M.subTm u (liftE (C.id X) (swapE eA)))) :
    TmH M u (M.subTm u' (extEq M eA)) :=
  TmH.trans (TmH.symm (TmH.subId u))
    (TmH.trans (TmH.subHom u (C.symm (swap_extEq eA))) (TmH.trans (TmH.subComp u _ _) (TmH.sub (TmH.symm h) _)))

/-- η: `liftE p E ∘ ⟨id, q⟩ = id` on `X.A`. -/
def etaHom {A : M.Ty X} {A' : M.Ty (M.ext X A)} (E : M.TyEq A' (M.subTy A (M.p A)))
    (ev : M.TyEq (M.subTy A (M.p A)) A') :
    C.Eq (C.comp (liftE (M.p A) E) (sec M (M.conv ev (M.q A)))) (C.id (M.ext X A)) :=
  homExt
    (C.trans (pComp (liftE_p (M.p A) E) _)
      (C.trans (C.symm (C.assoc _ _ _)) (C.comp_congr (C.refl _) (sec_p _))))
    (TmH.trans (qComp (liftE_q (M.p A) E) _)
      (TmH.trans (sec_q _) (TmH.trans (TmH.conv ev _) (TmH.symm (TmH.subId _)))))

end

variable (S : UPi M)

/-- Application to a converted function. -/
def appConv {X : C.Obj} {A : M.Ty X} {B : M.Ty (M.ext X A)} (e : M.TyEq (S.Pi A B) (S.Pi A B))
    (f : M.Tm X (S.Pi A B)) (a : M.Tm X A) : TmH M (S.app (M.conv e f) a) (S.app f a) :=
  S.app_congr (M.tyRefl A) (M.tyTrans (M.tySymm (M.subTy_id B)) (tyHom B (C.symm (extEq_id _))))
    (TmH.conv e f) (TmH.refl a)

/-! ## Interpretations -/

/-- The interpretations of `Type` as a type are `U`. -/
def univTy {X : C.Obj} {ρ : Env M X} :
    (y : (ITy S .univ X ρ).Carrier) → M.TyEq ((ITy S .univ X ρ).ty y) (S.U X)
  | .inl _ => M.tyRefl _
  | .inr y => y.1.elim

/-- The section of an interpretation of `a` interprets the substitution `a, 0, 1, …`. -/
def Interprets.single {X : C.Obj} {ρ : Env M X} {a : Raw} (xa : (ITm S a X ρ).Carrier)
    {A : M.Ty X} (E : M.TyEq ((ITm S a X ρ).ty xa) A) :
    Interprets S (sec M (M.conv E ((ITm S a X ρ).tm xa))) (Raw.single a) (ρ.ext A) ρ
  | 0, _ => ⟨xa, TmH.symm (TmH.trans (sec_q _) (TmH.conv E _))⟩
  | i + 1, h =>
    have hi : i < ρ.length := by simpa [Env.length_ext] using h
    ⟨⟨⟨hi⟩⟩, TmH.symm (TmH.trans (TmH.subSigmaEq (Env.get_ext_succ ρ A i hi) _)
      (TmH.trans (TmH.symm (TmH.subComp _ _ _)) (TmH.trans (TmH.subHom _ (sec_p _)) (TmH.subId _))))⟩

/-- Along an equality of the raw terms of the target. -/
def castY {X Y : C.Obj} {σ : C.Hom Y X} {ρ' : Env M Y} {F : TmFam M X} {G : TyFam M X}
    {t₁ t₂ : Raw} (e : t₁ = t₂) (r : RTm σ F (ITm S t₁ Y ρ') × RTy σ G (ITy S t₁ Y ρ')) :
    RTm σ F (ITm S t₂ Y ρ') × RTy σ G (ITy S t₂ Y ρ') :=
  match t₂, e with | _, rfl => r

/-- A morphism that respects the variables reindexes the interpretations of `t` to ones of
`t`. -/
def transport {X Y : C.Obj} {σ : C.Hom Y X} {ρ : Env M X} {ρ' : Env M Y} (R : Respects σ ρ ρ')
    (t : Raw) : RTm σ (ITm S t X ρ) (ITm S t Y ρ') × RTy σ (ITy S t X ρ) (ITy S t Y ρ') :=
  castY S (Raw.ren_id t) (renameI S σ id R.2 t)

/-- The interpretations of a judgement, reindexed along `σ` for a map of raw terms. -/
def JI.map {X Y : C.Obj} {σ : C.Hom Y X} {ρ : Env M X} {ρ' : Env M Y} (f : Raw → Raw)
    (rtm : ∀ t, RTm σ (ITm S t X ρ) (ITm S (f t) Y ρ'))
    (rty : ∀ t, RTy σ (ITy S t X ρ) (ITy S (f t) Y ρ')) : (j : J) → JI S X ρ j → JI S Y ρ' (j.map f)
  | .ty A, x => (rty A x).1
  | .tm t A, ⟨x, y, e⟩ =>
    ⟨(rtm t x).1, (rty A y).1, M.tyTrans (rtm t x).2.1 (M.tyTrans (tySub e σ) (M.tySymm (rty A y).2))⟩
  | .eqty A B, ⟨x, y, e⟩ =>
    ⟨(rty A x).1, (rty B y).1, M.tyTrans (rty A x).2 (M.tyTrans (tySub e σ) (M.tySymm (rty B y).2))⟩
  | .eqtm t s A, ⟨x, y, z, e, h⟩ =>
    ⟨(rtm t x).1, (rtm s y).1, (rty A z).1,
      M.tyTrans (rtm t x).2.1 (M.tyTrans (tySub e σ) (M.tySymm (rty A z).2)),
      TmH.trans (rtm t x).2 (TmH.trans (TmH.sub h σ) (TmH.symm (rtm s y).2))⟩

/-- The object of an interpretation of a context. -/
abbrev ob {Γ : List Raw} (c : (ctxI S Γ).1) : C.Obj := ((ctxI S Γ).2 c).1
/-- The environment of an interpretation of a context. -/
abbrev en {Γ : List Raw} (c : (ctxI S Γ).1) : Env M (ob S c) := ((ctxI S Γ).2 c).2

/-- The stronger statement: an interpretation of `Γ`, and one of `j` over every interpretation
of `Γ`. -/
abbrev SoundG (Γ : List Raw) (j : J) : Type w' :=
  (ctxI S Γ).1 × ((c : (ctxI S Γ).1) → JI S (ob S c) (en S c) j)

/-- **Soundness**, in the stronger form, by recursion on the derivation. -/
def sound : {Γ : List Raw} → {j : J} → Der Γ j → SoundG S Γ j
  | _, _, .var (A := A) d =>
    let r := sound d
    (⟨r.1, r.2 r.1⟩, fun ⟨c, a⟩ =>
      let y := (renameI S _ Nat.succ (Renames.wk (en S c) ((ITy S A _ _).ty a)) A).2 a
      ⟨⟨⟨Nat.zero_lt_succ _⟩⟩, y.1, M.tySymm y.2⟩)
  | _, _, .wk (A := A) (j := j) dA d =>
    let rA := sound dA
    let r := sound d
    (⟨rA.1, rA.2 rA.1⟩, fun ⟨c, a⟩ =>
      let W := Renames.wk (en S c) ((ITy S A _ _).ty a)
      JI.map S Raw.wk (fun t => (renameI S _ _ W t).1) (fun t => (renameI S _ _ W t).2) j (r.2 c))
  | _, _, .sub (a := a) (j := j) d da =>
    let r := sound d
    let ra := sound da
    (ra.1, fun c =>
      let x := ra.2 c
      let I := Interprets.single S x.1 x.2.2
      JI.map S (Raw.inst · a) (fun t => (reindexing S _ _ I t).1) (fun t => (reindexing S _ _ I t).2)
        j (r.2 ⟨c, x.2.1⟩))
  | _, _, .rflTy d =>
    let r := sound d
    (r.1, fun c => ⟨r.2 c, r.2 c, M.tyRefl _⟩)
  | _, _, .symTy d =>
    let r := sound d
    (r.1, fun c => let x := r.2 c; ⟨x.2.1, x.1, M.tySymm x.2.2⟩)
  | _, _, .trTy (B := B) d d' =>
    let r := sound d
    let r' := sound d'
    (r.1, fun c =>
      let x := r.2 c
      let y := r'.2 c
      ⟨x.1, y.2.1, M.tyTrans x.2.2 (M.tyTrans (cohTy S B y.1 x.2.1) y.2.2)⟩)
  | _, _, .rfl d =>
    let r := sound d
    (r.1, fun c => let x := r.2 c; ⟨x.1, x.1, x.2.1, x.2.2, TmH.refl _⟩)
  | _, _, .sym d =>
    let r := sound d
    (r.1, fun c =>
      let ⟨x, y, z, e, h⟩ := r.2 c
      ⟨y, x, z, M.tyTrans (M.tySymm h.1) e, TmH.symm h⟩)
  | _, _, .tr (s := s) d d' =>
    let r := sound d
    let r' := sound d'
    (r.1, fun c =>
      let ⟨x, y, z, e, h⟩ := r.2 c
      let ⟨y', w, _, _, h'⟩ := r'.2 c
      ⟨x, w, z, e, TmH.trans h (TmH.trans (cohTm S s y' y) h')⟩)
  | _, _, .conv (A := A) d d' =>
    let r := sound d
    let r' := sound d'
    (r.1, fun c =>
      let ⟨x, y, e⟩ := r.2 c
      let ⟨y', z, e'⟩ := r'.2 c
      ⟨x, z, M.tyTrans e (M.tyTrans (cohTy S A y' y) e')⟩)
  | _, _, .convEq (A := A) d d' =>
    let r := sound d
    let r' := sound d'
    (r.1, fun c =>
      let ⟨x, y, z, e, h⟩ := r.2 c
      let ⟨z', w, e'⟩ := r'.2 c
      ⟨x, y, w, M.tyTrans e (M.tyTrans (cohTy S A z' z) e'), h⟩)
  | _, _, .congTy (A := A) (B := B) (a := a) (a' := a') dB da da' daa =>
    let rB := sound dB
    let ra := sound da
    let ra' := sound da'
    let raa := sound daa
    (ra.1, fun c =>
      let ⟨xa, ya, ea⟩ := ra.2 c
      let ⟨xa', ya', ea'⟩ := ra'.2 c
      let ⟨u, u', _, _, h⟩ := raa.2 c
      let b := rB.2 ⟨c, ya⟩
      let ea'' := M.tyTrans ea' (cohTy S A ya ya')
      let y := (reindexing S _ _ (Interprets.single S xa ea) B).2 b
      let y' := (reindexing S _ _ (Interprets.single S xa' ea'') B).2 b
      let hs := secCongr (TmH.convL ea (TmH.convR ea''
        (TmH.trans (cohTm S a u xa) (TmH.trans h (cohTm S a' xa' u')))))
      ⟨y.1, y'.1, M.tyTrans y.2 (M.tyTrans (tyHom _ hs) (M.tySymm y'.2))⟩)
  | _, _, .cong (A := A) (B := B) (t := t) (a := a) (a' := a') dt da da' daa =>
    let rt := sound dt
    let ra := sound da
    let ra' := sound da'
    let raa := sound daa
    (ra.1, fun c =>
      let ⟨xa, ya, ea⟩ := ra.2 c
      let ⟨xa', ya', ea'⟩ := ra'.2 c
      let ⟨u, u', _, _, h⟩ := raa.2 c
      let ⟨xt, xb, et⟩ := rt.2 ⟨c, ya⟩
      let ea'' := M.tyTrans ea' (cohTy S A ya ya')
      let I := Interprets.single S xa ea
      let yt := (reindexing S _ _ I t).1 xt
      let yt' := (reindexing S _ _ (Interprets.single S xa' ea'') t).1 xt
      let yB := (reindexing S _ _ I B).2 xb
      let hs := secCongr (TmH.convL ea (TmH.convR ea''
        (TmH.trans (cohTm S a u xa) (TmH.trans h (cohTm S a' xa' u')))))
      ⟨yt.1, yt'.1, yB.1, M.tyTrans yt.2.1 (M.tyTrans (tySub et _) (M.tySymm yB.2)),
        TmH.trans yt.2 (TmH.trans (TmH.subHom _ hs) (TmH.symm yt'.2))⟩)
  | _, _, .univ => (⟨⟩, fun _ => .inl ⟨⟩)
  | _, _, .el d =>
    let r := sound d
    (r.1, fun c => let ⟨x, y, e⟩ := r.2 c; .inr ⟨x, M.tyTrans e (univTy S y)⟩)
  | _, _, .elEq d =>
    let r := sound d
    (r.1, fun c =>
      let ⟨x, y, z, e, h⟩ := r.2 c
      let eX := M.tyTrans e (univTy S z)
      let eY := M.tyTrans (M.tySymm h.1) eX
      ⟨.inr ⟨x, eX⟩, .inr ⟨y, eY⟩, S.El_congr (TmH.toEq (TmH.convL eX (TmH.convR eY h)))⟩)
  | _, _, .pi dA dB =>
    let rA := sound dA
    let rB := sound dB
    (rA.1, fun c => let a := rA.2 c; .inl ⟨a, rB.2 ⟨c, a⟩⟩)
  | _, _, .piU dA dB =>
    let rA := sound dA
    let rB := sound dB
    (rA.1, fun c =>
      let ⟨xa, ya, ea⟩ := rA.2 c
      let eA := M.tyTrans ea (univTy S ya)
      let ⟨xb, yb, eb⟩ := rB.2 ⟨c, .inr ⟨xa, eA⟩⟩
      ⟨⟨xa, eA, xb, M.tyTrans eb (univTy S yb)⟩, .inl ⟨⟩, M.tyRefl _⟩)
  | _, _, .piEq (A' := A') (B' := B') dA dB =>
    let rA := sound dA
    let rB := sound dB
    (rA.1, fun c =>
      let ⟨a, a', eA⟩ := rA.2 c
      let ⟨b, b'', eB⟩ := rB.2 ⟨c, a⟩
      let rb := (transport S (Respects.up (Respects.id (en S c)) (swapE eA)) B').2 b''
      ⟨.inl ⟨a, b⟩, .inl ⟨a', rb.1⟩, S.Pi_congr eA (M.tyTrans eB (swapTyEq eA rb.2))⟩)
  | _, _, .lam dA dt =>
    let rA := sound dA
    let rt := sound dt
    (rA.1, fun c =>
      let a := rA.2 c
      let ⟨xt, xb, et⟩ := rt.2 ⟨c, a⟩
      ⟨⟨a, xb, xt, et⟩, .inl ⟨a, xb⟩, M.tyRefl _⟩)
  | _, _, .lamEq (B := B) (B' := B') (t' := t') dA dB dt =>
    let rA := sound dA
    let rB := sound dB
    let rt := sound dt
    (rA.1, fun c =>
      let ⟨a, a', eA⟩ := rA.2 c
      let ⟨b, b'', eB⟩ := rB.2 ⟨c, a⟩
      let ⟨x, x'', z, ex, h⟩ := rt.2 ⟨c, a⟩
      let R := Respects.up (Respects.id (en S c)) (swapE eA)
      let rb := (transport S R B').2 b''
      let rx := (transport S R t').1 x''
      let e1 := M.tyTrans ex (cohTy S B b z)
      let e' := M.tyTrans rx.2.1
        (M.tyTrans (tySub (M.tyTrans (M.tySymm h.1) (M.tyTrans e1 eB)) _) (M.tySymm rb.2))
      ⟨⟨a, b, x, e1⟩, ⟨a', rb.1, rx.1, e'⟩, .inl ⟨a, b⟩, M.tyRefl _,
        S.lam_congr eA (TmH.convL e1 (TmH.trans h
          (TmH.trans (swapTmEq eA rx.2) (TmH.sub (TmH.symm (TmH.conv e' _)) _))))⟩)
  | _, _, .app (A := A) (B := B) (f := f) dA dB df da =>
    let rA := sound dA
    let rB := sound dB
    let rf := sound df
    let ra := sound da
    (rA.1, fun c =>
      let aT := rA.2 c
      let b := rB.2 ⟨c, aT⟩
      let ⟨xf, yf, ef⟩ := rf.2 c
      let ⟨xa, ya, ea⟩ := ra.2 c
      let ef' := M.tyTrans ef (cohTy S (.pi A B) (.inl ⟨aT, b⟩) yf)
      let ea' := M.tyTrans ea (cohTy S A aT ya)
      let yB := (reindexing S _ _ (Interprets.single S xa ea') B).2 b
      ⟨⟨aT, b, xf, xa, ef', ea'⟩, yB.1, M.tySymm yB.2⟩)
  | _, _, .appEq (A := A) (B := B) (B' := B') dA dB df da =>
    let rA := sound dA
    let rB := sound dB
    let rf := sound df
    let ra := sound da
    (rA.1, fun c =>
      let ⟨aT, aT', eA⟩ := rA.2 c
      let ⟨b, b'', eB⟩ := rB.2 ⟨c, aT⟩
      let ⟨xf, xf', zf, ef, hf⟩ := rf.2 c
      let ⟨xa, xa', za, ea, ha⟩ := ra.2 c
      let rb := (transport S (Respects.up (Respects.id (en S c)) (swapE eA)) B').2 b''
      let eBs := M.tyTrans eB (swapTyEq eA rb.2)
      let ef1 := M.tyTrans ef (cohTy S (.pi A B) (.inl ⟨aT, b⟩) zf)
      let ea1 := M.tyTrans ea (cohTy S A aT za)
      let ef2 := M.tyTrans (M.tySymm hf.1) (M.tyTrans ef1 (S.Pi_congr eA eBs))
      let ea2 := M.tyTrans (M.tySymm ha.1) (M.tyTrans ea1 eA)
      let yB := (reindexing S _ _ (Interprets.single S xa ea1) B).2 b
      ⟨⟨aT, b, xf, xa, ef1, ea1⟩, ⟨aT', rb.1, xf', xa', ef2, ea2⟩, yB.1, M.tySymm yB.2,
        S.app_congr eA eBs (TmH.convL ef1 (TmH.convR ef2 hf)) (TmH.convL ea1 (TmH.convR ea2 ha))⟩)
  | _, _, .beta (B := B) (t := t) dt da =>
    let rt := sound dt
    let ra := sound da
    (ra.1, fun c =>
      let ⟨xa, ya, ea⟩ := ra.2 c
      let ⟨xt, xb, et⟩ := rt.2 ⟨c, ya⟩
      let I := Interprets.single S xa ea
      let yt := (reindexing S _ _ I t).1 xt
      let yB := (reindexing S _ _ I B).2 xb
      ⟨⟨ya, xb, ⟨ya, xb, xt, et⟩, xa, M.tyRefl _, ea⟩, yt.1, yB.1, M.tySymm yB.2,
        TmH.trans (appConv S _ _ _) (TmH.trans (TmH.ofEq (S.beta _ _))
          (TmH.trans (TmH.sub (TmH.conv et _) _) (TmH.symm yt.2)))⟩)
  | _, _, .eta (A := A) (B := B) (f := f) dA dB df =>
    let rA := sound dA
    let rB := sound dB
    let rf := sound df
    (rA.1, fun c =>
      let aT := rA.2 c
      let b := rB.2 ⟨c, aT⟩
      let ⟨xf, yf, ef⟩ := rf.2 c
      let ef' := M.tyTrans ef (cohTy S (.pi A B) (.inl ⟨aT, b⟩) yf)
      let W := Renames.wk (en S c) ((ITy S A _ _).ty aT)
      let wa := (renameI S _ _ W A).2 aT
      let wb := (renameI S _ _ (Renames.up W wa.2) B).2 b
      let wf := (renameI S _ _ W f).1 xf
      let ev := M.tySymm wa.2
      let efw := M.tyTrans wf.2.1 (M.tyTrans (tySub ef' _) (M.tySymm (piTyStep S _ wa.2 wb.2)))
      let eL := M.tyTrans (tySub wb.2 _) (M.tyTrans (M.tySymm (M.subTy_comp _ _ _))
        (M.tyTrans (tyHom _ (etaHom wa.2 ev)) (M.subTy_id _)))
      ⟨⟨aT, b, ⟨wa.1, wb.1, wf.1, ⟨⟨Nat.zero_lt_succ _⟩⟩, efw, ev⟩, eL⟩, xf, .inl ⟨aT, b⟩,
        M.tyRefl _,
        TmH.trans (S.eta _ _ (TmH.convL eL (S.app_congr wa.2 (codStep _ wa.2 wb.2)
          (TmH.convR _ (TmH.convSub efw ef' wf.2)) (TmH.conv ev _)))) (TmH.conv ef' _)⟩)

/-- **(e) Soundness.** -/
def soundness : SoundnessStatement S := fun d => ⟨(sound S d).1, (sound S d).2 (sound S d).1⟩

end TTinZFC.Coherence
