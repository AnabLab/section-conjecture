import SectionConjecture.LogBound.ArchOutput.CompiledMinus
import SectionConjecture.LogBound.FullRows.CompiledPlus

/-!
# The positive full row of a compiled complex reading

Lemma 22.1 (`lem:compile5`), Lemma 22.2 (`lem:pivot`), equations (22.1)–(22.3) and trchoice.tex
413–421, at the infinite place, for the positive sign. This is the complex analogue of
`FullRows.plus_eq_limit_of_absolute` and `FullRows.compiled_plus_eq_limit`, and the positive
half of `ArchOutput.CompiledMinus`.

The positive program of a window at the complex place (`Stack.Window.tensor`) differs from the
valued one (`Stack.Window.tensorₚ`) only by its scores, so the frame, last gates, shear and fills
of `FullRows.EvaluatePlus` are reused with the evaluation at a complex tuple. If at the window `k`
the leaf gates, the last gates `1 ⊗ T_b`, the block of the frequency cut and the fills are the
evaluations, at an archimedean port `⟨σ, z⟩` and relabelled along a plain wire, of gates, last
gates, the present projection and fills of a full row that converge absolutely at `z`, then the
positive price `plus q k` is the volume of the positive full row at that port, with the canonical
column scores `FullRows.canonicalScore u v q C₁ C₂`. As for the negative sign, the window is read
on the east side (`hbell`).

* `tensor_scores_eq`: the positive program of a struck window of evaluated gates is
  `FullRows.evalPlus`.
* `program_plus_A_apply`: the block identity for the positive sign, at a port of any place.
* `struck_plus_A_apply`, `struck_plus_A_apply_of_absolute`, `struck_scored_true`,
  `struck_plus_vol_eq_test`: the positive program of a struck window of evaluated gates has the
  volume of the positive full row at the archimedean port.
* `plus_eq_test`: the positive price of a complex reading at one window.
* `block_eq_proj`: with identity transfer at `k`, the block of a compiled complex reading is the
  present projection; `arch_block`: it is the relabelled evaluation of the full row's `qProj`.
* `compiled_plus_eq_test`: the positive price of a compiled complex reading
  (`ScanReading.Compiled.reading`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ArchOutput

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Window Schanuel.Pairing
open Schanuel.Circuit
open Pivot Matrix
open FullRows (Block Rows Cols Fills row canonicalScore proj futureSet presentSet relabel evalPlus)
open scoped Classical

variable {α : Type} {u v : Term α}

section Window

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X} {t : ℝ}

variable {S : Type} [CommRing S] (Φ : Matrix B.Leg B.Leg S →+* Matrix X X ℂ) (φ : S →+* ℂ)
  (hΦ : ∀ k, Φ (Matrix.scalar B.Leg k) = Matrix.scalar X (φ k))
  (gate : α → (Matrix B.Leg B.Leg S)ˣ) (f₁ f₂ : Matrix B.Leg B.Leg S)
  (L₁ L₂ : (Matrix B.Leg B.Leg S)ˣ) (Zq : Matrix B.Leg B.Leg S)

/-- **The positive program of a struck window of evaluated gates** is the positive program of
the evaluated gates, last gates, shear and fills, with the complex scores of the window. As for
the negative sign, the frame and fills are those of the unstruck full row. -/
theorem tensor_scores_eq (R q : ℝ)
    (T : Stack.Window B t (Branch.compile u) (SignalTerms.scores R q (Branch.compile v)))
    (hV : ∀ a, T.V a = Units.map Φ.toMonoidHom (gate a)) (hP₁ : T.P false = Φ f₁)
    (hP₂ : T.P true = Φ f₂) (Lw : Bool → (Matrix X X ℂ)ˣ)
    (hL₁ : Lw false = Units.map Φ.toMonoidHom L₁) (hL₂ : Lw true = Units.map Φ.toMonoidHom L₂)
    (Z : Matrix X X ℂ) (hZ : Z = Φ Zq) :
    T.tensor Lw Z = evalPlus u v Φ gate f₁ f₂ L₁ L₂ Zq T.scores T.scores_ne := by
  unfold Stack.Window.tensor evalPlus
  dsimp only
  rw [FullRows.minor_scores_eq, FullRows.stackFills_scores_eq, hP₁, hP₂,
    FullRows.stackLast_scores_eq, FullRows.stackMix_scores_eq, hL₁, hL₂, hZ,
    show T.V = fun a => Units.map Φ.toMonoidHom (gate a) from funext hV]
  rfl

include hΦ in
/-- **The block identity for the positive sign, at a port of any place.** As
`FullRows.program_plus_A_apply`: with a plain wire and `Φ` the evaluation `φ` followed by the
relabelling of the ports by `r`, every entry of the positive program of the evaluated gates with
column scalars `s` is the scalar of its column times the entry of the evaluated block of the
positive row of the images under `ι`, at the relabelled row. Here the port may be
archimedean. -/
theorem program_plus_A_apply {f : ValuationType} {L K : Type} [Field K] [CharZero K] [Fintype L]
    (ψ : ℚ →+* S) (ι : S →+* Puiseux L K) {Y : Finset ℝ} (hY : Y.Nonempty) (p : Port L K f)
    (hφ : ∀ N : Matrix B.Leg B.Leg S, p.evalM (N.map ι) = N.map φ)
    (r : X ≃ B.Leg) (hW : B.W.Plain r) (hΦr : ∀ N x y, Φ N x y = φ (N (r x) (r y)))
    (s : Cols u v ⊕ Fills → ℂ) (hs : ∀ j, s j ≠ 0) (score : Cols u v ⊕ Fills → ℝ)
    (i : Rows u v) (c : Cols u v ⊕ Fills) (x : X) (q : B.Leg) :
    (evalPlus u v Φ gate f₁ f₂ L₁ L₂ Zq s hs).A i c x q =
      s c * p.evalM ((row u v (M := B.W.gen.portLayout)
        (fun a => Units.map ι.mapMatrix.toMonoidHom (gate a))
        (Units.map ι.mapMatrix.toMonoidHom L₁) (Units.map ι.mapMatrix.toMonoidHom L₂)
        (Zq.map ι) (f₁.map ι) (f₂.map ι) true hY score).block i c) (r x) q := by
  rw [FullRows.program_plus_A Φ φ hΦ ψ gate f₁ f₂ L₁ L₂ Zq s hs,
    FullRows.row_true_block_map ι ψ, hφ]
  simp only [Stack.block, Matrix.map_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [hW.mul_mat, hΦr, Equiv.apply_symm_apply]

end Window

section Struck

variable {J K : Type} [Field K] [CharZero K] [Fintype J]
  {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X} {θ : ℝ}

/-- **The block identity for the positive program of a struck window of evaluated gates.** If
the gates, the last gates, the shear and the projections of a struck window are the evaluations
at `z`, relabelled along a plain wire, of gates, last gates, a shear and fills over
`absoluteRing σ z`, then every entry of its positive program is its complex score times the
entry of the evaluated block of the positive full row, at the archimedean port `⟨σ, z⟩`. -/
theorem struck_plus_A_apply (R q : ℝ)
    (T : Stack.Window B θ (Branch.compile u) (SignalTerms.scores R q (Branch.compile v)))
    {Y : Finset ℝ} (hY : Y.Nonempty) (σ : K →+* ℂ) (z : J → ℂ)
    (gate : α → (Matrix B.Leg B.Leg (absoluteRing σ z))ˣ)
    (f₁ f₂ : Matrix B.Leg B.Leg (absoluteRing σ z))
    (L₁ L₂ : (Matrix B.Leg B.Leg (absoluteRing σ z))ˣ) (Zq : Matrix B.Leg B.Leg (absoluteRing σ z))
    (r : X ≃ B.Leg) (hW : B.W.Plain r)
    (hV : ∀ a, T.V a = Units.map (relabel (evalRingHom σ z) r).toMonoidHom (gate a))
    (hP₁ : T.P false = relabel (evalRingHom σ z) r f₁)
    (hP₂ : T.P true = relabel (evalRingHom σ z) r f₂) (Lw : Bool → (Matrix X X ℂ)ˣ)
    (hL₁ : Lw false = Units.map (relabel (evalRingHom σ z) r).toMonoidHom L₁)
    (hL₂ : Lw true = Units.map (relabel (evalRingHom σ z) r).toMonoidHom L₂)
    (Zw : Matrix X X ℂ) (hZ : Zw = relabel (evalRingHom σ z) r Zq)
    (score : Cols u v ⊕ Fills → ℝ) (i : Rows u v) (c : Cols u v ⊕ Fills) (x : X)
    (y : B.Leg) :
    (T.tensor Lw Zw).A i c x y =
      T.scores c * (⟨σ, z⟩ : Port J K .arch).evalM ((row u v (M := B.W.gen.portLayout)
        (fun a => Units.map (absoluteRing σ z).subtype.mapMatrix.toMonoidHom (gate a))
        (Units.map (absoluteRing σ z).subtype.mapMatrix.toMonoidHom L₁)
        (Units.map (absoluteRing σ z).subtype.mapMatrix.toMonoidHom L₂)
        (Zq.map (absoluteRing σ z).subtype) (f₁.map (absoluteRing σ z).subtype)
        (f₂.map (absoluteRing σ z).subtype) true hY score).block i c) (r x) y := by
  rw [tensor_scores_eq _ gate f₁ f₂ L₁ L₂ Zq R q T hV hP₁ hP₂ Lw hL₁ hL₂ Zw hZ]
  exact program_plus_A_apply _ _ (FullRows.relabel_scalar _ r) gate f₁ f₂ L₁ L₂ Zq (ratAt σ z) _
    hY _ (arch_evalM σ z) r hW (FullRows.relabel_apply _ r) _ _ score i c x y

/-- **The positive block identity for a struck window, for gates over the Puiseux series.**
`struck_plus_A_apply` for leaf gates and last gates (with their inverses), a shear and fills of a
full row that converge absolutely at `z`, when the gates, last gates, shear and projections of
the window are their evaluations at the archimedean port `⟨σ, z⟩`, relabelled along a plain
wire. -/
theorem struck_plus_A_apply_of_absolute (R q : ℝ)
    (T : Stack.Window B θ (Branch.compile u) (SignalTerms.scores R q (Branch.compile v)))
    {Y : Finset ℝ} (hY : Y.Nonempty) (σ : K →+* ℂ) (z : J → ℂ)
    (G : α → (Block B.W.gen.portLayout J K)ˣ) (L₁ L₂ : (Block B.W.gen.portLayout J K)ˣ)
    (Zq F₁ F₂ : Block B.W.gen.portLayout J K)
    (hG : ∀ a, AbsoluteM σ z (G a).val) (hG' : ∀ a, AbsoluteM σ z (G a).inv)
    (hL₁ : AbsoluteM σ z L₁.val) (hL₁' : AbsoluteM σ z L₁.inv)
    (hL₂ : AbsoluteM σ z L₂.val) (hL₂' : AbsoluteM σ z L₂.inv)
    (hZq : AbsoluteM σ z Zq) (hF₁ : AbsoluteM σ z F₁) (hF₂ : AbsoluteM σ z F₂)
    (r : X ≃ B.Leg) (hW : B.W.Plain r)
    (hV : ∀ a, (T.V a).val = ((⟨σ, z⟩ : Port J K .arch).evalM (G a).val).submatrix r r)
    (hP₁ : T.P false = ((⟨σ, z⟩ : Port J K .arch).evalM F₁).submatrix r r)
    (hP₂ : T.P true = ((⟨σ, z⟩ : Port J K .arch).evalM F₂).submatrix r r)
    (Lw : Bool → (Matrix X X ℂ)ˣ)
    (hLw₁ : (Lw false).val = ((⟨σ, z⟩ : Port J K .arch).evalM L₁.val).submatrix r r)
    (hLw₂ : (Lw true).val = ((⟨σ, z⟩ : Port J K .arch).evalM L₂.val).submatrix r r)
    (Zw : Matrix X X ℂ) (hZw : Zw = ((⟨σ, z⟩ : Port J K .arch).evalM Zq).submatrix r r)
    (score : Cols u v ⊕ Fills → ℝ) (i : Rows u v) (c : Cols u v ⊕ Fills) (x : X)
    (y : B.Leg) :
    (T.tensor Lw Zw).A i c x y = T.scores c * (⟨σ, z⟩ : Port J K .arch).evalM
      ((row u v G L₁ L₂ Zq F₁ F₂ true hY score).block i c) (r x) y :=
  struck_plus_A_apply R q T hY σ z (fun a => liftUnitAbs (G a) (hG a) (hG' a)) (liftAbs F₁ hF₁)
    (liftAbs F₂ hF₂) (liftUnitAbs L₁ hL₁ hL₁') (liftUnitAbs L₂ hL₂ hL₂') (liftAbs Zq hZq) r hW
    (fun a => Units.ext ((hV a).trans (arch_submatrix σ z r _ (hG a))))
    (hP₁.trans (arch_submatrix σ z r F₁ hF₁)) (hP₂.trans (arch_submatrix σ z r F₂ hF₂)) Lw
    (Units.ext (hLw₁.trans (arch_submatrix σ z r _ hL₁)))
    (Units.ext (hLw₂.trans (arch_submatrix σ z r _ hL₂))) Zw
    (hZw.trans (arch_submatrix σ z r Zq hZq)) score i c x y

/-- **The scores of a struck window realize the canonical scores of the positive full row.**
As `struck_scored`, for the positive sign. -/
theorem struck_scored_true (q C₁ C₂ : ℝ)
    (T : Stack.Window B θ (Branch.compile u) (SignalTerms.scores 1 (-q) (Branch.compile v)))
    (hθ : θ ≠ 0) (hC₁ : T.floor false = C₁)
    (hC₂ : T.floor true = C₂ - q) {L : Type} [Fintype L] {Y : Finset ℝ} (hY : Y.Nonempty)
    (G : α → (Block B.W.gen.portLayout L K)ˣ) (L₁ L₂ : (Block B.W.gen.portLayout L K)ˣ)
    (qProj F₁ F₂ : Block B.W.gen.portLayout L K) :
    (row u v G L₁ L₂ qProj F₁ F₂ true hY (canonicalScore u v q C₁ C₂)).Scored .arch θ 0
      T.scores := by
  refine scored_scores T hθ (row u v G L₁ L₂ qProj F₁ F₂ true hY
    (canonicalScore u v q C₁ C₂)) fun c => ?_
  rcases c with (l | l) | (_ | _)
  · rfl
  · change ((Branch.compile v).label l).2 - q = 1 * (((Branch.compile v).label l).2 + -q)
    ring
  · exact hC₁.symm
  · exact hC₂.symm

/-- **The positive volume of a struck window of evaluated gates.** A window over the struck
second operand, with floors `C₁` and `C₂ - q`, whose gates, last gates, shear and projections are
the evaluations at the archimedean port `⟨σ, z⟩`, relabelled along a plain wire, of gates, last
gates, the present projection and fills converging absolutely at `z`, has at the east hub the
positive volume of the positive full row at that port with the canonical scores. -/
theorem struck_plus_vol_eq_test (q C₁ C₂ : ℝ) {D : Branch α}
    (hD : D = SignalTerms.scores 1 (-q) (Branch.compile v))
    (T : Stack.Window B θ (Branch.compile u) D) (hθ : θ ≠ 0) (hC₁ : T.floor false = C₁)
    (hC₂ : T.floor true = C₂ - q) (hY : B.sites.Nonempty) (σ : K →+* ℂ) (z : J → ℂ)
    (G : α → (Block B.W.gen.portLayout J K)ˣ) (L₁ L₂ : (Block B.W.gen.portLayout J K)ˣ)
    (Zq F₁ F₂ : Block B.W.gen.portLayout J K)
    (hG : ∀ a, AbsoluteM σ z (G a).val) (hG' : ∀ a, AbsoluteM σ z (G a).inv)
    (hL₁ : AbsoluteM σ z L₁.val) (hL₁' : AbsoluteM σ z L₁.inv)
    (hL₂ : AbsoluteM σ z L₂.val) (hL₂' : AbsoluteM σ z L₂.inv)
    (hZq : AbsoluteM σ z Zq) (hF₁ : AbsoluteM σ z F₁) (hF₂ : AbsoluteM σ z F₂)
    (r : X ≃ B.Leg) (hW : B.W.Plain r)
    (hV : ∀ a, (T.V a).val = ((⟨σ, z⟩ : Port J K .arch).evalM (G a).val).submatrix r r)
    (hP₁ : T.P false = ((⟨σ, z⟩ : Port J K .arch).evalM F₁).submatrix r r)
    (hP₂ : T.P true = ((⟨σ, z⟩ : Port J K .arch).evalM F₂).submatrix r r)
    (Lw : Bool → (Matrix X X ℂ)ˣ)
    (hLw₁ : (Lw false).val = ((⟨σ, z⟩ : Port J K .arch).evalM L₁.val).submatrix r r)
    (hLw₂ : (Lw true).val = ((⟨σ, z⟩ : Port J K .arch).evalM L₂.val).submatrix r r)
    (Zw : Matrix X X ℂ) (hZw : Zw = ((⟨σ, z⟩ : Port J K .arch).evalM Zq).submatrix r r)
    (w : Cols u v ⊕ Fills → ℂ) (P : Thermal θ)
    (hsw : (row u v G L₁ L₂ Zq F₁ F₂ true hY (canonicalScore u v q C₁ C₂)).Scored .arch θ 0 w) :
    (T.tensor Lw Zw).gen.vol ⟨θ, P, .east⟩ =
      (row u v G L₁ L₂ Zq F₁ F₂ true hY (canonicalScore u v q C₁ C₂)).vol
        (⟨σ, z⟩ : Port J K .arch) w P := by
  subst hD
  exact (test_vol_eq_program_of_scored B _ ⟨σ, z⟩ w T.scores r (T.tensor Lw Zw) P hsw
    (struck_scored_true q C₁ C₂ T hθ hC₁ hC₂ hY G L₁ L₂ Zq F₁ F₂)
    (struck_plus_A_apply_of_absolute 1 (-q) T hY σ z G L₁ L₂ Zq F₁ F₂ hG hG' hL₁ hL₁' hL₂ hL₂'
      hZq hF₁ hF₂ r hW hV hP₁ hP₂ Lw hLw₁ hLw₂ Zw hZw _)).symm

end Struck

variable {J K : Type} [Field K] [CharZero K] [Fintype J]

/-- **The positive price of a complex reading at one window is the volume of the positive full
row.** If at the window `k` the leaf gates, the last gates, the block of the frequency cut and the
projections of the reading are the evaluations at the archimedean port `⟨σ, z⟩`, relabelled along
a plain wire `r`, of gates and last gates (with their inverses), a shear and fills of a full row
converging absolutely at `z`, its floors are `C₁` and `C₂`, and the window is read on the east
side, then `plus q k` is the volume at that port of the positive full row with the canonical
scores `canonicalScore u v q C₁ C₂`. -/
theorem plus_eq_test [Presentation.Sound] {pr : ℝ} (a : WindowPrice.Reading u v pr)
    (q C₁ C₂ : ℝ) (k : a.ι) (hθ : a.W.t k ≠ 0) (hC₁ : (a.S.T k).floor false = C₁)
    (hC₂ : (a.S.T k).floor true = C₂)
    (hY : (a.S.bank k).sites.Nonempty) (σ : K →+* ℂ) (z : J → ℂ)
    (G : α → (Block (a.S.bank k).W.gen.portLayout J K)ˣ)
    (L₁ L₂ : (Block (a.S.bank k).W.gen.portLayout J K)ˣ)
    (Zq F₁ F₂ : Block (a.S.bank k).W.gen.portLayout J K)
    (hG : ∀ b, AbsoluteM σ z (G b).val) (hG' : ∀ b, AbsoluteM σ z (G b).inv)
    (hL₁ : AbsoluteM σ z L₁.val) (hL₁' : AbsoluteM σ z L₁.inv)
    (hL₂ : AbsoluteM σ z L₂.val) (hL₂' : AbsoluteM σ z L₂.inv)
    (hZq : AbsoluteM σ z Zq) (hF₁ : AbsoluteM σ z F₁) (hF₂ : AbsoluteM σ z F₂)
    (r : a.R k ≃ (a.S.bank k).Leg) (hW : (a.S.bank k).W.Plain r)
    (hV : ∀ b, ((a.S.T k).V b).val =
      ((⟨σ, z⟩ : Port J K .arch).evalM (G b).val).submatrix r r)
    (hP₁ : (a.S.T k).P false = ((⟨σ, z⟩ : Port J K .arch).evalM F₁).submatrix r r)
    (hP₂ : (a.S.T k).P true = ((⟨σ, z⟩ : Port J K .arch).evalM F₂).submatrix r r)
    (hT₁ : (a.L k false).val = ((⟨σ, z⟩ : Port J K .arch).evalM L₁.val).submatrix r r)
    (hT₂ : (a.L k true).val = ((⟨σ, z⟩ : Port J K .arch).evalM L₂.val).submatrix r r)
    (hZ : a.block k = ((⟨σ, z⟩ : Port J K .arch).evalM Zq).submatrix r r)
    (w : Cols u v ⊕ Fills → ℂ) (P : Thermal (a.W.t k))
    (hbell : a.W.bell k = ⟨a.W.t k, P, .east⟩)
    (hsw : (row u v G L₁ L₂ Zq F₁ F₂ true hY (canonicalScore u v q C₁ C₂)).Scored .arch
      (a.W.t k) 0 w) :
    a.plus q k =
      (row u v G L₁ L₂ Zq F₁ F₂ true hY (canonicalScore u v q C₁ C₂)).vol
        (⟨σ, z⟩ : Port J K .arch) w P := by
  change (((WindowPrice.strike a.S q).T k).tensor (a.L k) (a.block k)).gen.vol (a.W.bell k) = _
  rw [hbell]
  refine struck_plus_vol_eq_test q C₁ C₂ (FullRows.compile_bump v (-q))
    ((WindowPrice.strike a.S q).T k) hθ hC₁ ?_ hY σ z G L₁ L₂ Zq F₁ F₂ hG hG' hL₁ hL₁' hL₂ hL₂'
    hZq hF₁ hF₂ r hW hV hP₁ hP₂ (a.L k) hT₁ hT₂ (a.block k) hZ w P hsw
  change (a.S.T k).floor true + -q = C₂ - q
  rw [hC₂, sub_eq_add_neg]

section Block

variable {ι : Type} {W : Env ι} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
  {X : ThermalReg W.thermalScale} [Presentation.Sound]

/-- **With identity transfer, the block of a compiled complex reading is the present
projection.** As `FullRows.block_eq_proj`, at the complex place. -/
theorem block_eq_proj (A : ScanReading.Compiled W (beltP P m ◇ X) u v) (pp : Fin P)
    (T : Bool → X ⇝ X) (Q : (rackP m ◇ X) ⇝ (rackP m ◇ X)) (k : ι) (hQ : Q.mat k = 1) :
    (A.reading pp T Q).block k = proj ℂ (presentSet pp m X.toReg k) := by
  change (Frequency.split pp m X.toReg).embed k *
      (Q.mat k * (Frequency.split pp m X.toReg).read k) = _
  rw [hQ, Matrix.one_mul, Gain.Cut.embed_mul_read, Frequency.nonpast_eq_proj,
    Frequency.future_eq_proj]
  ext a b
  simp only [proj, Matrix.sub_apply, diagonal_apply, presentSet]
  by_cases hab : a = b
  · subst hab
    have hsub := Frequency.range_port_subset pp (m := m) k
    by_cases ha : ∃ y, port pp (m k) y = a.1
    · have hs : ∃ y, seat pp (m k) y = a.1 := hsub ha
      simp [ha, hs]
    · have ha' : ∀ y, ¬port pp (m k) y = a.1 := fun y hy => ha ⟨y, hy⟩
      by_cases hs : ∃ y, seat pp (m k) y = a.1 <;> simp [ha', hs]
  · simp [hab]

omit [CharZero K] in
/-- With identity transfer, the block of a compiled complex reading is the relabelled
archimedean evaluation of the projection onto the present ports, the `qProj` of the full row. -/
theorem arch_block (A : ScanReading.Compiled W (beltP P m ◇ X) u v) (pp : Fin P)
    (T : Bool → X ⇝ X) (Q : (rackP m ◇ X) ⇝ (rackP m ◇ X)) (k : ι) (hQ : Q.mat k = 1)
    (σ : K →+* ℂ) (z : J → ℂ) {P' : Type} [DecidableEq P']
    (r : (belt P m) k × X.toReg k ≃ P') :
    (A.reading pp T Q).block k = ((⟨σ, z⟩ : Port J K .arch).evalM
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k))).submatrix r r := by
  rw [block_eq_proj A pp T Q k hQ, arch_proj, ← Set.preimage_comp, r.symm_comp_self,
    Set.preimage_id]

/-- **The positive full row of a compiled complex reading.** At the window `k`, let the leaf
gates of the compiled program `A` be the evaluations, at the archimedean port `⟨σ, z⟩` and
relabelled along a plain wire `r`, of the gates `G` of a full row converging absolutely at `z`,
and the last gates `1 ⊗ T_b` the evaluations of its last gates `L₁`, `L₂` (all with their
inverses). Let the transfer be the identity at `k` (as after `PassiveWindows.Terms.fold`) and the
clipping bounds be `C₁` and `C₂`. If the window is read on the east side, the positive price
`plus q k` of the reading is the volume at that port of the positive full row with the gates
`G`, the last gates `L₁`, `L₂`, the projection onto the present ports as `qProj`, the fills of
the window pulled back along `r` and the column scores `canonicalScore u v q C₁ C₂`. -/
theorem compiled_plus_eq_test (A : ScanReading.Compiled W (beltP P m ◇ X) u v) (pp : Fin P)
    (T : Bool → X ⇝ X) (Q : (rackP m ◇ X) ⇝ (rackP m ◇ X)) (q C₁ C₂ : ℝ) (k : ι)
    (hθ : W.t k ≠ 0) (hC₁ : A.r false = C₁) (hC₂ : A.r true = C₂)
    (hY : (A.bank k).sites.Nonempty) (hQ : Q.mat k = 1) (σ : K →+* ℂ) (z : J → ℂ)
    (G : α → (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (L₁ L₂ : (Block (A.bank k).W.gen.portLayout J K)ˣ)
    (hG : ∀ b, AbsoluteM σ z (G b).val) (hG' : ∀ b, AbsoluteM σ z (G b).inv)
    (hL₁ : AbsoluteM σ z L₁.val) (hL₁' : AbsoluteM σ z L₁.inv)
    (hL₂ : AbsoluteM σ z L₂.val) (hL₂' : AbsoluteM σ z L₂.inv)
    (r : (belt P m) k × X.toReg k ≃ (A.bank k).Leg) (hW : (A.bank k).W.Plain r)
    (hV : ∀ b, (A.V b).mat k = ((⟨σ, z⟩ : Port J K .arch).evalM (G b).val).submatrix r r)
    (hT₁ : (ScanReading.replicate (P * m k) (ScanReading.unit (T false) k)).val =
      ((⟨σ, z⟩ : Port J K .arch).evalM L₁.val).submatrix r r)
    (hT₂ : (ScanReading.replicate (P * m k) (ScanReading.unit (T true) k)).val =
      ((⟨σ, z⟩ : Port J K .arch).evalM L₂.val).submatrix r r)
    (w : Cols u v ⊕ Fills → ℂ) (Pr : Thermal (W.t k)) (hbell : W.bell k = ⟨W.t k, Pr, .east⟩)
    (hsw : (row u v G L₁ L₂ (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X.toReg k))
      (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k ∪
        r.symm ⁻¹' futureSet pp m X.toReg k))
      true hY (canonicalScore u v q C₁ C₂)).Scored .arch (W.t k) 0 w) :
    (A.reading pp T Q).plus q k =
      (row u v G L₁ L₂ (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' futureSet pp m X.toReg k))
        (proj (Puiseux J K) (r.symm ⁻¹' presentSet pp m X.toReg k ∪
          r.symm ⁻¹' futureSet pp m X.toReg k))
        true hY (canonicalScore u v q C₁ C₂)).vol (⟨σ, z⟩ : Port J K .arch) w Pr :=
  plus_eq_test (A.reading pp T Q) q C₁ C₂ k hθ hC₁ hC₂ hY σ z G L₁ L₂ _ _ _ hG hG' hL₁ hL₁'
    hL₂ hL₂' (absoluteM_proj σ z _) (absoluteM_proj σ z _) (absoluteM_proj σ z _) r hW hV
    (arch_fills_false pp m X.toReg σ z k r) (arch_fills_true pp m X.toReg σ z k r) hT₁ hT₂
    (arch_block A pp T Q k hQ σ z r) w Pr hbell hsw

end Block

end

end SectionConjecture.LogBound.ArchOutput
