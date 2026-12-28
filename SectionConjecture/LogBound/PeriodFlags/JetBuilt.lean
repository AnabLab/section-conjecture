import SectionConjecture.LogBound.KummerPanel.Shapes
import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.HodgeOperators
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# Generating the jet sum from the curve and the Kummer panels

For the ordinary diagram of §14, equations (14.2)–(14.4), generate the two polynomial
powers from the prescribed maps. A finite copairing covers all the coordinates of the
torus panel and supplies one weight-zero copy for every request.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags
noncomputable section
open OAI.NumberTheory.Transcendence MatrixApprox
open Matrix Function
open scoped Kronecker
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open PeriodBounds MarkedSystems FormalFlags
open KummerPanel PlaneAnchor

variable {H : Hall} {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq L] [Fintype L]

/-- A panel is built when the Betti images of maps from finitely many built panels
contain all its coordinate basis vectors. -/
private theorem built_of_columns {h : ℕ} {Y : Panel 2 H I} {Z : Fin h → Panel 2 H (Fin 2)}
    {κ : Type} [Fintype κ] {P : κ → Panel 2 H J} {Q : Panel 2 H L}
    (b : ∀ j, Built Y Z (P j)) (f : ∀ j, (P j).Map Q)
    (covers : ∀ i : L, ∃ (j : κ) (w : J → ℚ), (f j).β.mulVec w = Pi.single i 1) :
    Built Y Z Q := by
  classical
  have collect (s : Finset κ) :
      ∃ (M : Type) (_ : DecidableEq M) (_ : Fintype M) (S : Panel 2 H M) (g : S.Map Q),
        Built Y Z S ∧ ∀ j ∈ s, ∀ w : J → ℚ, ∃ a : M → ℚ, g.β.mulVec a = (f j).β.mulVec w := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Unit, inferInstance, inferInstance, Panel.tate 2 H 0, 0, Built.unit, by simp⟩
    | insert j s _ ih =>
      obtain ⟨M, _, _, S, g, hS, hg⟩ := ih
      refine ⟨J ⊕ M, inferInstance, inferInstance, (P j).sum S, (f j).copair g,
        Built.sum (b j) hS, ?_⟩
      intro k hk w
      rcases Finset.mem_insert.mp hk with rfl | hk
      · refine ⟨Sum.elim w 0, ?_⟩
        rw [Panel.Map.copair_β, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero]
      · obtain ⟨a, ha⟩ := hg k hk w
        refine ⟨Sum.elim 0 a, ?_⟩
        rw [Panel.Map.copair_β, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, zero_add, ha]
  obtain ⟨M, _, _, S, g, hS, hg⟩ := collect Finset.univ
  refine Built.quot g ?_ hS
  change Function.Surjective g.β.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply top_unique
  intro v _
  rw [pi_eq_sum_univ' v]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨j, w, hw⟩ := covers i
  obtain ⟨a, ha⟩ := hg j (Finset.mem_univ j) w
  exact ⟨a, (Matrix.mulVecLin_apply _ _).trans (ha.trans hw)⟩

/-- Include one unit panel in the corresponding coordinate of the weight-zero panel. -/
private def powersColumn (j : L) : (Panel.tate 2 H 0).Map (Panel.powers 2 H L 0) where
  β := Matrix.single j () 1
  dR := Matrix.single j () 1
  ar _ _ _ := by
    simp only [Panel.tate, Panel.powers_toRail, HodgeSystem.powers_toRod,
      ArithmeticSystem.powers_tr, zpow_zero, _root_.map_one, Units.val_one,
      Matrix.one_mul, Matrix.mul_one]
  morph _ := isHom_of_intertwine _ (fun t ↦ by
    simp only [Panel.tate, Panel.powers_toRail, HodgeSystem.powers_fiber, neg_zero,
      Groups.MHS.step_action, Groups.hodgeChar_apply, zpow_zero, mul_one, one_smul,
      Matrix.mul_one, Matrix.one_mul])
  comm _ := by
    simp only [Panel.tate, Panel.powers_P, neg_zero, zpow_zero, _root_.map_one, Units.val_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.map_single]

private theorem built_powers {h : ℕ} {Y : Panel 2 H I} {Z : Fin h → Panel 2 H (Fin 2)}
    (L : Type) [DecidableEq L] [Fintype L] :
    Built Y Z (Panel.powers 2 H L 0) := by
  refine built_of_columns (Y := Y) (Z := Z) (J := Unit) (κ := L)
    (P := fun _ ↦ Panel.tate 2 H 0) (fun _ ↦ Built.unit) (powersColumn (H := H)) ?_
  intro j
  refine ⟨j, Pi.single () 1, ?_⟩
  refine (Matrix.mulVec_single_one _ _).trans ?_
  funext i
  simp [powersColumn, Matrix.col_apply, Matrix.single_apply, Pi.single_apply, eq_comm]

private theorem built_polynomialPower {h m : ℕ} {Y : Panel 2 H I}
    {Z : Fin h → Panel 2 H (Fin 2)} {A : Panel 2 H (Unit ⊕ Fin h)}
    {P : Panel 2 H (Request h m)} (bA : Built Y Z A) (power : PolynomialPower A m P) :
    Built Y Z P := by
  induction power with
  | zero => exact built_powers (Request h 0)
  | succ _ f epi _ _ ih => exact Built.quot f epi (Built.tensor ih bA)

private theorem torusColumn_mulVec_single_one {h : ℕ} (j : Fin h) (p : Fin 2) :
    (torusColumn j).mulVec (Pi.single p 1) =
      Pi.single (if p = 0 then Sum.inr j else Sum.inl ()) 1 := by
  rw [Matrix.mulVec_single_one]
  funext i
  simp [torusColumn, Matrix.col, Pi.single_apply]

private theorem built_commonBoundary {h : ℕ} {Y : Panel 2 H I}
    {B : Panel 2 H (Unit ⊕ Fin h)} {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)}
    (hh : 0 < h) (boundary : CommonBoundary hz B) :
    Built Y (fun j => fourPanel (hz j)) B := by
  choose f hf using boundary.arrow
  refine built_of_columns (κ := Fin h)
    (fun j => Built.sub (rescale (hz j)) (rescale_mono (hz j)) (Built.coordinate j)) f ?_
  intro i
  cases i with
  | inl u =>
      cases u
      let j : Fin h := ⟨0, hh⟩
      refine ⟨j, Pi.single (1 : Fin 2) 1, ?_⟩
      rw [(hf j).1]
      simpa using torusColumn_mulVec_single_one j 1
  | inr j =>
      refine ⟨j, Pi.single (0 : Fin 2) 1, ?_⟩
      rw [(hf j).1]
      simpa using torusColumn_mulVec_single_one j 0

/-- Soundness is inherited through every node of the ordinary
construction. The unit node permits an arbitrary number of copies. -/
theorem Built.sound {h : ℕ} {Y : Panel 2 H I} {Z : Fin h → Panel 2 H (Fin 2)}
    {B : Panel 2 H J} (b : Built Y Z B)
    (curve : Y.Sound) (coordinates : ∀ j, (Z j).Sound) : B.Sound := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.holds
  let : Clarity := Clarity.holds
  let : HorizontalClosure := HorizontalClosure.of_prerequisites
  induction b with
  | curve => exact curve
  | coordinate j => exact coordinates j
  | unit => exact Panel.Sound.powers 2 H Unit 0
  | sum _ _ ih ik => exact ih.sum ik
  | tensor _ _ ih ik => exact ih.tensor ik
  | sub f mono _ ih => exact Panel.Sound.mono f mono ih
  | quot f epi _ ih => exact Panel.Sound.epi f epi ih

/-- Every common boundary with the specified arrows is sound, even
when the original construction of its quotient is no longer available. -/
theorem CommonBoundary.sound {h : ℕ} {B : Panel 2 H (Unit ⊕ Fin h)}
    {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)}
    (b : CommonBoundary hz B) (hh : 0 < h) : B.Sound := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.holds
  let : Clarity := Clarity.holds
  let : HorizontalClosure := HorizontalClosure.of_prerequisites
  exact (built_commonBoundary (Y := Panel.tate 2 H 0) hh b).sound
    (Panel.Sound.powers 2 H Unit 0) (fun j => fourPanel_sound (hz j))

/-- Use the actual three maps of the span and the coordinate Kummer maps
to build the sum with its prescribed number of copies. -/
theorem builtJet_of_span {h d R : ℕ} {A B : Panel 2 H (Unit ⊕ Fin h)}
    {U : Panel 2 H J} {Y : Panel 2 H I} {V : Panel 2 H L} (s : SpanMaps U Y V A)
    {P : Panel 2 H (Request h d)} {Q : Panel 2 H (Request h (R-1))}
    {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    (hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)) :
    BuiltJet (R := R) (B := B) (P := P) (Q := Q) s hz := by
  intro hh boundary powerA powerB
  have bA : Built Y (fun j => fourPanel (hz j)) A :=
    Built.sub s.restrictA s.monoA
      (Built.quot s.normalize s.epi (Built.sub s.includeC s.monoC Built.curve))
  have bB := built_commonBoundary (Y := Y) (hz := hz) hh boundary
  exact Built.sum (built_polynomialPower bA powerA)
    (Built.tensor (built_powers (Request h d)) (built_polynomialPower bB powerB))

/-- Each copy of the torus part has the same connection. The
multiplicity factor is the constant system indexed by all requests. -/
theorem jetSum_matrix {h d R : ℕ} {K : Type} [Field K] [CharZero K]
    {P : Panel 2 H (Request h d)} {Q : Panel 2 H (Request h (R-1))}
    (T : FlagData K h) (φ : H.A →+* K) (δ : Derivation ℚ K K)
    (sp : P.Sound) (sq : Q.Sound)
    (mp : P.matrix φ δ = connV T d δ) (mq : Q.matrix φ δ = connD T R δ) :
    (jetSum (R := R) P Q).matrix φ δ = conn T d R δ := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.holds
  let : Clarity := Clarity.holds
  let : HorizontalClosure := HorizontalClosure.of_prerequisites
  have one := Panel.Sound.powers 2 H (Request h d) 0
  rw [jetSum, Panel.sum_matrix sp (one.tensor sq), Panel.tensor_matrix one sq,
    Panel.powers_matrix, mp, mq, conn]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply, Matrix.one_apply,
    zero_mul, zero_add, ite_mul, one_mul, Matrix.of_apply]

end
end SectionConjecture.LogBound.PeriodFlags
