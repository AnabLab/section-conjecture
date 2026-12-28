import SectionConjecture.LogBound.PeriodFlags.ChartBasis
import SectionConjecture.LogBound.PeriodFlags.ChartField
import SectionConjecture.LogBound.PeriodFlags.ChartInjective
import SectionConjecture.LogBound.PeriodFlags.ExpansionOpen
import SectionConjecture.LogBound.SeedEstimates.LogarithmicFlags

/-!
# Reading the logarithm jets through a formal expansion

An expansion of the regular ring in the specified coordinates is
automatically injective. Compare the generic coefficients with this
expansion over the algebraic closure of its fraction field. The
differential equation for the abelian log is now an equality in the
original power series ring, involving only entries of the chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Matrix PeriodFlags MvPowerSeries JointPlan.Centres Equations.Jet
open FlagInterpolation (push)

variable {K : IntermediateField ℚ ℂ} {h d R : ℕ} {S : FlagData K h}
    {t : FrameData S d R} {D : Desk K} {H : Hall}
    {X Y : Panel 2 H (Unit ⊕ Fin h)}
    {V : Panel 2 H (Request h d)} {W : Panel 2 H (Request h (R - 1))}
    {units : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (units j)}
    {sh : MarkedWires.Shape}
    {J : Ranks.Hodge h d R} {A : HodgeData sh J} {arc : Bool}

/-- One denominator works for all returns and does not depend on
the later choice of logarithms. -/
theorem JetChart.expansions (c : JetChart t D) :
    ∃ s : D.A, s ≠ 0 ∧ ∀ φ : D.A →+* ℂ, φ s ≠ 0 →
      ∃ ρ : D.A →+* MvPowerSeries (Fin h) ℂ, Function.Injective ρ ∧
        constantCoeff.comp ρ = φ ∧
        ∀ j, ρ (c.entry (.inl j)) = C (φ (c.entry (.inl j))) + MvPowerSeries.X j := by
  let : Algebra.FiniteType ℚ D.A :=
    Algebra.FiniteType.trans (S := D.E) inferInstance inferInstance
  refine ChartField.expansions_on_open D.val D.inj (fun j => c.entry (.inl j)) ?_
  simp only [c.value, FrameData.val]
  exact S.isTranscendenceBasis

/-- Injectivity only uses the regular entries for the coordinates. -/
theorem JetChart.expansion_injective (c : JetChart t D) (y : Fin h → ℂ)
    (ρ : D.A →+* MvPowerSeries (Fin h) ℂ)
    (hy : ∀ j, ρ (c.entry (.inl j)) = C (y j) + MvPowerSeries.X j) :
    Function.Injective ρ := by
  refine ChartField.expansion_injective D.val D.inj (fun j => c.entry (.inl j)) ?_ ρ ?_
  · simp only [c.value, FrameData.val]
    exact S.isTranscendenceBasis
  · simp only [hy]
    exact algebraicIndependent_shifted_coordinates y

set_option maxHeartbeats 400000 in
/-- There is no choice of an ambient differential ring or of a
coefficient embedding in the statement of either flag comparison. -/
theorem JetChart.expansion_flags (c : JetChart t D) (r : Pass D H) (v : EmbeddingReturn D)
    (a : PolynomialPower X d V) (p : PolynomialPower Y (R - 1) W) (e : CommonBoundary hz Y)
    (b : Location A arc) (y : A.outputVariables.α → ℂˣ) (L : A.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ A.outputVariables.α (i.val + 1))ˣ)
    (ρ : D.A →+* MvPowerSeries (Fin h) ℂ)
    (atZero : constantCoeff.comp ρ = D.eval v.y)
    (hy : ∀ j, ρ (c.entry (.inl j)) = C (y (A.endpointSlot j)).val + MvPowerSeries.X j)
    (logs : ∀ j, tatePeriod * L (A.endpointSlot j) = z j (r.lift v.y))
    (Z : Fin h → MvPowerSeries (Fin h) ℂ)
    (hZ : ∀ j l, jetPartial j (Z l) = ρ (c.entry (.inr (.inl (j, l)))))
    (jets : ∀ i j, logJet i (Z j) = b.log i j)
    (Ω : Matrix (Fin h) (Fin h) ℂ)
    (block : (X.P (r.lift v.y)).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => constantCoeff (Z j)) 0 Ω)
    (inv : Ωᵀ * b.inversePeriods = 1)
    (hV : (V.fiber (r.lift v.y)).F = (A.coefficient arc).F) :
    let U := (jetSum (R := R) V W).pull r
    let E := Extension.ofTorus b tatePeriodUnit y L u
    ∀ (k : ℤ) (P : Request h d → ℂ) (Q : Coeff h d R → ℂ),
      (Sum.elim P Q ∈ push (U.P v.y).val (c.target (D.eval v.y)) (k - R) ↔
        E.movingActive k P Q) ∧
      (Sum.elim P Q ∈ quiescent (v.shot U).H (k - R) ↔ E.movingDormant k P Q) := by
  let B := MvPowerSeries (Fin h) ℂ
  letI : IsDomain (MvPowerSeries (Fin h) ℂ) := NoZeroDivisors.to_isDomain _
  letI : CharZero (MvPowerSeries (Fin h) ℂ) :=
    charZero_of_injective_ringHom (algebraMap ℚ (MvPowerSeries (Fin h) ℂ)).injective
  have inj := c.expansion_injective (fun j => (y (A.endpointSlot j)).val) ρ hy
  obtain ⟨σ, reg⟩ := ChartField.embed D.val D.inj D.algebraic ρ inj
  choose Δ hd using fun j : Fin h => ChartField.extend_derivation B (jetPartial j)
  refine c.logarithmic_flags r v a p e b y L u σ (ChartField.includeRing B) Δ hd
    (ChartField.includeRing_injective B) ρ reg atZero hy logs Z ?_ jets Ω block inv hV
  intro j l
  rw [hZ, reg]
  exact congrArg σ (c.value (.inr (.inl (j, l))))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
