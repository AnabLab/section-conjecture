import SectionConjecture.LogBound.SeedEstimates.LogPrimitive
import SectionConjecture.LogBound.SeedEstimates.CanonicalReadings

/-!
# From a regular logarithm in the marked chart to all four original tapes

The primitive and its actual jet values may be chosen differently at
the common point and the return. Both use the same shift in the chart
comparison. Keep the scalar reading on the whole copied block.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix PeriodFlags MvPowerSeries JointPlan.Centres Equations.Jet
open FlagInterpolation (push)

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {h d R : ℕ} {S : FlagData K h} {t : FrameData S d R}
    {J : Ranks.Hodge h d R} {sh : MarkedWires.Shape}
    {A : HodgeData sh J} {arc : Bool} {b : Location A arc}

variable {H : Hall} {r : Pass D.1 H} {X Y : Panel 2 H (Unit ⊕ Fin h)}
    {V : Panel 2 H (Request h d)} {W : Panel 2 H (Request h (R - 1))}
    {units : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (units j)}

set_option maxHeartbeats 400000 in
/-- Bring the two membership tests into the Tate-shifted coordinates. -/
theorem CentralPlan.readsAt_expansion
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s)
    (c : JetChart t D.1) (v : EmbeddingReturn D.1)
    (eq : p.evaluate (D.1.eval v.y) = (c.target (D.1.eval v.y)).shift (R : ℤ))
    (a : PolynomialPower X d V) (l : PolynomialPower Y (R - 1) W) (e : CommonBoundary hz Y)
    (b : Location A arc) (y : A.outputVariables.α → ℂˣ) (L : A.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ A.outputVariables.α (i.val + 1))ˣ)
    (ρ : D.1.A →+* MvPowerSeries (Fin h) ℂ)
    (atZero : constantCoeff.comp ρ = D.1.eval v.y)
    (hy : ∀ j, ρ (c.entry (.inl j)) = C (y (A.endpointSlot j)).val + MvPowerSeries.X j)
    (logs : ∀ j, tatePeriod * L (A.endpointSlot j) = z j (r.lift v.y))
    (Z : Fin h → MvPowerSeries (Fin h) ℂ)
    (hZ : ∀ j l, jetPartial j (Z l) = ρ (c.logEntry j l))
    (jets : ∀ i j, logJet i (Z j) = b.log i j)
    (Ω : Matrix (Fin h) (Fin h) ℂ)
    (block : (X.P (r.lift v.y)).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => constantCoeff (Z j)) 0 Ω)
    (inv : Ωᵀ * b.inversePeriods = 1)
    (hV : (V.fiber (r.lift v.y)).F = (A.coefficient arc).F) :
    p.ReadsAt v (Extension.ofTorus b tatePeriodUnit y L u) := by
  intro k P' Q
  obtain ⟨ha, hd⟩ := c.expansion_flags r v a l e b y L u ρ atZero hy logs Z hZ
    jets Ω block inv hV k P' Q
  refine ⟨(p.tilt_active c v eq k _).trans ha, ?_⟩
  rw [tilt_pull_quiescent]
  exact hd

open Transport Function JointPlan.Centres.WireSide JointPlan.Centres.Restriction MarkedWires

attribute [local instance] Clarity.holds

variable {p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s}
    (a : DisplayColumns p) (b₀ : a.u.Basis) {band : CentralBand}
    (forgotten : a.u.forgotten.α → ℝ) (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    (w : (a.cold.live.table π onto).Window a.cold.live.plan)
    {I T O : FI} {G : HodgeData (systems a.W h d R I T O).shape J}

set_option maxHeartbeats 400000 in
/-- The only regular expansion needed is at the nominated return. -/
theorem DisplayColumns.expansion_readings (src : w.SourceGoal) (hb : w.b = 1)
    (c : JetChart t D.1) (v : EmbeddingReturn D.1) (hv : v ∈ w.W)
    (eq : p.evaluate (D.1.eval v.y) = (c.target (D.1.eval v.y)).shift (R : ℤ))
    (left : PolynomialPower X d V) (right : PolynomialPower Y (R - 1) W) (e : CommonBoundary hz Y)
    (loc : Location G arc)
    (y : G.outputVariables.α → ℂˣ) (L : G.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ G.outputVariables.α (i.val + 1))ˣ)
    (hu : ∀ (i j : Fin R) (hij : i.val ≤ j.val),
      Ambient.cut (Nat.succ_le_succ hij) (u j).val = (u i).val)
    (j : Fin R) (hj : j.val + 1 = R)
    (ρ : D.1.A →+* MvPowerSeries (Fin h) ℂ)
    (atZero : constantCoeff.comp ρ = D.1.eval v.y)
    (hy : ∀ j, ρ (c.entry (.inl j)) = C (y (G.endpointSlot j)).val + MvPowerSeries.X j)
    (logs : ∀ j, tatePeriod * L (G.endpointSlot j) = z j (r.lift v.y))
    (Z : Fin h → MvPowerSeries (Fin h) ℂ)
    (hZ : ∀ j l, jetPartial j (Z l) = ρ (c.logEntry j l))
    (jets : ∀ i j, logJet i (Z j) = loc.log i j)
    (Ω : Matrix (Fin h) (Fin h) ℂ)
    (block : (X.P (r.lift v.y)).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => constantCoeff (Z j)) 0 Ω)
    (inv : Ωᵀ * loc.inversePeriods = 1)
    (hV : (V.fiber (r.lift v.y)).F = (G.coefficient arc).F) :
    let E := Extension.ofTorus loc tatePeriodUnit y L u
    ∃ Q : BlockBases (systems a.W h d R I T O),
      Q.Readings (a.side b₀ forgotten poly) E ∧ (∀ M, Q.Presents M → w.Source v M) ∧
      ∀ k D' i t x n o, scalarVector (W := a.W) D' i t x n o ∈ Q.scalar.tape k ↔
        polynomialShear E j (Param.mk 0 D' i t x n o) ∈ dormantBox E k := by
  exact a.polynomial_readings b₀ forgotten poly π onto w src hb v hv loc y L u hu j hj
    (p.readsAt_expansion c v eq left right e loc y L u ρ atZero hy logs Z hZ jets Ω block inv hV)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
