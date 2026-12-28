import SectionConjecture.LogBound.SeedEstimates.ActiveJet
import SectionConjecture.LogBound.PeriodFlags.HorizontalColumn
import SectionConjecture.LogBound.PeriodFlags.RelativePeriodColumn
import SectionConjecture.LogBound.PeriodFlags.JetDormant

/-!
# Both moving flag readings at one marked return

Use one torus extension and one choice of logarithms throughout. The
comparison on the two degree-one panels fixes the period at the centre.
The differential of the abelian logarithm fixes the horizontal lift.
The torus coordinate and its differential are computed by the series.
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
    {B : Type} [CommRing B] [Algebra ℚ B] {sh : MarkedWires.Shape}
    {J : Ranks.Hodge h d R} {A : HodgeData sh J} {arc : Bool}

set_option maxHeartbeats 400000 in
/-- The two geometric readings need neither a horizontal section as
input nor a separate comparison on a symmetric power. -/
theorem JetChart.logarithmic_flags (c : JetChart t D) (r : Pass D H) (v : EmbeddingReturn D)
    (a : PolynomialPower X d V) (p : PolynomialPower Y (R - 1) W) (e : CommonBoundary hz Y)
    (b : Location A arc) (y : A.outputVariables.α → ℂˣ) (L : A.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ A.outputVariables.α (i.val + 1))ˣ)
    (σ : K →+* B) (ι : MvPowerSeries (Fin h) ℂ →+* B) (Δ : Fin h → _root_.Derivation ℚ B B)
    (hι : ∀ j x, Δ j (ι x) = ι (jetPartial j x)) (inj : Function.Injective ι)
    (ρ : D.A →+* MvPowerSeries (Fin h) ℂ) (reg : ∀ x, ι (ρ x) = σ (D.val x))
    (atZero : constantCoeff.comp ρ = D.eval v.y)
    (hy : ∀ j, ρ (c.entry (.inl j)) = C (y (A.endpointSlot j)).val + MvPowerSeries.X j)
    (logs : ∀ j, tatePeriod * L (A.endpointSlot j) = z j (r.lift v.y))
    (Z : Fin h → MvPowerSeries (Fin h) ℂ)
    (hZ : ∀ j l, ι (jetPartial j (Z l)) = σ (S.dlog (S.δ j) l))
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
  intro U E k P Q
  let y₀ := fun j => y (A.endpointSlot j)
  let L₀ := fun j => L (A.endpointSlot j)
  let F := fun j => rawTorusLog tatePeriodUnit (y₀ j) (L₀ j) j
  have coord (j : Fin h) : σ (S.y j) = ι (C (y₀ j).val + MvPowerSeries.X j) := by
    unfold y₀
    rw [← hy, reg, c.value]
    rfl
  have flat := relativeColumn_horizontal S σ ι y₀ coord Δ hι Z hZ b.inversePeriods
    tatePeriodUnit L₀ P Q
  have hc (j : Fin h) : constantCoeff (F j) = z j (r.lift v.y) :=
    (constantCoeff_rawTorusLog tatePeriodUnit (y₀ j) (L₀ j) j).trans (logs j)
  have eq := relativeColumn_constant a p e (r.lift v.y) Ω b.inversePeriods
    tatePeriodUnit Z F block inv rfl hc P Q
  constructor
  · rw [← atZero]
    exact c.active_flag E σ ι Δ hι inj ρ reg (fun j => (y₀ j).val) hy
      tatePeriodUnit Z F P Q flat (U.P v.y) eq.symm jets
      (fun i j => logJet_ofTorus i tatePeriodUnit b y L u j) k
  · refine e.movingDormant p E r v hV ?_ k P Q
    intro j
    apply (eq_div_iff tatePeriod_ne_zero).mpr
    exact (mul_comm _ _).trans (logs j)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
