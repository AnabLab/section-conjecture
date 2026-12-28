import SectionConjecture.LogBound.SeedEstimates.LogarithmicFlags
import SectionConjecture.LogBound.SeedEstimates.TiltOpen

/-!
# The marked logarithms read the two flags of the shifted central plan

The same principal open works at every level for both polynomial blocks.
The period and Hodge comparisons all use the lift of the chosen return.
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

/-- The two Betti membership tests for just one geometric return. -/
def CentralPlan.ReadsAt {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} (p : CentralPlan ok D Y F s)
    (v : EmbeddingReturn D.1) (E : Extension b) : Prop :=
  ∀ k (P' : Request h d → ℂ) (Q : Coeff h d R → ℂ),
    (Sum.elim P' Q ∈ push (Y.P v.y).val (p.evaluate (D.1.eval v.y)) k ↔ E.movingActive k P' Q) ∧
    (Sum.elim P' Q ∈ quiescent (v.shot Y).H k ↔ E.movingDormant k P' Q)

variable {H : Hall} {r : Pass D.1 H} {X Y : Panel 2 H (Unit ⊕ Fin h)}
    {V : Panel 2 H (Request h d)} {W : Panel 2 H (Request h (R - 1))}
    {units : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (units j)}
    {B : Type} [CommRing B] [Algebra ℚ B]

set_option maxHeartbeats 400000 in
/-- On the open of `shifted_jet_open`, the two displayed flags are
exactly the geometric conditions of the moving quotient. -/
theorem CentralPlan.readsAt_logarithms
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s)
    (c : JetChart t D.1) (v : EmbeddingReturn D.1)
    (eq : p.evaluate (D.1.eval v.y) = (c.target (D.1.eval v.y)).shift (R : ℤ))
    (a : PolynomialPower X d V) (l : PolynomialPower Y (R - 1) W) (e : CommonBoundary hz Y)
    (b : Location A arc) (y : A.outputVariables.α → ℂˣ) (L : A.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ A.outputVariables.α (i.val + 1))ˣ)
    (σ : K →+* B) (ι : MvPowerSeries (Fin h) ℂ →+* B) (Δ : Fin h → _root_.Derivation ℚ B B)
    (hι : ∀ j x, Δ j (ι x) = ι (jetPartial j x)) (inj : Function.Injective ι)
    (ρ : D.1.A →+* MvPowerSeries (Fin h) ℂ) (reg : ∀ x, ι (ρ x) = σ (D.1.val x))
    (atZero : constantCoeff.comp ρ = D.1.eval v.y)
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
    p.ReadsAt v (Extension.ofTorus b tatePeriodUnit y L u) := by
  intro k P' Q
  obtain ⟨ha, hd⟩ := c.logarithmic_flags r v a l e b y L u σ ι Δ hι inj ρ reg atZero hy
    logs Z hZ jets Ω block inv hV k P' Q
  refine ⟨(p.tilt_active c v eq k _).trans ha, ?_⟩
  rw [tilt_pull_quiescent]
  exact hd

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
