import SectionConjecture.LogBound.SeedEstimates.ExpansionReadings
import SectionConjecture.LogBound.JointPlan.Centres.ShiftedMovingRead

/-!
# Reading the same plan in different local path coordinates

A different choice of origin acts on the two Betti tapes together.
The ordinary chart and the de Rham condition at this point stay fixed.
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

open JointPlan.Centres.Restriction.Basis

/-- The period row is changed on the abelian polynomial factor alone. -/
def CentralPlan.TranslatedAt {U : Panel 2 D.1 (Ix h d R)}
    {F : ModuleFlag K (Ix h d R)} (p : CentralPlan ok D U F s)
    (T : GL (Request h d) ℤ) (v : EmbeddingReturn D.1) (E : Extension b) : Prop :=
  ∀ k (P' : Request h d → ℂ) (Q : Coeff h d R → ℂ),
    (Sum.elim P' Q ∈ push (quotientGL R T).val
      (push (U.P v.y).val (p.evaluate (D.1.eval v.y))) k ↔ E.movingActive k P' Q) ∧
    (Sum.elim P' Q ∈ push (quotientGL R T).val (quiescent (v.shot U).H) k ↔
      E.movingDormant k P' Q)

variable {V' : Panel 2 H (Request h d)}

set_option maxHeartbeats 400000 in
/-- Bring the two membership tests into the Tate-shifted coordinates. -/
theorem CentralPlan.translated_expansion
    (p : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag S d R) s)
    (c : JetChart t D.1) (v : EmbeddingReturn D.1)
    (eq : p.evaluate (D.1.eval v.y) = (c.target (D.1.eval v.y)).shift (R : ℤ))
    (z₀ : Fin h → ℤ)
    (compare : let B := quotientGL R (translateGL d z₀)
               let U := (tilt (jetSum (R := R) V W) R).pull r
               let U' := (tilt (jetSum (R := R) V' W) R).pull r
               (∀ F : ModuleFlag ℂ (Ix h d R),
                 push B.val (push (U.P v.y).val F) = push (U'.P v.y).val F) ∧
               push B.val (quiescent (v.shot U).H) = quiescent (v.shot U').H)
    (a : PolynomialPower X d V') (l : PolynomialPower Y (R - 1) W) (e : CommonBoundary hz Y)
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
    (hV : (V'.fiber (r.lift v.y)).F = (A.coefficient arc).F) :
    p.TranslatedAt (translateGL d z₀) v (Extension.ofTorus b tatePeriodUnit y L u) := by
  intro k P' Q
  obtain ⟨ha, hd⟩ := c.expansion_flags r v a l e b y L u ρ atZero hy logs Z hZ
    jets Ω block inv hV k P' Q
  constructor
  · rw [compare.1, eq, tilt_pull_push_shift]
    exact ha
  · rw [compare.2, tilt_pull_quiescent]
    exact hd

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
