import SectionConjecture.LogBound.SeedEstimates.DetectorSpeed
import SectionConjecture.LogBound.SeedEstimates.DetectorFactor
import SectionConjecture.LogBound.SeedEstimates.MovingDiagram
import OAI.NumberTheory.Transcendence.Groups.Hodge.WeightGrading
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs

/-!
# A one-input ordinary plan for the logarithmic graph

For #2721 and #3672, trperiod 1129–1155. Use exactly one detector pair
and exactly the two ordered powers of the residue. The order is chosen
from the Betti residue, independently of the slope and its chart.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open HodgeMetric Transport Period GrowthBounds FlagRealization
open OAI.NumberTheory.Transcendence.Schanuel.Osculation (logLine)
open scoped LaurentSeries

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
  {H : Hall} (w : DetectorData X Y) (f : Pass H X.X.H)

/-- The simultaneous ordinary columns in the actual endomorphism frame. -/
def speedArrow (w : DetectorData X Y) (f : Pass H X.X.H) (p : ℕ) :
    Arrow H.A (FI.of (Unit ⊕ Unit)) (FI.of (n.α × n.α)) :=
  ⟨Tate.columns (pulledResidue (w.j.comp f) Y.V) p, ResidueLines.pair Y.c.N p⟩

variable {w f} {c : H.A} (r : Ray w f w.u c) (p : ℕ)

/-- The exact pullback before specialization. -/
def Ray.speedFlag (r : Ray w f w.u c) (p : ℕ) (K : Type) [Field K]
    (ψ : H.A →+* K) : ModuleFlag K⸨X⸩ (Unit ⊕ Unit) :=
  (r.input.flag K ψ).comap (castL ((speedArrow w f p).dr.map ψ))

def Ray.SpeedAgreement : Prop :=
  (speedArrow w f p).agrees (fun z : EmbeddingReturn H => H.eval z.y)
    (fun z => z.shot (Tate.source H p).V) r.input.shot

/-- The rational input is a monomorphism by the two highest nonzero powers. -/
def Ray.speedPlan (r : Ray w f w.u c) (p : ℕ) (a : r.SpeedAgreement p)
    (nz : Y.c.N ^ (p+1) ≠ 0) (z : Y.c.N ^ (p+1+1) = 0) :
    Plan (fun v : EmbeddingReturn H => H.eval v.y) (FI.of (Unit ⊕ Unit))
      (fun v => v.shot (Tate.source H p).V) (r.speedFlag p) :=
  Plan.comap (Plan.fuel r.input) (speedArrow w f p) a (ResidueLines.pair_injective nz z)

/-- This exponent is available on the original detector, before any new
open, slope, ray or field specialization has been selected. -/
theorem speedExponent (w : DetectorData X Y) (nonzero : Y.c.N ≠ 0) :
    ∃ q : ℕ, Y.c.N ^ (q+1) ≠ 0 ∧ Y.c.N ^ (q+1+1) = 0 := by
  obtain ⟨q,h,z,_⟩ := Tate.topPair Y w.j nonzero
  exact ⟨q,h,z⟩

private theorem input_shot (v : EmbeddingReturn H) :
    (Tate.endomorphisms (Tate.boundary Y (w.j.comp f))).shot v = r.input.shot v := by
  let Z := Tate.boundary Y (w.j.comp f)
  have e : Z.shot v = Y.shot (w.give (v.pass f)) := by
    unfold Z Tate.boundary LogPanel.shot DetectorData.give HodgeEstimate.shot
    rw [Panel.pull_comp, EmbeddingReturn.pass_shot, v.pass_shot]
  change (pairedPanel Z Z).shot v = _
  rw [pairedPanel_shot, e]
  rfl

/-- The period, arithmetic, Hodge and logarithm identities hold with the
two prescribed matrices at every return on this open. -/
theorem Ray.speedAgreement : r.SpeedAgreement p := by
  intro v
  have a := (Tate.paired Y (w.j.comp f) p).agree v
  rw [input_shot r v] at a
  exact a

/-- On the paired input the rational weights are read once at the
anchor. On the root they are their inverse image under the Betti pair. -/
theorem Ray.speedStrict (a : r.SpeedAgreement p)
    (nz : Y.c.N ^ (p+1) ≠ 0) (z : Y.c.N ^ (p+1+1) = 0) :
    ∃ W, (r.speedPlan p a nz z).Strict W := by
  let D := Tate.endomorphisms (Tate.boundary Y (w.j.comp f))
  let V : ModuleFlag ℚ (n.α × n.α) := fun k => (D.V.fiber H.zero).rationalWeight (-k)
  have e : WeightAt r.input.shot V := by
    intro v k
    rw [← input_shot r v]
    exact ((D.V.fiber H.zero).vecSpan_rationalWeight (-k)).trans
      (congrFun (D.V.weight H.zero v.y) (-k))
  refine ⟨V.comap (speedArrow w f p).betti, ?_, V, e, rfl⟩
  intro v k
  have ev : V.vecScale (Rat.castHom ℂ) k = (r.input.shot v).M.W (-k) := e v k
  rw [ModuleFlag.scale_comap, ModuleFlag.comap, ev]
  have mono : Function.Injective (speedArrow w f p).betti.mulVec :=
    ResidueLines.pair_injective nz z
  exact (a v).M.triple.strictW_inj (v.shot (Tate.source H p).V).M.opposed
    (r.input.shot v).M.opposed ((injective_mulVec_map_iff ..).mpr mono) (-k)

/-- The same finite plan is strict over every return, and gives the
shifted graph at every field specialization admitting a marked extension. -/
theorem Ray.speedPlan_correct {m d k : ℕ} {x : X.X.H.Mark}
    (h : w.SatisfiesBounds m d k x) (reg : r.Regular)
    (nz : Y.c.N ^ (p+1) ≠ 0) (z : Y.c.N ^ (p+1+1) = 0) :
    ∃ a : r.SpeedAgreement p,
      (r.speedPlan p a nz z).inputs = [r.input] ∧
      (∃ W, (r.speedPlan p a nz z).Strict W) ∧
      ∀ (K : Type) [Field K] [CharZero K] (ψ : H.A →+* K) (σ : K →+* ℂ) (s : H.Mark),
        σ.comp ψ = H.eval s →
        r.speedFlag p K ψ = (ModuleFlag.graph (logLine (ψ c))).shift (-(p+1)) := by
  refine ⟨r.speedAgreement p, rfl, r.speedStrict p _ nz z, ?_⟩
  intro K _ _ ψ σ s hs
  exact Ray.speedGraph ψ r σ s h reg hs nz z

open scoped PowerSeries in
omit [Tangent.Current] in
/-- The shifted graphs satisfy the finite decreasing flag condition
required when regarding a Laurent plan as an ordinary realization. -/
theorem shiftedGraph_good {K : Type} [Field K] (t : K⟦X⟧) (d : ℤ) :
    ((ModuleFlag.graph t).shift d).Good := by
  refine ⟨?_, ⟨d, ?_⟩, ⟨d + 2, ?_⟩⟩
  · intro i j h
    simp only [ModuleFlag.shift, ModuleFlag.graph]
    split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega
  · simp [ModuleFlag.shift, ModuleFlag.graph]
  · simp [ModuleFlag.shift, ModuleFlag.graph]

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
