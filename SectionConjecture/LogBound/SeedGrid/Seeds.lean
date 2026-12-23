import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformSeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseMeterProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaActivation

/-!
# Real and complex activations at the original thermal parameters

The grid in Appendix A, [A, §§F–G] and §23.8.
Use the actual phase meter on each of the thermal inputs.
Neither the activation nor its energy data is chosen per lift.
-/

namespace SectionConjecture.LogBound.SeedGrid

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Filter Topology

local instance : Beacons := Beacons.holds
local instance : GateCosts.PhaseCostControl := GateCosts.PhaseCostControl.holds

variable [Digit] [OriginalSpaceLaws] {α : Type} (Z : ThermalSequence α)

/-- The actual meters obey one law with a single toll function
on the whole sequence. -/
theorem measurements : AsymptoticMeasurements Z.U Z.K.height Z.optic := by
  obtain ⟨toll, -, ht⟩ := GateCosts.PhaseCostControl.ready
  exact ⟨Z.grows, toll, fun i => ht (Z.fuel i)⟩

/-- Uniformly controlled states for each real and complex
query. All the states are on the given arenas. -/
theorem seeds (t : Therm) {ι : Type} [Fintype ι] (q : Query ι) :
    ∃ v, ControlledSeed Z.U Z.K.height Z.optic t q v := by
  have h : ∀ i, 1 ≤ Z.K.height i := fun i => one_le_two.trans (Z.large i)
  obtain ⟨v, hv⟩ := Beacons.soak Z.B.arena Z.K.height h t q
  exact ⟨v, hv (measurements Z)⟩

/-- Choose both systems at every interval, including unused
zero-width intervals. The conclusions only require the
positive-width ones. -/
theorem actual : ∃ a, Z.Actual a := by
  choose x hx using fun t => seeds Z t reQ
  choose y hy using fun t => seeds Z t plusQ
  let a : Activation Z.B := ⟨fun t i => StateSpace.glow t (x t i),
    fun t i => StateSpace.complexMaxwell t (y t i)⟩
  exact ⟨a, (fun t _ => ⟨x t, hx t, rfl⟩), fun t _ => ⟨y t, hy t, rfl⟩⟩

/-- The activation is a seed projection in exactly the
macroscopic scale of the original sequence. -/
theorem projection {a : Activation Z.B} (ha : Z.Actual a) :
    a.ActivatedSeed Z.K := ⟨Z.trace, Z.optic, measurements Z, ha⟩

omit [Digit] [OriginalSpaceLaws] in
/-- The full thermal activation existence statement at the pin. -/
theorem activation : ThetaInputLaws where
  ignites W := by
    obtain ⟨a, h⟩ := actual W
    exact ⟨a, projection W h⟩

/-- Preserve any real and complex seed choices already made on
specified subfamilies of the intervals. They may be specified
on different sets. They still use exactly the same meter. -/
theorem extend {E F : Therm → Prop}
    (r : ∀ t, E t → BandFamily Z.B t Unit)
    (p : ∀ t, F t → ComplexBandFamily Z.B t Unit)
    (hr : ∀ t h, Z.RealAct t (r t h)) (hp : ∀ t h, Z.ComplexAct t (p t h)) :
    ∃ a, Z.Actual a ∧ (∀ t h, a.red t = r t h) ∧ (∀ t h, a.plus t = p t h) := by
  classical
  obtain ⟨a, ha⟩ := actual Z
  let b : Activation Z.B :=
    ⟨fun t => if h : E t then r t h else a.red t,
     fun t => if h : F t then p t h else a.plus t⟩
  refine ⟨b, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    change Z.RealAct t (if h : E t then r t h else a.red t)
    split
    · exact hr _ _
    · exact ha.red t ht
  · intro t ht
    change Z.ComplexAct t (if h : F t then p t h else a.plus t)
    split
    · exact hp _ _
    · exact ha.plus t ht
  · intro t ht
    simp [b, ht]
  · intro t ht
    simp [b, ht]

omit [Digit] [OriginalSpaceLaws] in
/-- The full pinned supply statement, with extension and
provenance for every family already on the actual thermal data. -/
theorem lease : CuspComparison.Lease where
  supply W := ⟨measurements W, actual W, extend W, projection W⟩

omit [OriginalSpaceLaws] in
/-- The common seed part of [A, §F], on an arbitrary batch
with the required lower scale bound. Choose the seed families
before the meter. They work for every admissible meter. -/
theorem common (B : Batch α) [B.VanishingBatch] (K : LogScale B.U)
    (large : ∀ i, 1 ≤ K.height i) :
    ∃ a : Activation B, ∀ {m}, AsymptoticMeasurements B.U K.height m → a.PhaseSeeds K m := by
  choose x hx using fun t => Beacons.soak B.arena K.height large t reQ
  choose y hy using fun t => Beacons.soak B.arena K.height large t plusQ
  let a : Activation B := ⟨fun t i => StateSpace.glow t (x t i),
    fun t i => StateSpace.complexMaxwell t (y t i)⟩
  exact ⟨a, fun hm =>
    ⟨fun t _ => ⟨x t, hx t hm, rfl⟩, fun t _ => ⟨y t, hy t hm, rfl⟩⟩⟩

end
end SectionConjecture.LogBound.SeedGrid
