import SectionConjecture.LogBound.Active.Vanishing
import SectionConjecture.LogBound.JointPlan.Centres
import SectionConjecture.LogBound.JointPlan.Centres.Readings
import SectionConjecture.LogBound.MeasuredFlags.ProbeCap

/-!
# A uniform cap on the distances of the measured layer

Sections 15–17, in particular the sampling in Lemma 17.1. Test any proposed
exception by concentrating all slots there. The rough bound, which may depend
on the layer, suffices to pass to a standard part. The final bound depends only
on the format, width, mesh and reading time.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags

attribute [local instance] Frame.finite Lifts.finite
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {S : MarkedWires.Shape} {w u v : ℕ → ℕ} {h d R t c : ℕ}
  {width ε : ℝ} {B : Scales.Band} {U : Ultrafilter (Active.Stage u v c)}
  {L : Ultrafilter ℕ} {f : Frame S h d}

namespace Frame

/-- The largest level count is that of V. Allow one extra unit in the square
to lift the standard-part inequality to an eventual inequality. -/
def distanceCap (S : MarkedWires.Shape) (width ε : ℝ) (t : ℕ) : ℝ :=
  let F : Bands := ⟨S.format width, S.format width⟩
  Real.sqrt (((t : ℝ)^2 + 1) *
    (((↑(F.common.levels ε + 4) : ℝ)^2 + 1) * ((F.exponent : ℝ) + 1)) + 1)

theorem distanceCap_nonneg : 0 ≤ distanceCap S width ε t := Real.sqrt_nonneg _

/-- A probe of every good sample is enough. No identification of ranks or
of the two local frames is used in the bound. -/
theorem distance_le_of_sampled (hU : Tendsto Active.Stage.world U.toFilter World.good)
    (he : indices hU = L.toFilter) (hε : 0 < ε)
    (hf : (f.wires w width ε).Fits u L.toFilter) (sq : ∀ j, u j = w j ^ 2)
    (hw : Tendsto w L.toFilter atTop)
    (hb : ∃ C : ℝ, ∀ᶠ i in L.toFilter, ∀ a j, f.distance i a j ^ 2 ≤ C)
    (hs : ∀ z : (f.lifts w width ε t).Sample, (f.lifts w width ε t).Good z L.toFilter →
      Nonempty (f.Sampled w width ε B U R t z)) :
    ∀ᶠ i in L.toFilter, ∀ a ∈ f.good i, ∀ j,
      f.distance i a j ^ 2 ≤ distanceCap S width ε t ^ 2 := by
  classical
  let F : Bands := ⟨S.format width, S.format width⟩
  let D := ((t : ℝ)^2 + 1) * (((↑(F.common.levels ε + 4) : ℝ)^2 + 1) *
    ((F.exponent : ℝ) + 1))
  have ecap : distanceCap S width ε t ^ 2 = D + 1 := Real.sq_sqrt (by positivity)
  simp_rw [ecap]
  suffices h : ∀ᶠ i in L.toFilter, ∀ j, ∀ a ∈ f.good i,
      f.distance i a j ^ 2 ≤ D + 1 from h.mono fun _ hi a ha j => hi j a ha
  refine eventually_all.mpr fun j => ?_
  by_contra hbad
  have bad : ∀ᶠ i in L.toFilter, ∃ a ∈ f.good i, D + 1 < f.distance i a j ^ 2 := by
    filter_upwards [Ultrafilter.eventually_not.mpr hbad] with i hi
    push Not at hi
    exact hi
  have ne (i) : Nonempty (f.Γ i) := by
    obtain ⟨z, _⟩ := WeightedSample.compress ((f.lifts w width ε t).x i)
      (f.law.nonneg i) (f.law.total i)
    exact ⟨z.index 0⟩
  obtain ⟨s, hs₀, hs₁⟩ := bad.exists_mem
  choose! a ha₀ using hs₁
  have ha := (eventually_mem_set.mpr hs₀).mono ha₀
  let z : (f.lifts w width ε t).Sample := fun i =>
    ⟨fun _ => a i, fun k => if k = 0 then 1 else 0,
      fun k => by split <;> norm_num, by simp⟩
  obtain ⟨p⟩ := hs z (ha.mono fun i hi _ => hi.1)
  obtain ⟨_, _, om, oa, _⟩ := (f.wires w width ε).bounds hε hf sq hw
  rw [← he] at om oa
  have cap : ∀ᶠ q in U.toFilter, q.read (fun i => f.distance i (a i) j ^ 2) ≤ D := by
    filter_upwards [p.probes.distance_le hU sq om oa j] with q hq
    exact hq 0
  obtain ⟨C, hc⟩ := hb
  have hlim : ∀ᶠ i in indices hU, f.distance i (a i) j ^ 2 ∈ Set.Icc (D + 1) C := by
    rw [he]
    filter_upwards [ha, hc] with i hi hh
    exact ⟨hi.2.le, hh _ _⟩
  obtain ⟨r, hr, lim⟩ := ordinary_limit hU hlim
  exact (lt_add_one D).not_ge (hr.1.trans (le_of_tendsto (of_limit hU lim).2 cap))

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch} {N : ℕ}
  {vr : Grid.Rates} {G : GridInputs.Layer Q N vr} {σ : ℕ → ℝ}

/-- On the measured layer the distances outside the good set are zero.
Thus the same cap works on the full population before choosing the
accuracy in the chart comparison. -/
theorem LayerDistances.bounded (D : f.LayerDistances Q G width ε σ t)
    (hε : 0 < ε) (hf : (f.wires sch.scale width ε).Fits u Q.Z.U)
    (sq : ∀ j, u j = sch.scale j ^ 2) (hu : StrictMono u) (hv : StrictMono v)
    (hb : ∃ C : ℝ, ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, D.distance i a j ≤ C)
    (hs : ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Active.Stage u v c))
      (hU : Tendsto Active.Stage.world U.toFilter World.good),
      indices hU = Q.Z.U → PreservesZero U Q.Z.U →
      ∀ z : ((f.withDistances D.distance).lifts sch.scale width ε t).Sample,
        ((f.withDistances D.distance).lifts sch.scale width ε t).Good z Q.Z.U →
        Nonempty ((f.withDistances D.distance).Sampled sch.scale width ε B U R t z)) :
    ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j,
      (f.withDistances D.distance).distance i a j ^ 2 ≤ distanceCap S width ε t ^ 2 := by
  obtain ⟨c, hc, h⟩ := Active.lift_vanishing
  obtain ⟨U, hU, he, hz⟩ := h hu hv Q.Z.U Q.free
  obtain ⟨C, hC⟩ := hb
  have rough : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j,
      (f.withDistances D.distance).distance i a j ^ 2 ≤ C ^ 2 := by
    filter_upwards [hC] with i hi a j
    rw [D.withDistances_distance]
    exact pow_le_pow_left₀ (D.distance_nonneg i a j) (hi a j) _
  have hw := sch.strictMono.tendsto_atTop.mono_left Q.free
  have hh := distance_le_of_sampled (f := f.withDistances D.distance) hU he hε hf sq hw
    ⟨_, rough⟩ (hs c hc U hU he hz)
  filter_upwards [hh] with i hi a j
  by_cases ha : a ∈ f.good i
  · exact hi a ha j
  · rw [D.withDistances_distance, LayerDistances.distance.eq_def, ite_eq_right ha,
      zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

/-- In particular, the sampling hypothesis of the rank calculation
already gives this bound when the distances come from a layer. -/
theorem LayerDistances.bounded_of_samples (D : f.LayerDistances Q G width ε σ t)
    (hε : 0 < ε) (hf : (f.wires sch.scale width ε).Fits u Q.Z.U)
    (sq : ∀ j, u j = sch.scale j ^ 2) (hu : StrictMono u) (hv : StrictMono v)
    (hb : ∃ C : ℝ, ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, D.distance i a j ≤ C)
    (hs : (f.withDistances D.distance).Samples sch.scale width ε B u v R t Q.Z.U) :
    ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j,
      (f.withDistances D.distance).distance i a j ^ 2 ≤ distanceCap S width ε t ^ 2 := by
  have hw := sch.strictMono.tendsto_atTop.mono_left Q.free
  obtain ⟨_, _, om, oa, _⟩ := (f.wires sch.scale width ε).bounds hε hf sq hw
  refine D.bounded (B := B) (R := R) hε hf sq hu hv hb ?_
  intro c hc U hU he hz z hg
  obtain ⟨p, _⟩ := hs om oa c hc U hU he hz z hg
  exact ⟨p⟩

end Frame

end
end SectionConjecture.LogBound.JointPlan
