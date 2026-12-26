import SectionConjecture.LogBound.CatalogueLevels.RealizedGeometry
import SectionConjecture.LogBound.JointPlan.Centres.DistanceCap
import SectionConjecture.LogBound.PassiveWindows.Allowance

/-!
# Read the original products on the entire lift population

In trcal 45–55 and 129–163 the calibrated distance is taken on the
original product, before recentering. It is constant over the markings
and windows of a lift (trsync 179–186). Use all lifts for this distance
and restrict to good lifts only when comparing with the rank reading.

The bound for the full population must be chosen before the native phase
regime (Proof-PrescribedRows §5.2). The product caps below are required
even on discarded lifts. A good lift provides a
comparison point for all five rays. Only the rank bound at that lift
enters, so a schedule-dependent speed estimate suffices for the rays.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Frame

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags Centres

attribute [local instance] Frame.finite Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch} {N : ℕ} {vr : Grid.Rates}
  {G : GridInputs.Layer Q N vr} {S : MarkedWires.Shape} {h d t : ℕ} {width ε Bc : ℝ}
  {σ : ℕ → ℝ} {f : Frame S h d}

/-- The preassigned rank cap plus the normalized diameter bound on the
two capped registers. In particular there is no speed parameter here. -/
def sourceCap (S : MarkedWires.Shape) (width ε : ℝ) (t : ℕ) : ℝ :=
  let F : Bands := ⟨S.format width, S.format width⟩
  distanceCap S width ε t + 2 * √(F.exponent : ℝ)

theorem distanceCap_le_sourceCap : distanceCap S width ε t ≤ sourceCap S width ε t :=
  le_add_of_nonneg_right (by positivity)

theorem sourceCap_nonneg : 0 ≤ sourceCap S width ε t :=
  distanceCap_nonneg.trans distanceCap_le_sourceCap

namespace LayerDistances

variable {u : ℕ → ℕ} (L : f.LayerDistances Q G width ε σ t)

/-- The full geometric reading of trcal 45–55 and 129–163. The arc product is
used at H, the common product at all other tests. Evaluate the prescribed
products and rays even on lifts discarded by the rank calculation. -/
def fullDistance (i : ℕ) (a : f.Γ i) (j : Reference h d) : ℝ :=
  (match j with
    | .H => dist (L.arc i a) (L.rayH i)
    | .F => dist (L.common i a) (L.rayF i)
    | .E => dist (L.common i a) (L.rayE i)
    | .graph => dist (L.common i a) (L.rayGraph i)
    | .V ν => dist (L.common i a) (L.rayV i ν)) /
    (ScaleCap.width * √(Real.log (Q.Z.K.height i)))

theorem fullDistance_nonneg (i : ℕ) (a : f.Γ i) (j : Reference h d) :
    0 ≤ L.fullDistance i a j := by
  unfold fullDistance
  refine div_nonneg ?_ (mul_nonneg (by norm_num [rig_width]) (Real.sqrt_nonneg _))
  cases j <;> exact dist_nonneg

open scoped Classical in
/-- The rank reading cuts off just the lifts outside the good set. -/
theorem distance_eq_full (i : ℕ) (a : f.Γ i) (j : Reference h d) :
    L.distance i a j = if a ∈ f.good i then L.fullDistance i a j else 0 := rfl

/-- The caps of the original product are available before excluding
lifts from the rank computation. -/
def AllProductCaps : Prop :=
  ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a,
    Arena.Caps ScaleCap.l ScaleCap.u (L.common i a) ∧
    Arena.Caps ScaleCap.l ScaleCap.u (L.arc i a)

theorem productCaps_of_all (hp : L.AllProductCaps) : L.ProductCaps :=
  hp.mono fun _ h a _ => h a

/-- The five source readings at a request. Only V depends on the
request, and H uses the arc register of this same lift. -/
def fullProbe (i : ℕ) (ν : Request h d) (j : Test) (a : f.Γ i) : ℝ :=
  L.fullDistance i a (Reference.probe ν j)

/-- No loss from comparison with ranks on the good set. The finite
realization error belongs to the geometric sum before this comparison. -/
theorem fullProbe_eq {i : ℕ} (ν : Request h d) (j : Test) {a : f.Γ i}
    (ha : a ∈ f.good i) :
    L.fullProbe i ν j a = L.distance i a (Reference.probe ν j) := by
  rw [L.distance_eq_full, ite_eq_left ha]
  rfl

/-- Compare two products through the same cold point. The height may
be one. No bound on the distance of the reference from the cold point
is needed in this comparison. -/
private theorem compare_capped {X : Type*} [PseudoMetricSpace X] {x y o : X} (r : X)
    {T s M : ℝ} (hT : 0 < T) (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hx : dist x o ≤ T * M * s) (hy : dist y o ≤ T * M * s) :
    dist x r / (T * s) ≤ dist y r / (T * s) + 2 * M := by
  have hd : dist x y ≤ (2 * M) * (T * s) := by
    refine (dist_triangle_right x y o).trans ((add_le_add hx hy).trans_eq ?_)
    ring
  have hu : dist x y / (T * s) ≤ 2 * M := by
    rcases hs.eq_or_lt with h | h
    · rw [← h, mul_zero, div_zero]
      positivity
    exact (div_le_iff₀ (by positivity : 0 < T * s)).mpr hd
  rw [add_comm]
  refine le_trans (div_le_div_of_nonneg_right (dist_triangle x y r) (by positivity)) ?_
  rw [add_div]
  exact add_le_add_left hu _

/-- Each original product can be compared to each other one without
moving the reference. The same index works for all pairs and tests. -/
theorem fullDistance_compare (he : 0 < ε) (hf : (f.wires sch.scale width ε).Fits u Q.Z.U)
    (hu : ∀ i, u i = sch.scale i ^ 2) (hp : L.AllProductCaps) :
    let F : Bands := ⟨S.format width, S.format width⟩
    ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a b j,
      L.fullDistance i a j ≤ L.fullDistance i b j + 2 * √(F.exponent : ℝ) := by
  intro F
  have hw := sch.strictMono.tendsto_atTop.mono_left Q.free
  obtain ⟨_, _, om, oa, _⟩ := (f.wires sch.scale width ε).bounds he hf hu hw
  have hT : (0 : ℝ) < ScaleCap.width := by rw [rig_width]; norm_num
  filter_upwards [hp, ProbeReadings.dist_cold_le_of_caps (fun i => (Q.engine i).arena) om,
    ProbeReadings.dist_cold_le_of_caps (fun i => (Q.engine i).arena) oa] with i p hm ha a b j
  rw [← Q.height i] at hm ha
  have hm' := fun r => compare_capped r hT (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (hm _ (p a).1) (hm _ (p b).1)
  have ha' := fun r => compare_capped r hT (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (ha _ (p a).2) (ha _ (p b).2)
  unfold fullDistance
  cases j with
  | F => exact hm' (L.rayF i)
  | E => exact hm' (L.rayE i)
  | graph => exact hm' (L.rayGraph i)
  | V ν => exact hm' (L.rayV i ν)
  | H => exact ha' (L.rayH i)

/-- Vanishing discarded mass supplies at least one good lift at each
late index. Use its rank bound for all the readings, including those
on the discarded set. -/
theorem fullDistance_bound (he : 0 < ε) (hf : (f.wires sch.scale width ε).Fits u Q.Z.U)
    (hu : ∀ i, u i = sch.scale i ^ 2) (hp : L.AllProductCaps)
    (hl : Tendsto (f.law.loss f.good) (Q.Z.U : Filter ℕ) (𝓝 0))
    (hr : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, L.distance i a j ^ 2 ≤ distanceCap S width ε t ^ 2)
    (hB : sourceCap S width ε t ≤ Bc) :
    ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, |L.fullDistance i a j| ≤ Bc := by
  classical
  filter_upwards [L.fullDistance_compare he hf hu hp, hl.eventually (gt_mem_nhds zero_lt_one),
    hr] with i hi h hg a j
  have ne : (f.good i).Nonempty := by
    by_contra h₀
    have he : f.law.loss f.good i = 1 := by
      simp [Population.loss, Set.not_nonempty_iff_eq_empty.mp h₀, f.law.total]
    exact (lt_irrefl (1 : ℝ)) (he ▸ h)
  obtain ⟨b, hb⟩ := ne
  have hd := (sq_le_sq.mp (hg b j))
  rw [abs_of_nonneg distanceCap_nonneg, L.distance_eq_full, ite_eq_left hb,
    abs_of_nonneg (L.fullDistance_nonneg i b j)] at hd
  rw [abs_of_nonneg (L.fullDistance_nonneg i a j)]
  exact (hi a b j).trans ((add_le_add_left hd _).trans hB)

/-- The rank estimates needed for the same native bound also hold
off the good set, since the rank reading there is zero. -/
theorem rank_sq_of_full {i : ℕ} (hb : ∀ a j, |L.fullDistance i a j| ≤ Bc)
    (a : f.Γ i) (j : Reference h d) :
    L.distance i a j ^ 2 ≤ Bc ^ 2 := by
  rw [L.distance_eq_full]
  split
  · exact sq_le_sq.mpr ((hb a j).trans (le_abs_self _))
  · simpa using sq_nonneg Bc

/-- The two comparisons of `MarkedTests` on the original population
and the squared bound used by `NativeReplica.charts`. The source and
rank measurements use the same reading time and the same products. -/
theorem marked_bounds {δ : ℝ} (hδ : 0 < δ) (he : 0 < ε)
    (hf : (f.wires sch.scale width ε).Fits u Q.Z.U) (hu : ∀ i, u i = sch.scale i ^ 2)
    (hp : L.AllProductCaps)
    (hl : Tendsto (f.law.loss f.good) (Q.Z.U : Filter ℕ) (𝓝 0))
    (hr : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, L.distance i a j ^ 2 ≤ distanceCap S width ε t ^ 2)
    (hB : sourceCap S width ε t ≤ Bc) :
    ∀ᶠ i in (Q.Z.U : Filter ℕ), (∀ a j, L.distance i a j ^ 2 ≤ Bc ^ 2) ∧
      ∀ ν : Request h d,
        (∀ j a, a ∈ f.good i →
          |L.fullProbe i ν j a - L.distance i a (Reference.probe ν j)| ≤
            PassiveWindows.allowance δ Bc / 2) ∧
        (∀ j a, |L.fullProbe i ν j a| ≤ Bc) := by
  have ha := half_pos (PassiveWindows.allowance_pos hδ (sourceCap_nonneg.trans hB))
  filter_upwards [L.fullDistance_bound he hf hu hp hl hr hB] with i hb
  refine ⟨L.rank_sq_of_full hb, fun ν => ⟨fun j a h => ?_, fun j a => hb a _⟩⟩
  rw [L.fullProbe_eq ν j h, sub_self, abs_zero]
  exact ha.le

end LayerDistances

end
end SectionConjecture.LogBound.JointPlan.Frame

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open MeasuredFlags OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

local instance fullReadingSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance fullReadingDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance fullReadingArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

variable {u} {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ N l₀ : ℕ}
  {y : PhysicalLayer u N l₀}
  {σ : ℕ → ℝ} {frame : JointPlan.Frame S (2 * f.π.a) d}
  {L : frame.LayerDistances (ThermalSamples.input u y.V y.free) y.g width r.window.lambda₀ σ t₀}
  {C : ℝ}

/-- Apply the comparison while choosing the native charts on this
physical layer. The rank estimate uses only the displays, the readings
and one Hodge record. In particular the source cap can be chosen before
the schedule and before the constant in the speed estimate is known. -/
theorem Displays.source_bounds (g : y.Displays frame width σ)
    (hp : L.AllProductCaps) (hr : L.RayBounds C)
    (h : y.g.Readings (Register.retained u r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
      width r.window.lambda₀ σ) (H : Ranks.Hodge (2 * f.π.a) d R₀)
    (hδ : 0 < δ) (hB : JointPlan.Frame.sourceCap S width r.window.lambda₀ t₀ ≤ Bc) :
    ∀ᶠ i in y.L.toFilter, (∀ a j, L.distance i a j ^ 2 ≤ Bc ^ 2) ∧
      ∀ ν : Request (2 * f.π.a) d,
        (∀ j a, a ∈ frame.good i →
          |L.fullProbe i ν j a - L.distance i a (Reference.probe ν j)| ≤
            allowance δ Bc / 2) ∧
        (∀ j a, |L.fullProbe i ν j a| ≤ Bc) :=
  L.marked_bounds hδ r.window.positive g.fits (Register.square u r.round) hp g.loss
    (g.bounded (L.productCaps_of_all hp) hr h H) hB

end PhysicalLayer

end
end SectionConjecture.LogBound.CatalogueLevels
