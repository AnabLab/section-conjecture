import SectionConjecture.LogBound.CatalogueLevels.PrescribedReadings

/-!
# Bounds and probes on the installed products and rays

Proof-ProbeGrids §§5–6, trrank 293–360 and pometric 176–218.
For the native comparison the products and rays can already be
prescribed. It suffices to bound the actual products by the two
caps and the rays by their speed estimate. The rough bound here
can depend on that estimate. The later cap on sampled distances
is uniform before the choice of schedule.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags JointPlan JointPlan.Centres

attribute [local instance] Frame.finite Lifts.finite Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch} {N : ℕ} {vr : Grid.Rates}
  {G : GridInputs.Layer Q N vr} {S : MarkedWires.Shape} {h d R t : ℕ} {width ε : ℝ}
  {σ : ℕ → ℝ} {B : Scales.Band} {f : Frame S h d}

namespace JointPlan.Frame.LayerDistances

variable {u v : ℕ → ℕ} (L : f.LayerDistances Q G width ε σ t)

/-- The same wire fit supplies the orders for the two registers.
A rough upper bound suffices to read all slots, including the slots
of weight zero, with these very distances. -/
theorem probes_of_fits (he : 0 < ε) (hf : (f.wires sch.scale width ε).Fits u Q.Z.U)
    (hu : ∀ i, u i = sch.scale i ^ 2) (ha : f.ArcOrders sch.scale width ε Q.Z.U)
    (hb : ∃ C : ℝ, ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, L.distance i a j ≤ C) :
    L.ProbesAt u v := by
  have hw := sch.strictMono.tendsto_atTop.mono_left Q.free
  obtain ⟨_, _, om, oa, _⟩ := (f.wires sch.scale width ε).bounds he hf hu hw
  obtain ⟨C, hC⟩ := hb
  intro c U
  exact ProbeReadings.probes_of_rays (v := v) f Q hu G σ L ha hC om oa U

/-- The cap condition of §5 (items 1–4) on the two ordinary products
actually used in the comparison. Only good lifts are tested. -/
def ProductCaps : Prop :=
  ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a ∈ f.good i,
    Arena.Caps ScaleCap.l ScaleCap.u (L.common i a) ∧
    Arena.Caps ScaleCap.l ScaleCap.u (L.arc i a)

/-- The reference estimate of §5 (item 5) at the fixed reading time.
Long rays need not themselves stay between the caps. -/
def RayBounds (C : ℝ) : Prop :=
  ∀ᶠ i in (Q.Z.U : Filter ℕ),
    let B := C * √(Real.log (Q.Z.K.height i))
    let x := ProbeReadings.commonCold f Q width ε i
    dist (L.rayF i) x ≤ B ∧ dist (L.rayE i) x ≤ B ∧ dist (L.rayGraph i) x ≤ B ∧
      (∀ ν, dist (L.rayV i ν) x ≤ B) ∧ dist (L.rayH i) (ProbeReadings.arcCold f Q width ε i) ≤ B

private theorem through_cold {X : Type*} [PseudoMetricSpace X] {x y z : X} {A B s : ℝ}
    (hx : dist x z ≤ A * s) (hy : dist y z ≤ B * s) : dist x y ≤ (A + B) * s := by
  rw [add_mul]
  exact (dist_triangle_right x y z).trans (add_le_add hx hy)

/-- Triangle comparison through each cold anchor, with the same
constant for every layer and product having these bounds. The
normalization also covers indices where the logarithm vanishes. -/
theorem rough_of_caps (he : 0 < ε) (hf : (f.wires sch.scale width ε).Fits u Q.Z.U)
    (hu : ∀ i, u i = sch.scale i ^ 2) (hp : L.ProductCaps) {C : ℝ} (hr : L.RayBounds C) :
    let F : Bands := ⟨S.format width, S.format width⟩
    ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, L.distance i a j ≤
      max 0 ((ScaleCap.width * √(F.exponent : ℝ) + C) / ScaleCap.width) := by
  intro F
  have hw := sch.strictMono.tendsto_atTop.mono_left Q.free
  obtain ⟨_, _, om, oa, _⟩ := (f.wires sch.scale width ε).bounds he hf hu hw
  have hT : (0 : ℝ) < ScaleCap.width := by rw [rig_width]; norm_num
  filter_upwards [hp, hr, ProbeReadings.dist_cold_le_of_caps (fun i => (Q.engine i).arena) om,
    ProbeReadings.dist_cold_le_of_caps (fun i => (Q.engine i).arena) oa] with i p r hm ha a j
  unfold distance
  split_ifs with hg
  · have h₁ := hm _ (p a hg).1
    have h₂ := ha _ (p a hg).2
    rw [← Q.height i] at h₁ h₂
    refine ProbeReadings.div_le_max hT (Real.sqrt_nonneg _) ?_
    cases j with
    | F => exact through_cold h₁ r.1
    | E => exact through_cold h₁ r.2.1
    | graph => exact through_cold h₁ r.2.2.1
    | V ν => exact through_cold h₁ (r.2.2.2.1 ν)
    | H => exact through_cold h₂ r.2.2.2.2
  · exact le_max_left _ _

end JointPlan.Frame.LayerDistances

end
end SectionConjecture.LogBound
