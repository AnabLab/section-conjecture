import SectionConjecture.LogBound.SeedEstimates.Program
import SectionConjecture.LogBound.ChosenModes.Outer

/-!
# Numerical calibration at the selected dyadic mode

Proof-SeedSquare §4 and §23.8. First bound the width of every
seating with a given format. The resulting balance demand is
independent of the field, the markings and the chosen mode.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter Topology
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShearCalibration AnnularComparison
open CalibratedSides
open scoped Grid Alphabet

/-- The scalar bounds needed at one entry of the demand list.
Several moving or scalar preparations can use the same entry. -/
structure WireCost where
  demand : Demand
  M : ℕ
  s : ℝ
  e : ℝ
  positive : 0 < e

namespace WireCost

/-- Numerical conclusions on the actual thermal input. -/
structure Paid [OriginalSpaceLaws] (c : WireCost) (F : ThermalInput) [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)] (η δ : ℝ) : Prop where
  pos : 0 < η
  unit : η ≤ 1
  room : c.s ≤ √(Real.log F.k)
  cost : MarkedMesh.charge c.M η ≤ min c.e δ
  balance : Balance F c.demand.T c.demand.L c.demand.D c.demand.R (c.e/5) δ η

end WireCost

section

variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, Finite (ι b)]
    {N : ℕ} {J k A ε : ℝ} {T : Therm}

variable (ι N J) in
/-- A common coefficient for the depth and the widths of all panels.
The sum covers arbitrary finite label types, including the scalar case. -/
def wireBound : ℝ := max J
  (∑ b : B, Nat.card (ι b × Bool) * (N : ℝ) * |Real.log Digit.val|)

/-- The region length constraint gives the stated logarithmic bound on every wire. -/
theorem wireWidth {R : B → ℕ → Type} {p : Plan R N}
    (hk : 1 ≤ k) (hp : p.Fits k) (z : B × Fin N) :
    width (p.M ι z) ≤ wireBound ι N J * Real.log k := by
  have h : Nat.card (ι z.1 × Bool) * (N : ℝ) * |Real.log Digit.val| ≤ wireBound ι N J :=
    (Finset.single_le_sum
      (f := fun b => Nat.card (ι b × Bool) * (N : ℝ) * |Real.log Digit.val|)
      (fun _ _ => by positivity) (Finset.mem_univ z.1)).trans (le_max_right ..)
  rw [Plan.M, panel, Region.width_columns]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.log_nonneg hk))
  rw [mul_right_comm _ (abs _), mul_assoc _ (N : ℝ)]
  refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) ?_
  have := hp z
  gcongr

variable (ι N J T) in
/-- Choose the amplitude after fixing the depth and before the budget. -/
def wireAmplitude : ℝ := √(max (J ^ 2) ((J + T.width) ^ 2) * wireBound ι N J)

variable [OriginalSpaceLaws]

/-- For a finite family of moving and scalar formats, all sufficiently
large common depths admit invoices at the indicated amplitudes. -/
theorem wireBudgets [Arena.Facts] {Z : Type} [Finite Z]
    {U : Z → Type} [∀ z, Fintype (U z)]
    (I : ∀ z, U z → Type) [∀ z b, Finite (I z b)]
    (n : Z → ℕ) (t : Z → Therm) (he : 0 < ε) :
    ∀ᶠ j : ℝ in atTop, 0 ≤ j ∧
      Nonempty (∀ z, Budget (I z) (n z) (t z).width j (wireAmplitude (I z) (n z) j (t z)) ε) := by
  have h := eventually_all.mpr fun z => budgets (I z) (n z) (t z).width_nonneg he
  filter_upwards [eventually_ge_atTop (0 : ℝ), h] with j hj h
  exact ⟨hj, ⟨fun z => (h z _).some⟩⟩

/-- This entry is fixed before seating a particular marked source. -/
def Budget.wireCost (b : Budget ι N T.width J A ε)
    (ha : wireAmplitude ι N J T ≤ A) (L : ℕ) (D : ℝ) (M : ℕ) : WireCost :=
  let t := b.calibration (Real.sqrt_le_iff.mp ha).1
  ⟨⟨T, L, D, wireBound ι N J⟩, M, b.stage.s, t.choose, t.choose_spec.1⟩

namespace WireCost

variable {Z : Type} [Finite Z] (c : Z → WireCost)

/-- A fixed finite list can be used simultaneously at all sufficiently
late indices. The bound is uniform over every marking and lift using
an entry, even if their numbers grow along the filter. -/
theorem simultaneous {f : Filter ℕ}
    (F : ℕ → ThermalInput) [∀ i, (F i).Policy]
    [∀ i, Fact (FlagTests.FlagTemplateLaws (F i).C)]
    {η : ℕ → ℝ} (pos : ∀ i, 0 < η i)
    (small : Tendsto η f (𝓝 0)) (large : Tendsto (fun i => (F i).k) f atTop)
    (rates : ∀ z : Z, ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in f,
      Balance (F i) (c z).demand.T (c z).demand.L (c z).demand.D (c z).demand.R ε δ (η i)) :
    ∃ δ : Z → ℝ, (∀ z, 0 < δ z) ∧ ∀ᶠ i in f, ∀ z, (c z).Paid (F i) (η i) (δ z) := by
  have h (z : Z) := rates z ((c z).e / 5) (div_pos (c z).positive (by norm_num))
  choose δ hd hb using h
  refine ⟨δ, hd, eventually_all.mpr fun z => ?_⟩
  have hr := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp large)
  have hcost : Tendsto (fun i => MarkedMesh.charge (c z).M (η i)) f (𝓝 0) := by
    simpa only [MarkedMesh.charge, mul_zero, zero_mul] using
      (small.const_mul (Pool.fee (c z).M : ℝ)).mul_const (√(2 : ℝ))
  filter_upwards [small.eventually (ge_mem_nhds one_pos), hr.eventually_ge_atTop (c z).s,
    hcost.eventually (ge_mem_nhds (lt_min (c z).positive (hd z))), hb z] with i hu hs hc hi
  exact ⟨pos i, hu, hs, hc, hi⟩

end WireCost

end

open Flags RetainedTests ScheduleFields Frame Frame.Budget Amplitude
open JointInputs ChosenModes

local instance wireSpace : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance wireArena : Arena.Facts := Arena.Facts.holds

variable {w : Survey} {r : w.Schedule} {N d : ℕ}
    (P : RegionData r N d) (π : ℕ → Demand)
    {Z : Type} [Finite Z] (c : Z → WireCost) (j : Z → ℕ)
    (hc : ∀ z, (c z).demand = π (j z))

include hc in
/-- Apply the imposed balance tests before passing to a subsequence.
This is the same amplitude as for the energy and field tests. -/
theorem WireCost.outer (A : P.fields.E.calibration.Amplitudes)
    (hu : ∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := r) (impose P π).fields.ok i (A.m i)) :
    ∃ δ : Z → ℝ, (∀ z, 0 < δ z) ∧ ∀ᶠ i in P.fields.L.toFilter, ∀ z,
      (c z).Paid (P.q.Z.fuel i) (dyadic (A.m i)) (δ z) := by
  apply simultaneous c P.q.Z.fuel (fun i => by unfold dyadic; positivity) A.small P.q.Z.grows
  intro z ε he
  rw [hc z]
  exact ChosenModes.outer P π A hu (j z) he

include hc in
/-- The same conclusion along any retained sequence with the
original scalar tests and balance guarantees. The sequence need
not be large for the outer ultrafilter. -/
theorem WireCost.sequence {g : Calibration r} {A : g.Amplitudes}
    {keep : ℕ → ℕ → Prop} {s : ℕ → ℕ}
    (hs : Sequence A P.fields.ok keep s) (hb : Balanced P π A s) :
    ∃ δ : Z → ℝ, (∀ z, 0 < δ z) ∧ ∀ᶠ i in atTop, ∀ z,
      (c z).Paid (P.q.Z.fuel (s i)) (dyadic (A.m (s i))) (δ z) := by
  apply simultaneous c (fun i => P.q.Z.fuel (s i)) (fun i => by unfold dyadic; positivity)
    hs.small (large P.g.frame hs.mono)
  intro z ε he
  rw [hc z]
  exact hb (j z) ε he

end
end SectionConjecture.LogBound.SeedEstimates
