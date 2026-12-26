import SectionConjecture.LogBound.SeedEstimates.IssuedDepth
import SectionConjecture.LogBound.SeedEstimates.WireRates

/-!
# Calibrating the moving wires at the common dyadic mode

Trcal 62–63 and Proof-SeedSquare §4. A single natural size for
the existing list of balance demands suffices for every issued
family with the given bounds. Use the budget at that very mode
for the angular estimate in both directions.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShearCalibration AnnularComparison
open scoped Grid Alphabet

variable {k η : ℝ} {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}

private theorem size_le_fee (M : ℕ) : M ≤ Pool.fee M := by
  unfold Pool.fee
  exact le_trans (show M ≤ M + 2*M + 2 + (M + 2*M + 2) +
    (M + 2*M + 2) * (M + 2*M + 2 + 1) by omega) ((le_max_right ..).trans (le_max_left ..))

/-- The tariff bound G and the integer M may be fixed before the
plan, the marking and the angular scale. -/
structure Priced (r : Family ι p ℓ σ) (k G : ℝ) (M : ℕ) : Prop where
  large : 1 < k
  nonneg : 0 ≤ G
  room : ∀ z, (r z).Room
  pay : ∀ z, (r z).tariff ≤ G * k
  charge : ∀ η : ℝ, 0 < η → Wire.charge G η ≤ MarkedMesh.charge M η

/-- One entry size suffices for all sufficiently late families. The
size may be increased to meet further conditions on the same entry. -/
theorem priced_issued {D H c t P : ℝ} (m n₀ C₀ : ℕ) (hm : 0 < m)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hc : 0 < c) (ht : 0 < t) (hP : 0 ≤ P) :
    ∃ (G : ℝ) (M₀ : ℕ), ∀ᶠ k : ℝ in atTop, ∀ M ≥ M₀,
      ∀ {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)] {N : ℕ}
        {R : B → ℕ → Type} {p : Plan R N} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
        (r : Family ι p ℓ σ),
        (∀ z, (r z).Issued k D H c t P m n₀ C₀) → Priced r k G M := by
  obtain ⟨G, hG, hu⟩ := Wire.uniform_issued m n₀ C₀ hm hD hH hc ht hP
  obtain ⟨M₀, h₀⟩ := exists_nat_gt (1 + 2 * G)
  refine ⟨G, M₀, ?_⟩
  filter_upwards [hu, eventually_gt_atTop 1] with k hk hk'
  intro M hM B _ ι _ N R p ℓ σ r hr
  refine ⟨hk', hG, fun z => (hk _ (hr z)).1, fun z => (hk _ (hr z)).2.1, fun η hη => ?_⟩
  have h : 1 + 2 * G ≤ Pool.fee M := h₀.le.trans (Nat.cast_le.mpr (hM.trans (size_le_fee M)))
  unfold Wire.charge MarkedMesh.charge
  gcongr

variable [OriginalSpaceLaws] [Arena.Facts] {a : ThermalData k}
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {song : Spin → BlockStates ι R a.c.fuel.A} {J A ε δ D G t : ℝ} {L M : ℕ} {temp : Therm}
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y]
    {m : SampleProduct ι R Y} {q : Probe Y}
    {r : Family ι p ℓ σ} (g : ∀ z, (r z).Slice)
    (v : Budget ι N temp.width J A ε) (ha : wireAmplitude ι N J temp ≤ A)

attribute [local instance] instAddCommGroupXRegister instAddCommGroupLRegister
  instAddCommGroupHRegister instAlphabetLRegister instAlphabetHRegister

local notation "bill" => v.wireCost (T := temp) ha L D M
local notation "idC" => RingHom.id ℂ

/-- Use the same paid entry and the same signal for calibration and
for the two remaining geometric tests. -/
theorem Priced.configure (h : Priced r k G M) (hJ : 0 ≤ J) (ready : Ready k m p)
    (paid : (bill).Paid a.c.fuel η δ)
    (modulus : ModulusGoal r g a η)
    (loops : ∀ z θ, ∃ u : AverageRule a.c.fuel η (p.M ι z) (p.M ι z),
      Nonempty (CalibratedSides.Pair
        (register ℓ idC (fleet r g k η) I song J temp.width z) θ temp L D (bill).e δ u) ∧
      ∀ n, ∀ᶠ i in a.c.pod.b.U, (r z).actual θ (TensorBand.span n) i
        (TensorBand.tone k η n i) = (u n i).val)
    (vertical : ∀ z, Adapter.volume (band ι p z) J temp.width k ≠ 0 →
      Adapter.Sight (band ι p z) (k := k) η J temp.width
        (r z).actual (2 * (4 * (A+1) * (bill).e))) :
    ScaledContinuity a.c ℓ idC (fleet r g k η) (v.invoice.order k m p) q J t ∧
      ∀ z, Tests (register ℓ idC (fleet r g k η) I song J temp.width z) I.season.L A v.τ := by
  have hA := Real.sqrt_le_iff.mp ha
  have he := (v.calibration hA.1).choose_spec
  exact calibrate r g a v hJ rfl h.large paid.pos ready (le_max_left ..)
    (wireWidth ready.one ready.plan) hA.1 hA.2 (bill).positive he.2.1 he.2.2
    paid.balance h.room h.nonneg h.pay ((h.charge η paid.pos).trans paid.cost)
    (modulus h.large paid.pos h.room) loops vertical

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
