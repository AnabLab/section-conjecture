import SectionConjecture.LogBound.BoundaryCosts.PaidPair
import SectionConjecture.LogBound.SeedEstimates.AllGrades

/-!
# A common price and grid event for all issued visits

Trcal 114–189, 260–311. Only the formats, not the addresses which
use them, form a fixed finite list. The neighbourhoods depend on the
compact sets and grid. They work at every positive traversal tolerance.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter Topology
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates Schanuel.MovingFlags HodgeState Transport.PeriodCalibration
open scoped Grid Alphabet

section Visits

variable [OriginalSpaceLaws] [Arena.Facts] {α : Type} {k : α → ℝ}
    {a : ∀ i, ThermalData (k i)} {U : Ultrafilter α} {grows : Tendsto k U atTop}
    {N : ℕ} {t : Therm} {W : Square (HodgeState.sequence a grows).B t}
    {Z : Type} [Finite Z] {B : Z → Type} [∀ z, Fintype (B z)]
    {ι : ∀ z, B z → Type}
    [∀ z b, DecidableEq (ι z b)] [∀ z b, Fintype (ι z b)]
    {Tag : ∀ z, B z → Type} [∀ z b, Finite (Tag z b)]
    {T : ∀ z, (Σ b, Tag z b) → Type} [∀ z j, TopologicalSpace (T z j)]
    {P : ∀ z j, MarkedLines (T z j)}
    {β : ∀ z j, MarkedBlock (P z j) (ι z j.1)}
    {E : ∀ z j, ArchChart (β z j)}
    {n : Z → ℕ} {J H : ℝ} {loss : Z → ℝ}
    {c : Z → WireCost} {η : α → ℝ} {A err : Z → ℝ} {G D H₀ u₀ t₀ C : ℝ}
    {m n₀ C₀ : ℕ} {N₀ d : Z → ℕ}

/-- Combine the price event with the simultaneous
defect, marker bank and traversal tests used in `Paired.of_visits`.
At a retained index use this with the entry of any issued address.
No fixed bound on the number of addresses or embeddings is needed. -/
theorem common_visits (grid : GridBounds (HodgeState.sequence a grows).K N W)
    (punctured : ∀ z j, (P z j).Punctured) (plays : ∀ z j, (E z j).Plays N)
    {s : ∀ z j, Set (T z j)} (hs : ∀ z j, IsCompact (s z j))
    (hH : ∀ z, wireBound (ι z) (n z) J ≤ H) (hl : ∀ z, 0 < loss z)
    (paid : ∀ᶠ i in U, ∀ z,
      Paired.PricedEntry (ι z) (c z) (η i) G (A z) (J + t.width) (err z)
        D H₀ u₀ t₀ C m n₀ C₀ (N₀ z) (d z) (a i).c.fuel) :
    ∃ u : ∀ z j, Set (T z j), (∀ z j, u z j ∈ 𝓝ˢ (s z j)) ∧
      ∀ r > 0, ∀ᶠ i in U, ∀ z,
        Paired.PricedEntry (ι z) (c z) (η i) G (A z) (J + t.width) (err z)
          D H₀ u₀ t₀ C m n₀ C₀ (N₀ z) (d z) (a i).c.fuel ∧
        OnGrid (ι z) (n z) (a := a i) (Vec.line W i 0) J (c z).e r
          (Located (E z) (u z) H (k i)) ∧
        AllGrades (ι z) (a := a i) (Vec.line W i 0) N (loss z) := by
  choose u hu walk using fun z =>
    issued_visits grid (punctured z) (plays z) (hs z) (hH z) (c z).positive
  refine ⟨u, hu, fun r hr => eventually_all.mpr fun z => ?_⟩
  filter_upwards [paid, walk z r hr, all_grades (ι z) grid (hl z)] with i hp hw hg
  exact ⟨hp z, hw, hg⟩

end Visits

section Outer

open Flags RetainedTests ScheduleFields Frame Frame.Budget Amplitude
open JointInputs ChosenModes CalibratedSides

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

/-- The tariff chosen before the list and the mode. Take the price event
on the outer filter, so that it can be intersected directly with the grid
events. A later retained sequence need not be large for that filter. -/
def OuterTariff (D H u t C : ℝ) (m n₀ C₀ : ℕ) (G : ℝ) (M₀ : ℕ) : Prop :=
  ∀ {v : Survey} {r : v.Schedule} {N l : ℕ} (P : RegionData r N l) (π : ℕ → Demand)
    {Z : Type} [Finite Z] (c : Z → WireCost) (j : Z → ℕ)
    (_ : ∀ z, (c z).demand = π (j z)) (_ : ∀ z, M₀ ≤ (c z).M)
    {B : Z → Type} [∀ z, Fintype (B z)]
    (I : ∀ z, B z → Type) [∀ z b, Finite (I z b)]
    (U J : Z → ℝ) (d N₀ : Z → ℕ) (_ : ∀ z, 0 ≤ U z)
    (A : P.fields.E.calibration.Amplitudes),
    (∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := r) (impose P π).fields.ok i (A.m i)) →
    ∃ δ : Z → ℝ, (∀ z, 0 < δ z) ∧ ∀ᶠ i in P.fields.L.toFilter, ∀ z,
      Paired.PricedEntry (I z) (c z) (Amplitude.dyadic (A.m i)) G (U z) (J z) (δ z)
        D H u t C m n₀ C₀ (N₀ z) (d z) (P.q.Z.fuel i)

/-- Use the very same list and amplitude as in `PhysicalLayer.amplitude`,
with a single positive error for each format before the cloud is read. -/
theorem outer_tariff {D H u t C : ℝ} (m n₀ C₀ : ℕ) (hm : 0 < m)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hu : 0 < u) (ht : 0 < t) (hC : 0 ≤ C) :
    ∃ G M₀, OuterTariff D H u t C m n₀ C₀ G M₀ := by
  obtain ⟨G, M₀, price⟩ := priced_issued m n₀ C₀ hm hD hH hu ht hC
  refine ⟨G, M₀, ?_⟩
  intro v r N l P π Z _ c j hc hM B _ I _ U J d N₀ hU A hA
  obtain ⟨δ, hd, paid⟩ := WireCost.outer P π c j hc A hA
  have hk : Tendsto (fun i => (P.q.Z.fuel i).k) P.fields.L.toFilter atTop := P.q.Z.grows
  have hη : Tendsto (fun i => Amplitude.dyadic (A.m i)) P.fields.L.toFilter (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨A.small, Eventually.of_forall fun i => ?_⟩
    change 0 < Amplitude.dyadic (A.m i)
    unfold Amplitude.dyadic
    positivity
  refine ⟨δ, hd, eventually_all.mpr fun z => ?_⟩
  have loss := rim_issued (I z) (d z) C₀ (N₀ z) (J z) (hU z) hu hC (c z).positive
  filter_upwards [paid, hk.eventually price, (hk.prodMk hη).eventually loss] with i hi hp hr
  refine ⟨hi z, ?_⟩
  intro n R p ℓ σ w issued holes
  have h a := hr a (w a) (issued a) (holes a)
  exact ⟨hp _ (hM z) w issued, fun a => (h a).1, fun a => (h a).2⟩

end Outer
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
