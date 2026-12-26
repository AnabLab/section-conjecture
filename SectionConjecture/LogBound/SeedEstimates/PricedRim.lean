import SectionConjecture.LogBound.SeedEstimates.IssuedCalibration
import SectionConjecture.LogBound.SeedEstimates.RimLoss

/-!
# Paying the issued wires on the retained sequence

Trcal 260–311 and trchoice 6–9. Fix the tariff bound and a minimum
entry size before writing the list of demands. On any retained
sequence the same dyadic mode then pays that list and controls the
vertical loss, uniformly over the plans and markings at each height.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter Topology
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShearCalibration AnnularComparison
open CalibratedSides
open scoped Grid Alphabet

/-- Price, depth and rim tests for one issued family. The parameter
`J'` is the depth plus temperature width, and `d` bounds the integral
entries of the transported shear. -/
structure PricedRim {B : Type} [Fintype B] {ι : B → Type} [∀ b, Finite (ι b)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (w : Family ι p ℓ σ) (c : WireCost) (k η G A J' C : ℝ) (d : ℕ) : Prop where
  price : Priced w k G c.M
  depth : B × Fin N → ℓ.S false ≤ C * k
  rim : ∀ z, let b := band ι p z
    allowance b.rank (Transit.glass b d) (6 * (100 * (w z).C)) A J'
      (((w z).S.C.holes.card + 1 : ℝ) * (2 * C)) k η (ℓ.S false) ≤
        2 * (4 * (A + 1) * c.e)

open Flags RetainedTests ScheduleFields Frame Frame.Budget Amplitude
open JointInputs ChosenModes

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

/-- One event for all entries of the given list. The issue data may
be selected after the retained index, even though the prices and
the positive balance tolerances are already fixed. -/
theorem priced_rim_sequence {D H u t C : ℝ} (m n₀ C₀ : ℕ) (hm : 0 < m)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hu : 0 < u) (ht : 0 < t) (hC : 0 ≤ C) :
    ∃ (G : ℝ) (M₀ : ℕ),
      ∀ {v : Survey} {r : v.Schedule} {N d : ℕ} (P : RegionData r N d) (π : ℕ → Demand)
        {Z : Type} [Finite Z] (c : Z → WireCost) (j : Z → ℕ)
        (_ : ∀ z, (c z).demand = π (j z)) (_ : ∀ z, M₀ ≤ (c z).M)
        {B : Z → Type} [∀ z, Fintype (B z)]
        (I : ∀ z, B z → Type) [∀ z b, Finite (I z b)]
        (U J : Z → ℝ) (d₀ N₀ : Z → ℕ) (_ : ∀ z, 0 ≤ U z)
        {g : Calibration r} {A : g.Amplitudes} {keep : ℕ → ℕ → Prop} {s : ℕ → ℕ},
      Sequence A P.fields.ok keep s → Balanced P π A s →
      ∃ δ : Z → ℝ, (∀ z, 0 < δ z) ∧ ∀ᶠ i in atTop, ∀ z,
        let f := P.q.Z.fuel (s i)
        let η := dyadic (A.m (s i))
        (c z).Paid f η (δ z) ∧
        ∀ {n : ℕ} {R : B z → ℕ → Type} {p : Plan R n}
          {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (w : Family (I z) p ℓ σ),
          (∀ a, (w a).Issued f.k D H u t C m n₀ C₀) →
          (∀ a, (w a).S.C.holes.card ≤ N₀ z) →
          PricedRim w (c z) f.k η G (U z) (J z) C (d₀ z) := by
  obtain ⟨G, M₀, price⟩ := priced_issued m n₀ C₀ hm hD hH hu ht hC
  refine ⟨G, M₀, ?_⟩
  intro v r N d P π Z _ c j hc hM B _ I _ U J d₀ N₀ hU g A keep s hs hb
  obtain ⟨δ, hd, paid⟩ := WireCost.sequence P π c j hc hs hb
  have hk : Tendsto (fun i => (P.q.Z.fuel (s i)).k) atTop atTop := large P.g.frame hs.mono
  have hη : Tendsto (fun i => dyadic (A.m (s i))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs.small, Eventually.of_forall fun i => ?_⟩
    change 0 < dyadic (A.m (s i))
    unfold dyadic
    positivity
  refine ⟨δ, hd, eventually_all.mpr fun z => ?_⟩
  have loss := rim_issued (I z) (d₀ z) C₀ (N₀ z) (J z) (hU z) hu hC (c z).positive
  filter_upwards [paid, hk.eventually price, (hk.prodMk hη).eventually loss] with i hi hp hr
  refine ⟨hi z, ?_⟩
  intro n R p ℓ σ w issued holes
  have h a := hr a (w a) (issued a) (holes a)
  exact ⟨hp _ (hM z) w issued, fun a => (h a).1, fun a => (h a).2⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
