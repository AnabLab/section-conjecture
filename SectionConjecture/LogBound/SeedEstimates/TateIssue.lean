import SectionConjecture.LogBound.SeedEstimates.ScalarDemands
import SectionConjecture.LogBound.SeedEstimates.PathPrograms

/-!
# The scalar program on a reserved block list

Trchoice 348–425. First seat the actual sources. The pattern, the
pool and its field, the exponent and the particular marking of each
path may vary afterwards. The mesh and the bill persist when an
issued entry is read at a new embedding.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter Topology
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates Schanuel.MovingFlags HodgeState Transport.PeriodCalibration
open CircleSeed Construction PassiveWindows ProductDisks PriceBounds TorusLevels
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds



namespace TourFormats.ScalarBills

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d b hδ hB L} (p : ScalarBills R s)

open Grid DigitWindows BoundaryCosts.Physical

/-- The scalar counterpart of `SourceRecipe.issue`, including the
universal reading at a later archimedean embedding. -/
theorem issue (z : s.Z) {k : ℝ} (hk : 1 ≤ k)
    {K : (s.page z).J → Region} (len : ∀ i, ((K i).len : ℝ) ≤ L * Real.log k)
    {C : s.B z → ℕ → Type} (empty : ∀ x, Nonempty (C x 0))
    (blocks : ∀ i, SamplePages.Block (s.ι z) C ((s.page z).W i) (K i)) :
    ∃ plan : Plan C R.count,
      ∀ {Y : Type} [AddCommGroup Y] [PeriodBounds.Alphabet Y]
        (pattern : Pattern (∀ i, panel ((s.page z).W i) (K i)) Y)
        (q : Probe Y) (t η : ℝ)
        {E : Type} [Field E] [NumberField E] (ℓ : PrescribedBranch E)
        (φ : E →+* qbar) (σ : qbar →+* ℂ)
        (P : Pool) (o : Extras) (d₀ : ℕ)
        (paths : ∀ j, CuspPath.Family P o d₀ (band (s.ι z) plan j)),
      let m := SamplePages.sample blocks pattern
      let u := Program.ofPaths k η plan m q t (s.temp z) _
        (p.bill z) ℓ φ σ P o d₀ (fun j => CuspPath.paths (paths j))
      Ready k u.m u.p ∧ u.prep.recipe = (p.bill z).invoice.recipe ∧
      width (u.Y × u.prep.W) ≤ (p.bill z).invoice.budget * Real.log k ∧
      ∀ σ' : qbar →+* ℂ,
        let v : Program k η R.J _ := { u with σ := σ' }
        v.mesh = tateMesh paths ∧
        ∀ (l : s.Z → ℕ) (H : s.Z → ℝ) (M : s.Z → ℕ),
          v.budget.wireCost (T := v.temp) le_rfl (l z) (H z) (M z) = p.cost l H M z := by
  obtain ⟨plan, all⟩ := p.seats z k hk len empty blocks
  refine ⟨plan, ?_⟩
  intro Y _ _ pattern q t η E _ _ ℓ φ σ P o d₀ paths m u
  have ready : Ready k u.m u.p := (all pattern).1
  obtain ⟨recipe, bound⟩ := (p.bill z).issued.sign _ _ _ ready
  exact ⟨ready, recipe, bound, fun _ => ⟨rfl, fun _ _ _ => rfl⟩⟩

end TourFormats.ScalarBills
end
end SectionConjecture.LogBound.SeedEstimates
