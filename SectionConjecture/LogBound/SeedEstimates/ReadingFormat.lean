import SectionConjecture.LogBound.BoundaryCosts.PairedSlices
import SectionConjecture.LogBound.PriceChange.ResetEntry

/-!
# Carry the paired reading to the address format

Trmark 155–220 and trchoice 348–425. The format equality allows the original
reading at one mark to be used in the family indexed by the address.
-/
set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet
open Grid

local instance readingFormatSky : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
  {k η J ε G : ℝ} {M : ℕ}

variable [OriginalSpaceLaws] [Arena.Facts] {e : ℝ}
  {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  (a : ThermalSamples.Sample k U τ T) [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]

/-- The bundle, actual chart maps and moving comparison survive
transport from the occurrence format to the declared address format. -/
theorem Paired.at_format {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    (p : Paired a ι I w η J ε e G M)
    {B' : Type} [Fintype B'] {ι' : B' → Type} [∀ z, Finite (ι' z)]
    (blocks : B = B') (columns : HEq ι ι')
    {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    (pt : a.c.fuel.A X) (f : X ≃+ p.moving.Y) (g : X' ≃+ p.scalar.Y)
    (mw : p.moving.temp.width ≤ ScaleCap.width)
    (sw : p.scalar.temp.width ≤ ScaleCap.width)
    {r : ℝ} (pin : dist (p.y 0) (run f.toEquiv pt) ≤ r) :
    ∃ q : Paired a ι' I w η J ε e G M,
      HEq q p ∧
      entryPrograms q.moving q.scalar = entryPrograms p.moving p.scalar ∧
      ∃ (f' : X ≃+ q.moving.Y) (g' : X' ≃+ q.scalar.Y),
        HEq f' f ∧ HEq g' g ∧
        q.moving.temp.width ≤ ScaleCap.width ∧ q.scalar.temp.width ≤ ScaleCap.width ∧
        dist (q.y 0) (run f'.toEquiv pt) ≤ r := by
  let src : Fintype B := inferInstance
  let tgt : Fintype B' := inferInstance
  subst B'
  have same : src = tgt := Subsingleton.elim _ _
  unfold src tgt at same
  cases same
  obtain rfl := eq_of_heq columns
  exact ⟨p, HEq.rfl, rfl, f, g, HEq.rfl, HEq.rfl, mw, sw, pin⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
