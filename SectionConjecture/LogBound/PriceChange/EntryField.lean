import SectionConjecture.LogBound.PriceChange.ResetEntry

/-!
# Using the original field of the collected occurrences

Trchoice 6–28. Pull the two program tests and wire inputs through the
occurrence identification before requiring any chart or cast data.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open VolumeComparison Puiseux Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter
open FullRows LeafPlacement LeafGates
open scoped Grid Alphabet Classical

local instance entryFieldSky : InterpolationSystem := recovery.sky

variable {F : Type} [Field F]

namespace MarkedArray

local instance entryFieldRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry) (i : Request h d × Test)


open Plant.Readings (count)

/-- The occurrence order and both actual programs suffice to use the
field of the original bank for the cast. -/
theorem field_of_programs {A : Type} (programs : A → EntryPrograms k J α)
    (φ : F →+* qbar) (hov : ∀ j, (programs j).Over φ) (index : Fin (count Γ m i) → A)
    (agree : ∀ j, entryPrograms (v.pairAt i j).moving (v.pairAt i j).scalar =
      programs (index j)) : v.FieldCover i φ := by
  have h (j) : (entryPrograms (v.pairAt i j).moving (v.pairAt i j).scalar).Over φ :=
    (agree j).symm ▸ hov (index j)
  constructor
  · intro x hx
    obtain ⟨j, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_union.mp hx).elim (fun h₁ => (h j).1 h₁) (fun h₁ => (h j).2.1 h₁)
  · exact fun j => (h j).2.2

end MarkedArray
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
