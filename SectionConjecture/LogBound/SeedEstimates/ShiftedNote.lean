import SectionConjecture.LogBound.SeedEstimates.ReferenceNotes

/-!
# Reference columns from the actual issued sheets
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Schanuel Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Filter Matrix
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {S : Bottom} {M : MarkedChart S}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}

/-- It suffices to identify the arithmetic row at one sample on the
auxiliary section. The reference path can end at a different lift. -/
theorem Reads.of_shifted_sample (s : HyperbolicMarking P t) (B : MarkedBlock P b.n)
    (m : MarkedLine M s.p b) (main : M.G →* Equiv.Perm b.X) (τ : Equiv.Perm b.X)
    (rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B))
    (action : ∀ g, main g = τ⁻¹ * m.action g * τ)
    {y z : ℍ} {δ : M.F.A →+* ℂ} {row : Token b} (i : b.n) (u : B.gen.Name)
    (lands : s.loft.mark y ∈ P.landing) (g : M.G)
    (sample : M.F.push g (m.β z) = δ)
    (hit : (left b (main g))⁻¹ * row * left b (main g) = (left b τ)⁻¹ *
      (flick b false i (B.gen.note u (s.loft.mark z)))⁻¹ * left b τ) :
    Reads m main τ y δ row i (B.gen.note u (s.loft.mark y)) := by
  intro h hh
  have raw : M.F.push (g⁻¹ * h) (m.β y) = m.β z := by
    rw [MarkedSystems.Torsor.push_mul, hh, ← sample, ← MarkedSystems.Torsor.push_mul,
      inv_mul_cancel, MarkedSystems.Torsor.push_one]
  have read := Reads.of_sample s B m main τ rep action i u lands rfl hit (g⁻¹ * h) raw
  have shift : left b (τ * (main (g⁻¹ * h))⁻¹) =
      left b (τ * (main h)⁻¹) * left b (main g) := by
    rw [map_mul main, map_inv main, _root_.mul_inv_rev, inv_inv, ← mul_assoc, map_mul]
  rw [shift, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc,
    mul_inv_cancel_right, ← mul_assoc, ← mul_assoc] at read
  exact mul_right_cancel read

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
