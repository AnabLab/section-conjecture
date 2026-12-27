import SectionConjecture.LogBound.SeedEstimates.ReferenceNotes

/-!
# One auxiliary row comparison for the reference and the moving visits

Trcal 207–246. The arithmetic marking stays fixed. Neither computation
needs a preferred lift of an auxiliary stop to the half-plane.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Matrix

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} {u : Letters w} {wet : w.Wet} {x : Circle} {τ : Equiv.Perm b.X}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}
    {pos : b.n ↪ Fin w.r.n}

/-- At the indicated stop compare the same row in any chosen lift of
the auxiliary point. The change is determined by the arithmetic sheet. -/
def TipReadings (u : Letters w) (wet : w.Wet) (x : Circle)
    (s : HyperbolicMarking P t) (B : MarkedBlock P b.n) (m : MarkedLine w.M s.p b)
    (τ : Equiv.Perm b.X) (pos : b.n ↪ Fin w.r.n) (name : b.n → B.gen.Name) : Prop :=
  ∀ i z, s.loft.mark z ∈ P.landing →
    Reads m u.main τ z (lift wet x 1 (pos i).succ) (u.row (pos i).succ) i
      (B.gen.note (name i) (s.loft.mark z))

/-- The original literal samples supply these readings. -/
theorem Samples.tips (s : HyperbolicMarking P t) (B : MarkedBlock P b.n)
    (m : MarkedLine w.M s.p b) (name : b.n → B.gen.Name)
    (rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B))
    (action : ∀ g, u.main g = τ⁻¹ * m.action g * τ)
    (samples : u.Samples wet x m τ pos (fun i z => B.gen.note (name i) (s.loft.mark z))) :
    u.TipReadings wet x s B m τ pos name := by
  intro i y lands
  obtain ⟨z, hz, hit⟩ := samples i
  exact Reads.of_sample s B m u.main τ rep action i (name i) lands hz hit

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
