import SectionConjecture.LogBound.MovingGates.CrossEstimate
import SectionConjecture.LogBound.SeedEstimates.ReplicaPair

/-!
# The angular modulus from a finite matrix estimate

Use the same bound on recipe depth for both projections of a script.
The exponent is fixed before either requested accuracy. The tolerance
then works for all replicas.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds CompositeHeights
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter Puiseux MarkedCharts MovingGates ArchTransfer
open scoped Grid Alphabet Matrix.Norms.L2Operator

variable {k η : ℝ} {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (r : Family ι p ℓ σ) (g : ∀ z, (r z).Slice) (a : ThermalData k)

/-- Relative estimates with a tolerance chosen before the replica. -/
theorem paired_bound (hk : 1 < k) (he : 0 < η) (room : ∀ z, (r z).Room) :
    PairedBound a.c.pod (RingHom.id ℂ) ℓ (signal k) (Letter r g k η) := by
  obtain ⟨l,H,hH,close⟩ := paired_schedule r g a hk he room
  intro m
  let t := l + m
  refine ⟨2 * costAt H t, by unfold costAt; positivity, ?_⟩
  intro ρ M hρ _
  have hs : 0 < ρ / 2^t := by positivity
  obtain ⟨δ,hδ,step⟩ := close _ hs (accuracyAt H t M)
  refine ⟨δ,hδ,fun n X s depth hs' u v near => ?_⟩
  filter_upwards [step n X s hs' u v near] with i hi
  obtain ⟨hD,U,hU,hu,hv⟩ := hi
  have h : Splice _ t U := hU.mono (Nat.add_le_add_left depth l)
  have result := ArchTransfer.cross hH hD ρ M hρ h
  dsimp only at result
  rw [hu,hv, ← mul_div_assoc, ← mul_div_assoc, neg_mul] at result
  exact result

/-- One angular modulus for every replica of the actual archimedean slice. -/
theorem modulus [OriginalSpaceLaws] [Arena.Facts] (η : ℝ) :
    ModulusGoal r g a η := by
  intro hk he room
  exact of_paired r g a hk he room (paired_bound r g a hk he room)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
