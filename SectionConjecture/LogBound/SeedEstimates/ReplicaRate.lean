import SectionConjecture.LogBound.SeedEstimates.ArchSlice
import SectionConjecture.LogBound.MovingGates.ArchTransfer

/-!
# One rating across the replica schedule

The family of wires and the height are fixed here. A finite upper
bound on the tariffs suffices for the modulus, independently of the
small-cost requirement in calibration.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter Puiseux MarkedCharts MovingGates
open scoped Grid Alphabet Matrix.Norms.L2Operator

variable {k η : ℝ} {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (r : Family ι p ℓ σ) (g : ∀ z, (r z).Slice) (a : ThermalData k)

/-- Exactly the gates of one replica, keeping the register dependent
on the band. The predicate precedes depth and accuracy. -/
inductive Letter (k η : ℝ) (n : ℕ) : ∀ X : Reg ℕ, Fleet Bool ℂ X → Prop
  | wire (z : B × Fin N) : Letter k η n _ (fleet r g k η n z)

private theorem tariff (hk : 1 < k) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ z, (r z).tariff ≤ G * k := by
  obtain ⟨G,hG⟩ := (Set.finite_range (fun z => (r z).tariff / k)).bddAbove
  refine ⟨max G 0, le_max_right .., fun z => ?_⟩
  exact (div_le_iff₀ (zero_lt_one.trans hk)).mp
    ((hG (Set.mem_range_self z)).trans (le_max_left ..))

theorem uniform_rate (hk : 1 < k) (he : 0 < η) (room : ∀ z, (r z).Room) :
    ArchTransfer.UniformRate a.c.pod (RingHom.id ℂ) ℓ (signal k) (Letter r g k η) := by
  obtain ⟨G,hG,pay⟩ := tariff r hk
  refine ⟨Wire.charge G η / √2, by unfold Wire.charge; positivity, ?_⟩
  intro n X h hh
  cases hh with
  | wire z =>
    have rates := (signal_at r g a z ((r z).wet_of_room (room z))
      ((r z).rates_of_room a (room z) hk he hG (pay z))).rates n
    filter_upwards [rates] with i hi θ
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact (hi θ).1

variable [OriginalSpaceLaws]

/-- Reduce the moving modulus to comparison of paired script evaluations. -/
theorem of_paired (hk : 1 < k) (he : 0 < η) (room : ∀ z, (r z).Room)
    (pairs : ArchTransfer.PairedBound a.c.pod (RingHom.id ℂ) ℓ (signal k) (Letter r g k η)) :
    GateModulus a.c ℓ (RingHom.id ℂ) (fleet r g k η) := by
  refine ⟨Letter r g k η, fun n z => .wire z, fun D ε hε => ?_⟩
  exact ArchTransfer.uniform_reverb (signal_pos hk) pairs (uniform_rate r g a hk he room) D hε

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
