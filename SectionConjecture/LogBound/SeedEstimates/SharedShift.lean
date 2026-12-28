import SectionConjecture.LogBound.SeedEstimates.PlacedGrade

/-!
# A single change of marking on a digit band

The relative markings determine all the reduced corrections from one
label. Keep an integral representative, since the circuit acts on the
same band as the original markings (trmark 187–220).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Matrix HodgeState Schanuel Circuit
open scoped Grid Alphabet

/-- On a fixed band, one output correction compares the two families of
moving targets. Each original marking can still depend on the label. -/
theorem shared_shift {I L : Type} [DecidableEq I] [Fintype I] (K : Region)
    (x z : L → Smooth I)
    (agree : ∀ i j, reduceP K ((x i).moveZ * (x j).moveZ⁻¹) =
      reduceP K ((z i).moveZ * (z j).moveZ⁻¹)) :
    ∃ g : GL I ℤ_[2], ∀ i,
      reduceP K g = reduceP K ((z i).moveZ⁻¹ * (x i).moveZ) ∧
      ∀ {A : Arena} (w : A (DigitWindows.CTag I K)),
        Schanuel.Circuit.run (renameP K (x i).moveZ⁻¹).toEquiv w =
          Schanuel.Circuit.run (renameP K g⁻¹).toEquiv
            (Schanuel.Circuit.run (renameP K (z i).moveZ⁻¹).toEquiv w) := by
  rcases isEmpty_or_nonempty L with empty | inhabited
  · exact ⟨1, fun i => (empty.false i).elim⟩
  let j := Classical.choice inhabited
  let g : GL I ℤ_[2] := (z j).moveZ⁻¹ * (x j).moveZ
  refine ⟨g, fun i => ?_⟩
  have same : reduceP K g = reduceP K ((z i).moveZ⁻¹ * (x i).moveZ) := by
    have h := agree i j
    rw [map_mul, map_inv, map_mul, map_inv] at h
    have eq := congrArg (fun t => (reduceP K (z i).moveZ)⁻¹ * t * reduceP K (x j).moveZ) h.symm
    simpa only [g, map_mul, map_inv, ← mul_assoc, inv_mul_cancel_right,
      inv_mul_cancel, one_mul] using eq
  refine ⟨same, ?_⟩
  intro A w
  rw [← Schanuel.Circuit.run_seq]
  let ρ : GL I ℤ_[2] →* Equiv.Perm (DigitWindows.CTag I K) :=
    (DigitWindows.ccontra _).comp (reduceP K)
  have hg : ρ g = ρ ((z i).moveZ⁻¹ * (x i).moveZ) :=
    congrArg (DigitWindows.ccontra _) same
  have act : ρ (x i).moveZ⁻¹ = ρ g⁻¹ * ρ (z i).moveZ⁻¹ := by
    rw [map_inv ρ g, hg, ← map_inv, ← map_mul, _root_.mul_inv_rev, inv_inv,
      mul_inv_cancel_right]
  exact congrArg (fun p : Equiv.Perm (DigitWindows.CTag I K) => Schanuel.Circuit.run p w) act

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
