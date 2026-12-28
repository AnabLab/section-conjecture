import SectionConjecture.LogBound.MarkedCharts.NamedSails
import SectionConjecture.LogBound.SeedEstimates.NominatedJet

/-!
# Reading a jet matrix in the character frames

For #2720, trmark 7–31. The relative matrix in the primal labels is
the transpose of the action on the raw columns. The Tate scalar is
the same on both sides. Compare the two on a single marked tuple,
prior to adding the real and imaginary copies.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan

open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open OAI.NumberTheory.Transcendence PeriodBounds DigitWindows Groups Matrix
open scoped Alphabet
open MarkedWires Centres Centres.Restriction

namespace ProbeProducts

variable {I : Type} [Fintype I] [DecidableEq I] (K : Region)

/-- In the original order of the columns the only change of convention
between primal and character matrices is transposition. -/
theorem relative_band_iff (u v : AddAut (Columns I K)) (c : (Word K)ˣ) (M : GL I ℤ_[2]) :
    u.symm.trans v = bandMatrix K c M ↔
      ∀ i j, ((primalFrame K u)⁻¹ * primalFrame K v).val i j =
        c.val * PadicInt.toZModPow K.len (M.val j i) := by
  have entry (i j : I) :
      bandMatrix K c M (Pi.single i 1) j = c.val * PadicInt.toZModPow K.len (M.val j i) := by
    rw [bandMatrix_apply, Pi.smul_apply, smul_eq_mul, opP_eq, op_apply, Matrix.mulVec_single_one]
    rfl
  constructor
  · intro he i j
    rw [relative_entry, he, entry]
  · intro he
    let w := u.trans (bandMatrix K c M)
    have hw : u.symm.trans w = bandMatrix K c M := by
      ext x : 1
      simp only [w, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    have same : (primalFrame K u)⁻¹ * primalFrame K v = (primalFrame K u)⁻¹ * primalFrame K w := by
      apply Units.ext
      ext i j
      rw [he, relative_entry, hw, entry]
    have h := congrArg (frameLabels K) (mul_left_cancel same)
    rw [frameLabels_primal, frameLabels_primal] at h
    rw [h, hw]

end ProbeProducts

namespace Centres.MarkedFibre

open ProbeProducts NominatedFrames
attribute [local instance] group
variable {Z : Systems} {K : Region} {h d : ℕ} {D : Ingress Z K h d}
    {Ω : Type} (m : MarkedFibre D Ω) (ω : Ω)

/-- The normalized jet formula reads the actual marked fibre when its
primal transition is the prescribed twisted transpose. -/
theorem actual_of_primal (M : GL Z.moving.α ℤ_[2])
    (eq : ∀ i j, ((primalFrame K m.base.moving)⁻¹ * primalFrame K (m.mark ω).moving).val i j =
      (m.base.torus.ratio (m.mark ω).torus).val ^ m.S.D *
        PadicInt.toZModPow K.len (M.val j i)) :
    m.actual ω = view (S := m.S) (Y := m.Y) (y := m.y) m.dup D
      ⟨AddEquiv.refl _, m.base.path, m.base.torus⟩
      ⟨bandMatrix K (m.base.torus.ratio (m.mark ω).torus ^ m.S.D) M,
        (m.mark ω).path, (m.mark ω).torus⟩ := by
  apply view_relative m.dup D m.base (m.mark ω)
  exact (relative_band_iff K _ _ _ M).mpr eq

end Centres.MarkedFibre
end SectionConjecture.LogBound.JointPlan
