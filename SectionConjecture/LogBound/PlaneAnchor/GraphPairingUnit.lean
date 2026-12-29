import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Systems
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Admissibility

import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Glow

import OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodBase.Bases
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Operations

/-!
# Normalizing the weight-one period pairing

This file proves C2.8 of the curve construction for issue #2721, as specified in issue #3164.
A horizontal polarized system has uniformly bounded Hodge indices. Phasing its polarization
by the inverse of `Complex.I` replaces the Tate period by `2 * Real.pi`, while the algebraic
pairing matrix remains unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Regular

open AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.NumberTheory.Transcendence.MumfordTate.Spec

/-- Pass to the phase and algebraic unit used by the weight-one coefficient. -/
theorem graph_pairing_unit {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    (P : Panel 2 H n) (hp : P.toHodgeSystem.Horizontal)
    (B : Matrix n n ℂ) (J : Matrix n n H.A)
    (glow : P.toHodgeSystem.Glow 1 B)
    (cmp : ∀ s, (P.P s).valᵀ * B * (P.P s).val = tatePeriod • J.map (H.eval s)) :
    ∃ (b : Pairing n) (j : GL n H.A) (c : ℂˣ),
      P.toHodgeSystem.Polar 1 b ∧ j.val = J ∧
      b.Qᵀ = ((-1 : ℂ) ^ (1 : ℤ)) • b.Q ∧
      c.val = 2 * (Real.pi : ℂ) ∧
      ∀ s : H.Mark, (P.P s).valᵀ * b.Q * (P.P s).val =
        c.val • j.val.map (H.eval s) := by
  have : GeometricPeriods.Tin := GeometricPeriods.Tin.of_prerequisites
  have hJ : IsUnit J := by
    apply GeometricPeriods.Tin.matrix_unit (H := H) none
    intro s
    have hu : IsUnit (tatePeriod • J.map (H.eval s)) := by
      rw [← cmp s]
      exact (((Matrix.isUnit_transpose _).mpr (P.P s).isUnit).mul glow.isUnit).mul
        (P.P s).isUnit
    exact (isUnit_smul_iff tatePeriodUnit _).mp hu
  obtain ⟨l, hl⟩ := (P.fiber H.zero).opposed.topF
  obtain ⟨u, hu⟩ := (P.fiber H.zero).opposed.botF
  let L : ℕ := l.natAbs + u.natAbs
  have hlo : ∀ s, (P.fiber s).F (-(L : ℤ)) = ⊤ := by
    intro s
    have he : (P.fiber H.zero).F (-(L : ℤ)) = ⊤ := by
      apply top_unique
      exact hl.ge.trans ((P.fiber H.zero).opposed.antiF (by
        dsimp [L]
        omega))
    apply Submodule.eq_top_of_finrank_eq
    rw [hp.rank_F s H.zero, he, finrank_top]
  have hhi : ∀ s, (P.fiber s).F ((L : ℤ) + 1) = ⊥ := by
    intro s
    have he : (P.fiber H.zero).F ((L : ℤ) + 1) = ⊥ := by
      apply bot_unique
      exact ((P.fiber H.zero).opposed.antiF (by
        dsimp [L]
        omega)).trans hu.le
    apply Submodule.finrank_eq_zero.mp
    rw [hp.rank_F s H.zero, he, finrank_bot]
  obtain ⟨b, _, hb, hpolar⟩ := glow.exists_polar L hlo hhi
  refine ⟨b, hJ.unit, Units.mk0 (2 * (Real.pi : ℂ)) ?_, hpolar, hJ.unit_spec, ?_,
    rfl, ?_⟩
  · exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  · rw [hb, transpose_smul, glow.symmetry, smul_smul, smul_smul, mul_comm]
  · intro s
    change (P.P s).valᵀ * b.Q * (P.P s).val =
      (2 * (Real.pi : ℂ)) • hJ.unit.val.map (H.eval s)
    rw [hJ.unit_spec, hb, mul_smul_comm, smul_mul_assoc, cmp s, smul_smul]
    congr 1
    simp [tatePeriod, Complex.inv_I]
    ring_nf
    simp [Complex.I_sq]

end SectionConjecture.LogBound.PlaneAnchor.Regular
