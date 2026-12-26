import SectionConjecture.LogBound.KummerPanel.IterateRoot
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# An injective complex realization of a marked base

The coefficient field must have its given embedding. Embed the
countable fraction field over the coefficient field into ℂ.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Cardinal

attribute [local instance] hall_smooth

theorem hall_point (H : Hall) : ∃ x : H.Pt, Function.Injective x.toRingHom := by
  have := MarkedCharts.countable_of_finiteType H.A
  have := MarkedCharts.countable_of_finiteType H.E
  let L := FractionRing H.A
  have : Countable L := (IsLocalization.mk'_surjective (nonZeroDivisors H.A)).countable
  -- Use the cardinal argument of TorsorFibers over H.E.
  have h : ℵ₀ < #ℂ := mk_complex.symm ▸ aleph0_lt_continuum
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis H.E L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis H.E ℂ
  have hL : Nonempty (L →ₐ[H.E] ℂ) := by
    apply Fields.algHom_trdeg
    rw [lift_id, lift_id, ← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 h]
    exact (mk_subtype_le _).trans (mk_le_aleph0.trans h.le)
  obtain ⟨σ⟩ := hL
  let j := σ.comp (IsScalarTower.toAlgHom H.E H.A L)
  exact ⟨⟨j.toRingHom, j.commutes⟩, σ.injective.comp (IsFractionRing.injective H.A L)⟩

theorem port_rv {H : Hall} (x : H.Pt) : (H.port x).rv = x.toRingHom := by
  change (Sp.pt x.toRingHom).toRingHom = _
  rw [Sp.toRingHom_pt]

end SectionConjecture.LogBound.KummerPanel
