import SectionConjecture.LogBound.MarkedCharts.Simultaneous
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# A common geometric point between the centre and the punctured disk

Trmark 190–207 and 397–425. At zero use only series regular there.
At the nonzero argument use the series converging at that argument.
A geometric point of the full series ring allows a path from each of
these points to meet the other, even when different functions are
regular at the two ends.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open MarkedSystems EtalePathAction VolumeComparison Puiseux Arith

variable {J : Type} [Fintype J]

open Cardinal in
private theorem embed {K F : Type} [Field K] [Field F] [Countable K]
    [Algebra K F] [Algebra K ℂ] (hcard : #F ≤ 𝔠) : Nonempty (F →ₐ[K] ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K F
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K ℂ
  apply Fields.algHom_trdeg
  have h : ℵ₀ < #ℂ := mk_complex.symm ▸ aleph0_lt_continuum
  rw [lift_id, lift_id, ← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg,
    ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 h]
  exact (mk_subtype_le _).trans (hcard.trans_eq mk_complex.symm)

open Cardinal in
/-- One choice for all vertices and all levels on this parameter set. -/
theorem generic_root (J : Type) [Fintype J] (ξ : qbar →+* ℂ) :
    ∃ α : Puiseux J qbar →+* ℂ, Function.Injective α ∧
      ∀ x, α (HahnSeries.C x) = ξ x := by
  have := CompositeHeights.coreDomain J qbar
  let F := FractionRing (Puiseux J qbar)
  have hcard : #F ≤ 𝔠 := by
    rw [show F = FractionRing (Puiseux J qbar) from rfl, mk_fractionRing]
    refine (mk_le_of_injective (f := fun f : Puiseux J qbar => f.coeff)
      (fun a b h => HahnSeries.ext h)).trans ?_
    rw [mk_arrow, lift_id, lift_id]
    exact (power_le_power_right ((mk_subtype_le _).trans_eq mk_complex)).trans
      ((power_le_power_left continuum_ne_zero mk_le_aleph0).trans_eq continuum_power_aleph0)
  let : Algebra qbar ℂ := ξ.toAlgebra
  let : Algebra qbar F :=
    ((algebraMap (Puiseux J qbar) F).comp HahnSeries.C).toAlgebra
  have : Countable qbar := Set.countable_univ_iff.mp
    ((Algebraic.countable ℚ qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨f⟩ := embed (K := qbar) hcard
  exact ⟨f.toRingHom.comp (algebraMap _ F),
    f.injective.comp (IsFractionRing.injective _ F), fun x => f.commutes x⟩

variable {v : Option Nat.Primes} (ω : qbar →+* completedAt v)
    (τ : completedAt v →+* ℂ) (z : J → completedAt v)

/-- The choice precedes the projection to any of the room or frame
algebras. The common geometric point evaluates every root monomial
at a nonzero value. -/
theorem through_root :
    ∃ α : Puiseux J qbar →+* ℂ, Function.Injective α ∧
      (∀ x, α (HahnSeries.C x) = τ (ω x)) ∧
      Nonempty (Line (τ.comp (evalRingHom ω (0 : J → completedAt v)))
        (α.comp (absoluteRing ω (0 : J → completedAt v)).subtype)) ∧
      Nonempty (Line (α.comp (absoluteRing ω z).subtype) (τ.comp (evalRingHom ω z))) := by
  obtain ⟨α, hα, hc⟩ := generic_root J (τ.comp ω)
  have := CompositeHeights.coreDomain J qbar
  exact ⟨α, hα, hc, EtSite.path_nonempty .., EtSite.path_nonempty ..⟩

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
