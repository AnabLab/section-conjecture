import Mathlib.Topology.Algebra.Valued.NormedValued
import OAI.Analysis.Nonarchimedean.FieldExtensions
import SectionConjecture.Standard.ValuationInterpolation

/-!
# Continuous prolongation from uniqueness on a dense set

For the change of constants on a skeleton in §4, `lem:stable-edge-root`,
of *The p-adic section conjecture* (6 October 2026). Realize each nontrivial
valuation in an algebraically closed normed field. Uniqueness on a dense
set then supplies the Galois invariance needed for interpolation.
-/

namespace SectionConjecture.Standard.ValuationInterpolation

open scoped NNReal
open OAI.Analysis.Nonarchimedean

variable {K T : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]

/-- Prolong a nontrivial real-valued valuation to an algebraic extension
without changing its normalization. -/
theorem exists_prolongation [Algebra.IsAlgebraic K L] (v : Valuation K ℝ≥0)
    (hn : ∃ x, 1 < v x) :
    ∃ w : Valuation L ℝ≥0, ∀ a, w (algebraMap K L a) = v a := by
  obtain ⟨H, _, _, f, hf, -⟩ := exists_normedField_of_valuation v
  let : NontriviallyNormedField H :=
    { (inferInstance : NormedField H) with
      non_trivial := by
        obtain ⟨x, hx⟩ := hn
        exact ⟨f x, by rw [hf]; exact_mod_cast hx⟩ }
  obtain ⟨M, _, _, _, -, _, -⟩ := exists_sphericallyComplete_isAlgClosed H
  let : Algebra K M := ((algebraMap H M).comp f).toAlgebra
  let j : L →ₐ[K] M := IsAlgClosed.lift
  refine ⟨(NormedField.valuation (K := M)).comap j.toRingHom, fun a ↦ ?_⟩
  change ‖j (algebraMap K L a)‖₊ = v a
  apply NNReal.eq
  rw [j.commutes]
  change ‖algebraMap H M (f a)‖ = (v a : ℝ)
  rw [norm_algebraMap', hf]

/-- A continuous family of valuations lifts continuously to a Galois
extension if prolongation is unique on a dense set of nontrivial members. -/
theorem exists_continuous_prolongation [IsGalois K L] [TopologicalSpace T]
    (v : T → Valuation K ℝ≥0) (hv : ∀ a, Continuous fun t ↦ v t a)
    {S : Set T} (hs : Dense S) (hn : ∀ t ∈ S, ∃ x, 1 < v t x)
    (hu : ∀ t ∈ S, ∀ w w' : Valuation L ℝ≥0,
      (∀ a, w (algebraMap K L a) = v t a) →
      (∀ a, w' (algebraMap K L a) = v t a) → w = w') :
    ∃ w : T → Valuation L ℝ≥0, (∀ t, InvariantLift (v t) (w t)) ∧
      (∀ x, Continuous fun t ↦ w t x) ∧
      (Function.Injective v → Function.Injective w) := by
  apply exists_continuous_invariantLift hv L hs
  intro t ht
  obtain ⟨w, hw⟩ := exists_prolongation L (v t) (hn t ht)
  refine ⟨w, hw, fun σ x ↦ ?_⟩
  have he : w.comap σ.toRingEquiv.toRingHom = w := by
    apply hu t ht _ _ _ hw
    intro a
    change w (σ (algebraMap K L a)) = _
    rw [σ.commutes, hw]
  exact DFunLike.congr_fun he x

end SectionConjecture.Standard.ValuationInterpolation
