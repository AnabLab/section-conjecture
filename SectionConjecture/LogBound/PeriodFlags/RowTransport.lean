import SectionConjecture.LogBound.PeriodFlags.ChartFlag
import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Evaluation of the boundary row in two embedded fields

For #2719 and #2721. The level field and the scalar function field
have prescribed embeddings into one ambient field. The ordered chart
coordinates suffice to compare their dual derivations there.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence FieldDerivation
open PeriodBounds.MarkedSystems

variable {F K L : Type} [Field F] [Field K] [Field L]
  [CharZero F] [CharZero K] [CharZero L] {h : ℕ}

/-- A derivation into a larger field is determined by its chart readings. -/
theorem FlagData.restrict [Algebra K L] (S : FlagData K h) (D : Derivation ℚ L L)
    (d : Derivation ℚ K K)
    (hy : ∀ i, D (algebraMap K L (S.y i)) = algebraMap K L (d (S.y i))) (w : K) :
    D (algebraMap K L w) = algebraMap K L (d w) := by
  obtain ⟨a, ha, _⟩ := extend_derivation (E := L) algebraicIndependent_empty d 0
  rw [← ha]
  let Δ := (D - a).compAlgebraMap K
  apply sub_eq_zero.mp
  change Δ w = 0
  refine (Module.forall_dual_apply_eq_zero_iff K (Δ w)).mp fun ℓ => ?_
  let f : Derivation ℚ K K := ℓ.compDer Δ
  have hf : f = 0 := by
    rw [S.span f]
    apply Finset.sum_eq_zero
    intro i _
    have hz : f (S.y i) = 0 := by
      change ℓ (D (algebraMap K L (S.y i)) - a (algebraMap K L (S.y i))) = 0
      rw [hy, ha, sub_self, map_zero]
    rw [hz, zero_smul]
  change f w = 0
  rw [hf]
  rfl

/-- The two coordinate derivations extend to the same tangent vector. -/
theorem FlagData.joint_derivation [Algebra F L] [Algebra K L] (T : FlagData F h)
    (S : FlagData K h) (hy : ∀ i, algebraMap F L (T.y i) = algebraMap K L (S.y i))
    (j : Fin h) :
    ∃ D : Derivation ℚ L L,
      (∀ w, D (algebraMap F L w) = algebraMap F L (T.δ j w)) ∧
      (∀ w, D (algebraMap K L w) = algebraMap K L (S.δ j w)) := by
  obtain ⟨D, hD, _⟩ := extend_derivation (E := L) algebraicIndependent_empty (T.δ j) 0
  refine ⟨D, hD, S.restrict D (S.δ j) (fun i => ?_)⟩
  rw [← hy, hD, T.δ_y, S.δ_y]
  split <;> simp

open AlgebraicGeometry AGp

/-- Contracting a pulled back differential with a compatible derivation. -/
theorem contract_map {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    (d : Derivation ℚ K K) (D : Derivation ℚ L L)
    (hD : ∀ x, D (algebraMap K L x) = algebraMap K L (d x)) (w : Ω[K⁄k]) :
    (overBase k D).liftKaehlerDifferential (KaehlerDifferential.map k k K L w) =
      algebraMap K L ((overBase k d).liftKaehlerDifferential w) := by
  have hw : w ∈ Submodule.span K (Set.range (KaehlerDifferential.D k K)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, overBase_apply, overBase_apply, hD]
  | zero => simp only [map_zero]
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul a y _ hy =>
    rw [map_smul, LinearMap.map_smul_of_tower, hy, map_smul, smul_eq_mul, map_mul,
      Algebra.smul_def]

end SectionConjecture.LogBound.PeriodFlags
