import SectionConjecture.LogBound.Projection.Idempotents
import SectionConjecture.LogBound.Projection.RationalOrder

/-!
# Integral multiples of the coordinate idempotents, §11

All maps in the projection and recovery equations now belong to
the integral order. Only the fixed idempotents need fixed denominators.
The multiplier in the recovery equation may depend on the relation.
-/

open Module

namespace SectionConjecture.LogBound.Kummer

noncomputable section

variable {S B : Type} [Ring S] [Ring B] [Algebra ℚ B]

/-- Clearing denominators in `finite_idempotents`. -/
def HasCuts (S : Type) [Ring S] : Prop :=
  ∃ (n : ℕ) (f : Fin n → S) (N : Fin n → ℕ),
    (∀ i, 0 < N i ∧ f i ≠ 0 ∧ f i * f i = N i • f i) ∧
    ∀ x : S, x ≠ 0 → ∃ (i : Fin n) (u : S) (m : ℕ), 0 < m ∧ u * x * f i = m • f i

open OrderHull

theorem cuts_of_semisimple (τ : S →+* B) (hinj : Function.Injective τ)
    [IsSemisimpleRing (hull τ)] : HasCuts S := by
  obtain ⟨n, e, he, ht⟩ := finite_idempotents (hull τ)
  choose N hN f hf using fun i => clear τ (e i).property
  refine ⟨n, f, N, fun i => ⟨hN i, ?_, ?_⟩, fun x hx => ?_⟩
  · intro h
    have hz := hf i
    rw [h, map_zero, ← Nat.cast_smul_eq_nsmul ℚ] at hz
    exact (he i).1 (Subtype.ext ((smul_eq_zero.mp hz.symm).resolve_left
      (by exact_mod_cast (hN i).ne')))
  · have hi : (e i).val * (e i).val = (e i).val := congrArg Subtype.val (he i).2
    apply hinj
    rw [map_mul, map_nsmul, hf, smul_mul_assoc, mul_smul_comm, hi]
  · let z : hull τ := ⟨τ x, Algebra.subset_adjoin ⟨x, rfl⟩⟩
    have hz : z ≠ 0 := fun heq => hx ((map_eq_zero_iff τ hinj).mp (congrArg Subtype.val heq))
    obtain ⟨i, y, hy⟩ := ht z hz
    obtain ⟨m, hm, u, hu⟩ := clear τ y.property
    refine ⟨i, u, m, hm, hinj ?_⟩
    have hv : y.val * τ x * (e i).val = (e i).val := congrArg Subtype.val hy
    rw [map_mul, map_mul, map_nsmul, hu, hf, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, hv]

end
end SectionConjecture.LogBound.Kummer
