import TauCeti.RingTheory.Smooth.Regular
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Local parameters and coordinate expressions

The numerators of a minimal set of generators of the maximal ideal
at a regular point give a list of length at most the global dimension.
Every function vanishing at the point is a combination of this list
after multiplication by one element outside the prime.
-/

open IsLocalRing

namespace SectionConjecture.AV.Subvariety

noncomputable section

variable {R : Type} [CommRing R]

/-- Local parameters chosen in the original ring. -/
theorem parameters (p : Ideal R) [p.IsPrime] [IsRegularRing R] :
    ∃ d : ℕ, (d : WithBot ℕ∞) ≤ ringKrullDim R ∧ ∃ b : Fin d → R,
      (∀ j, b j ∈ p) ∧ ∀ x ∈ p, ∃ t ∉ p, ∃ w : Fin d → R, ∑ j, w j * b j = t * x := by
  classical
  let S := Localization.AtPrime p
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (p := maximalIdeal S) (maximalIdeal S).fg_of_isNoetherianRing
  let u (i : Fin s.card) : S := s.equivFin.symm i
  have hu : Set.range u = ↑s := by
    ext z
    exact ⟨by rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).property,
      fun h => ⟨s.equivFin ⟨z, h⟩, by simp [u]⟩⟩
  have hd : (s.card : WithBot ℕ∞) ≤ ringKrullDim R := by
    rw [hs, IsRegularLocalRing.spanFinrank_maximalIdeal,
      IsLocalization.AtPrime.ringKrullDim_eq_height p S]
    exact Ideal.height_le_ringKrullDim_of_isPrime
  choose a ha using fun j => IsLocalization.surj p.primeCompl (u j)
  let b (j) := (a j).1
  refine ⟨s.card, hd, b, fun j => ?_, fun x hx => ?_⟩
  · apply (IsLocalization.AtPrime.to_map_mem_maximal_iff S p _).mp
    have hm : u j ∈ maximalIdeal S := by
      rw [← hspan, ← hu]
      exact Ideal.subset_span (Set.mem_range_self _)
    rw [show b j = (a j).1 from rfl, ← ha j]
    exact Ideal.mul_mem_right _ _ hm
  · let J := Ideal.span (Set.range b)
    have he : maximalIdeal S ≤ J.map (algebraMap R S) := by
      rw [← hspan, ← hu]
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S (a j).2)).mp
      rw [mul_comm, ha]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self j))
    have h := he ((IsLocalization.AtPrime.to_map_mem_maximal_iff S p x).mpr hx)
    obtain ⟨t, ht, htx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      p.primeCompl S J x).mp h
    exact ⟨t, ht, Ideal.mem_span_range_iff_exists_fun.mp htx⟩

end
end SectionConjecture.AV.Subvariety
