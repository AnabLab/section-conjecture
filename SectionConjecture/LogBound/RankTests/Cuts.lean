import SectionConjecture.LogBound.Active.Restrictions

/-!
# Counting the active levels of a jet equation

Lemma 17.1. A constraint is charged only at the levels
1 through R. Cutoffs for the two tapes may be different, and
neither tape need be concentrated in positive degrees.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankTests

noncomputable section

open FlagInterpolation Module Finset

variable {K D : Type} [Field K] {R n m : ℕ}
variable {F G : Tape K D}

/-- The sum over the affected steps, retaining all dimensions
outside the jet range in both heights. -/
theorem difference (hF : Fits n F) (hG : Fits m G)
    (off : ∀ i : ℤ, i ≤ 0 ∨ (R : ℤ) < i → finrank K (F i) = finrank K (G i)) :
    ht F - ht G = ∑ i : Fin R,
      ((finrank K (F (i.val + 1)) : ℤ) - finrank K (G (i.val + 1))) := by
  let N := n + m + R
  let loss (i : ℤ) := (finrank K (F (i + 1)) : ℤ) - finrank K (G (i + 1))
  rw [(hF.mono (show n ≤ N by unfold N; omega)).ht_cuts,
      (hG.mono (show m ≤ N by unfold N; omega)).ht_cuts,
      add_sub_add_left_eq_sub, ← sum_sub_distrib]
  change ∑ i ∈ Ico (-(N:ℤ)) (N+1), loss i = _
  have hs : Ico 0 (R : ℤ) ⊆ Ico (-(N:ℤ)) (N+1) := by
    intro i hi
    rw [mem_Ico] at hi ⊢
    unfold N
    omega
  have he : ∀ i ∈ Ico (-(N:ℤ)) (N+1), i ∉ Ico 0 (R:ℤ) → loss i = 0 := by
    intro i _ hi
    rw [mem_Ico] at hi
    unfold loss
    rw [off _ (by omega), sub_self]
  rw [← sum_subset hs he]
  symm
  apply sum_bij (fun i _ => (i.val : ℤ))
  · intro i _
    rw [mem_Ico]
    omega
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro i hi
    rw [mem_Ico] at hi
    exact ⟨⟨i.toNat, by omega⟩, mem_univ _, by simp; omega⟩
  · intro i _
    rfl

/-- Rank-nullity on the uncut step computes the dimension lost
to the equation, even if its target is not finite dimensional. -/
theorem rank_loss {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (L : Submodule K V) (g : V →ₗ[K] W) :
    (finrank K L : ℤ) - finrank K (L ⊓ LinearMap.ker g : Submodule K V) =
      finrank K (L.map g) := by
  have h := (g.domRestrict L).finrank_range_add_finrank_ker
  have d := (Submodule.equivMapOfInjective L.subtype L.subtype_injective
    (LinearMap.ker (g.domRestrict L))).finrank_eq
  rw [show LinearMap.ker (g.domRestrict L) = Submodule.comap L.subtype g.ker from
    LinearMap.ker_comp _ _, Submodule.map_comap_subtype] at d
  rw [LinearMap.range_domRestrict, show LinearMap.ker (g.domRestrict L) =
    Submodule.comap L.subtype g.ker from LinearMap.ker_comp _ _, d] at h
  omega

end
end SectionConjecture.LogBound.RankTests
