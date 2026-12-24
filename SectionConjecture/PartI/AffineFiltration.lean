import SectionConjecture.PartI.AffineCoordinates
import SectionConjecture.PartI.AffinePowers
import SectionConjecture.Foundations.UniformGroups

/-!
# The closed power filtration of the affine subgroup

In draft §5 (`sec:metrotower`, splitglobal.tex lines 297–308), the geometric sum controls
the translation of each power. Compactness lets us pass to the closed subgroup generated
by these powers. Powers in the two separate factors give the reverse inclusion.
-/

set_option autoImplicit false

namespace SectionConjecture.PartI.Affine

open Matrix

section

variable {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

private theorem pow_mem_powerSubgroup (x : A) (n : ℕ) : x ^ n ∈ powerSubgroup A n :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨x, rfl⟩)

private theorem isClosed_powerSubgroup (n : ℕ) : IsClosed (powerSubgroup A n : Set A) :=
  Subgroup.isClosed_topologicalClosure _

private theorem powerSubgroup_le_comap {B : Type*} [Group B] [TopologicalSpace B]
    (f : A →* B) (hf : Continuous f) {K : Subgroup B} (hK : IsClosed (K : Set B))
    {n : ℕ} (h : ∀ x : A, f x ^ n ∈ K) : powerSubgroup A n ≤ K.comap f := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_) (hK.preimage hf)
  rintro _ ⟨x, rfl⟩
  change f (x ^ n) ∈ K
  rw [map_pow]
  exact h x

end

variable {p d : ℕ} [Fact p.Prime]

/-- The closed power filtration of `P = p^u T ⋊ H` in draft §5 (`sec:metrotower`,
splitglobal.tex lines 297–308) is `P^{p^j} = p^{u+j} T ⋊ H^{p^j}`. -/
theorem group_powerSubgroup {H : Subgroup (Lin p d)} {u : ℕ} (hH : CompactSpace H)
    (hcong : ∀ h ∈ H, ∀ i j, (p : ℤ_[p]) ^ (u + 1) ∣ (h.val - 1) i j) (j : ℕ) :
    (powerSubgroup (group H u) (p ^ j)).map (group H u).subtype =
      group ((powerSubgroup H (p ^ j)).map H.subtype) (u + j) := by
  apply le_antisymm
  · let H' := (powerSubgroup H (p ^ j)).map H.subtype
    have : CompactSpace H' := isCompact_iff_compactSpace.mp
      ((isClosed_powerSubgroup (A := H) (p ^ j)).isCompact.image continuous_subtype_val)
    have hclosed : IsClosed (group H' (u + j) : Set (Big p d)) :=
      (isCompact_iff_compactSpace.mpr (compactSpace_group H' (u + j))).isClosed
    refine Subgroup.map_le_iff_le_comap.mpr
      (powerSubgroup_le_comap (group H u).subtype continuous_subtype_val hclosed ?_)
    intro x
    obtain ⟨h, hh, a, ha, hx⟩ := exists_block x.property
    obtain ⟨_, b, hb, he⟩ := block_pow_mem hcong hh ha j
    rw [Subgroup.subtype_apply, hx, he, block_mem_group_iff]
    exact ⟨Subgroup.mem_map_of_mem H.subtype (pow_mem_powerSubgroup (⟨h, hh⟩ : H) _), hb⟩
  · have hlin : powerSubgroup H (p ^ j) ≤
        (powerSubgroup (group H u) (p ^ j)).comap (linear H u) :=
      powerSubgroup_le_comap (linear H u) (continuous_linear H u)
        (isClosed_powerSubgroup _) fun _ => pow_mem_powerSubgroup _ _
    intro g hg
    obtain ⟨h, hh, a, ha, rfl⟩ := exists_block hg
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hh
    obtain ⟨b, rfl⟩ := divCol_iff_exists_smul.mp ha
    refine Subgroup.mem_map.mpr ⟨translation H u b ^ (p ^ j) * linear H u k,
      Subgroup.mul_mem _ (pow_mem_powerSubgroup _ _) (hlin hk), ?_⟩
    rw [translation_pow, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
    simp [block_mul, smul_smul, pow_add]

end SectionConjecture.PartI.Affine
