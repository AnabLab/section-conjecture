import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Maximal Segre coordinates and valuation rings

The finite-product step in Pop–Stix, arXiv:1111.1354v1, Theorem 26
and §5.1.2.
-/

namespace SectionConjecture.Standard

variable {M : Type*} [Field M]

/-- The products of subsets of `S` are the Segre coordinates of the points `(1 : x)`. -/
noncomputable def segreProducts (S : Finset M) : Finset M := by
  classical
  exact S.powerset.image fun T ↦ ∏ x ∈ T, x

/-- A Segre product is represented by a subset of the original set of factors. -/
theorem mem_segreProducts_iff {S : Finset M} {d : M} :
    d ∈ segreProducts S ↔ ∃ T ⊆ S, ∏ x ∈ T, x = d := by
  classical
  simp only [segreProducts, Finset.mem_image, Finset.mem_powerset]

/-- The empty product is a Segre product. -/
theorem one_mem_segreProducts (S : Finset M) : 1 ∈ segreProducts S :=
  mem_segreProducts_iff.mpr ⟨∅, Finset.empty_subset _, Finset.prod_empty⟩

/-- The set of Segre products is nonempty, even when the factor set is empty. -/
theorem segreProducts_nonempty (S : Finset M) : (segreProducts S).Nonempty :=
  ⟨1, one_mem_segreProducts S⟩

/-- All Segre products of a set of nonzero factors are nonzero. -/
theorem zero_notMem_segreProducts {S : Finset M} (hS0 : 0 ∉ S) : 0 ∉ segreProducts S := by
  intro h
  obtain ⟨T, hT, hprod⟩ := mem_segreProducts_iff.mp h
  exact (Finset.prod_ne_zero_iff.mpr fun x hx h0 ↦ hS0 (h0 ▸ hT hx)) hprod

private theorem map_subset_of_mapsTo {S T : Finset M} (σ : M ≃+* M)
    (hσ : ∀ x ∈ S, σ x ∈ S) (hT : T ⊆ S) : T.map σ.toEquiv.toEmbedding ⊆ S := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  exact hσ x (hT hx)

private theorem prod_map_ringEquiv (σ : M ≃+* M) (T : Finset M) :
    (∏ x ∈ T.map σ.toEquiv.toEmbedding, x) = σ (∏ x ∈ T, x) := by
  simp only [Finset.prod_map, map_prod, Equiv.coe_toEmbedding]
  rfl

/-- An automorphism preserving the factor set also preserves its Segre products. -/
theorem map_mem_segreProducts_iff {S : Finset M} (σ : M ≃+* M)
    (hσ : ∀ x, σ x ∈ S ↔ x ∈ S) (d : M) : σ d ∈ segreProducts S ↔ d ∈ segreProducts S := by
  have aux (τ : M ≃+* M) (hτ : ∀ x ∈ S, τ x ∈ S) {z : M}
      (hz : z ∈ segreProducts S) : τ z ∈ segreProducts S := by
    obtain ⟨T, hT, rfl⟩ := mem_segreProducts_iff.mp hz
    exact mem_segreProducts_iff.mpr
      ⟨T.map τ.toEquiv.toEmbedding, map_subset_of_mapsTo τ hτ hT, prod_map_ringEquiv τ T⟩
  refine ⟨fun hd ↦ ?_, aux σ fun x ↦ (hσ x).mpr⟩
  have hsym (x : M) (hx : x ∈ S) : σ.symm x ∈ S :=
    (hσ (σ.symm x)).mp (by simpa only [RingEquiv.apply_symm_apply] using hx)
  simpa only [RingEquiv.symm_apply_apply] using aux σ.symm hsym hd

/-- A Segre product has maximal value for a valuation if its value bounds all the
other Segre products. -/
def IsMaxSegreProduct (W : ValuationSubring M) (S : Finset M) (d : M) : Prop :=
  d ∈ segreProducts S ∧ ∀ z ∈ segreProducts S, W.valuation z ≤ W.valuation d

/-- A factor lies in the valuation ring exactly when some maximizing subset omits it. -/
theorem mem_valuationSubring_iff_exists_max_segreProduct (S : Finset M) (hS0 : 0 ∉ S)
    (W : ValuationSubring M) {x : M} (hx : x ∈ S) :
    x ∈ W ↔ ∃ T ⊆ S, x ∉ T ∧ IsMaxSegreProduct W S (∏ y ∈ T, y) := by
  classical
  constructor
  · intro hxW
    obtain ⟨d, hd, hmax⟩ :=
      (segreProducts S).exists_max_image W.valuation (segreProducts_nonempty S)
    obtain ⟨T, hT, rfl⟩ := mem_segreProducts_iff.mp hd
    by_cases hxT : x ∈ T
    · have hU : T.erase x ⊆ S := (Finset.erase_subset _ _).trans hT
      refine ⟨T.erase x, hU, Finset.notMem_erase _ _,
        mem_segreProducts_iff.mpr ⟨T.erase x, hU, rfl⟩, fun z hz ↦ ?_⟩
      have hle := hmax z hz
      rw [← Finset.prod_erase_mul T (fun y ↦ y) hxT, map_mul] at hle
      exact hle.trans (mul_le_of_le_one_right' ((W.valuation_le_one_iff x).mpr hxW))
    · exact ⟨T, hT, hxT, hd, hmax⟩
  · rintro ⟨T, hT, hxT, hmax⟩
    have hpos : 0 < W.valuation (∏ y ∈ T, y) := (Valuation.pos_iff _).mpr fun h0 ↦
      zero_notMem_segreProducts hS0 (h0 ▸ hmax.1)
    have hle := hmax.2 _ (mem_segreProducts_iff.mpr ⟨insert x T, Finset.insert_subset hx hT, rfl⟩)
    rw [Finset.prod_insert hxT, map_mul] at hle
    exact (W.valuation_le_one_iff x).mp ((mul_le_iff_le_one_left hpos).mp hle)

/-- Preserving the maximal Segre products determines membership in the valuation ring
for every factor in the original set. -/
theorem mem_valuationSubring_iff_of_preserves_max_segreProduct (S : Finset M) (hS0 : 0 ∉ S)
    (σ : M ≃+* M) (hσ : ∀ x, σ x ∈ S ↔ x ∈ S) (W : ValuationSubring M)
    (hmax : ∀ d, IsMaxSegreProduct W S (σ d) ↔ IsMaxSegreProduct W S d) :
    ∀ x ∈ S, σ x ∈ W ↔ x ∈ W := by
  have aux (τ : M ≃+* M) (hτ : ∀ x ∈ S, τ x ∈ S)
      (hτmax : ∀ d, IsMaxSegreProduct W S d → IsMaxSegreProduct W S (τ d))
      (x : M) (hx : x ∈ S) (hxW : x ∈ W) : τ x ∈ W := by
    obtain ⟨T, hT, hxT, hm⟩ :=
      (mem_valuationSubring_iff_exists_max_segreProduct S hS0 W hx).mp hxW
    apply (mem_valuationSubring_iff_exists_max_segreProduct S hS0 W (hτ x hx)).mpr
    refine ⟨T.map τ.toEquiv.toEmbedding, map_subset_of_mapsTo τ hτ hT,
      fun h ↦ hxT ((Finset.mem_map' τ.toEquiv.toEmbedding).mp h), ?_⟩
    rw [prod_map_ringEquiv]
    exact hτmax _ hm
  have hsym (x : M) (hx : x ∈ S) : σ.symm x ∈ S :=
    (hσ (σ.symm x)).mp (by simpa only [RingEquiv.apply_symm_apply] using hx)
  have hmsym (z : M) (hz : IsMaxSegreProduct W S z) : IsMaxSegreProduct W S (σ.symm z) :=
    (hmax (σ.symm z)).mp (by simpa only [RingEquiv.apply_symm_apply] using hz)
  intro x hx
  refine ⟨fun hxW ↦ ?_, aux σ (fun y ↦ (hσ y).mpr) (fun d ↦ (hmax d).mpr) x hx⟩
  simpa only [RingEquiv.symm_apply_apply] using aux σ.symm hsym hmsym (σ x) ((hσ x).mpr hx) hxW

end SectionConjecture.Standard
