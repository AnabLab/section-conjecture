import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Bases adapted to pullbacks of linear forms

Extend a basis of the kernel of a linear map. In this basis, the pullbacks
of linear forms are specified by the vanishing of the kernel coordinates.
The same basis works for all target modules, in particular for any scalar
extension of the ground field.
-/

set_option autoImplicit false
noncomputable section

open Module

namespace SectionConjecture.LogBound.AbelianPanel

variable {k A B : Type} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B]

private lemma factor_of_ker_le {K : Type} [AddCommGroup K] [Module k K]
    (p : A →ₗ[k] B) (l : A →ₗ[k] K) (h : p.ker ≤ l.ker) :
    ∃ φ : B →ₗ[k] K, ∀ a, l a = φ (p a) := by
  let q := (p.ker.liftQ l h).comp p.quotKerEquivRange.symm.toLinearMap
  obtain ⟨φ, hφ⟩ := q.exists_extend
  refine ⟨φ, fun a => ?_⟩
  have e := DFunLike.congr_fun hφ (p.quotKerEquivRange (p.ker.mkQ a))
  change φ (p a) = q (p.quotKerEquivRange (p.ker.mkQ a)) at e
  rw [e]
  simp [q]

/-- Choose one basis on the source in which factoring through `p` amounts
to a coordinate support condition, uniformly in the target of the linear forms. -/
theorem exists_adapted_basis [Module.Finite k A] (p : A →ₗ[k] B)
    {ι : Type} [Fintype ι] (h : finrank k A = Fintype.card ι) :
    ∃ (b : Basis ι k A) (I : Set ι), ∀ {K : Type} [AddCommGroup K] [Module k K] (x : ι → K),
      (∃ φ : B →ₗ[k] K, ∀ j, x j = φ (p (b j))) ↔ ∀ j ∉ I, x j = 0 := by
  let u := Basis.ofVectorSpace k p.ker
  have hi := (u.linearIndependent.map' p.ker.subtype p.ker.ker_subtype).linearIndepOn_id
  let b₀ := (finBasisOfFinrankEq k A h).reindex (Fintype.equivFin ι).symm
  let b := (Basis.extend hi).reindex ((Basis.extend hi).indexEquiv b₀)
  have hb : Set.range (p.ker.subtype ∘ u) ⊆ Set.range b := by
    unfold b
    rw [Basis.range_reindex, Basis.range_extend]
    exact Basis.subset_extend hi
  refine ⟨b, {j | p (b j) ≠ 0}, ?_⟩
  intro K _ _ x
  constructor
  · rintro ⟨φ, hφ⟩ j hj
    have hz : p (b j) = 0 := not_ne_iff.mp hj
    rw [hφ, hz, map_zero]
  · intro hx
    let l := b.constr k x
    have e : l.comp p.ker.subtype = 0 := by
      apply u.ext
      intro i
      obtain ⟨j, hj⟩ := hb (Set.mem_range_self i)
      have hz : p (b j) = 0 := by rw [hj]; exact (u i).property
      change l ((p.ker.subtype ∘ u) i) = 0
      rw [← hj]
      exact (b.constr_basis k x j).trans (hx j fun h => h hz)
    have hk : p.ker ≤ l.ker := fun a ha => DFunLike.congr_fun e (⟨a, ha⟩ : p.ker)
    obtain ⟨φ, hφ⟩ := factor_of_ker_le p l hk
    exact ⟨φ, fun j => (b.constr_basis k x j).symm.trans (hφ (b j))⟩

end SectionConjecture.LogBound.AbelianPanel
