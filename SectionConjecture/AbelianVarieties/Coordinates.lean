import SectionConjecture.AbelianVarieties.Tangent
import Mathlib.FieldTheory.FinTrdeg

/-!
# Finite coordinates for (L)

A generating set of the point chart and a generating set of the chart
at zero suffice. In particular even when the base is the full algebraic
closure of ℚ we only need finitely many elements of the local field.
-/

open SAV

namespace SectionConjecture.AV

variable {k : Type} [Field k] {G : AbVar k}
variable {L : Type} [Field L] [Algebra k L] {C : Chart G} {O : OriginChart G}

/-- The affine algebras used for (10.1) are finitely generated over the base. -/
theorem Chart.generators (C : Chart G) :
    ∃ s : Finset C.R, Algebra.adjoin k (s : Set C.R) = ⊤ :=
  Algebra.FiniteType.out

theorem Chart.range_subset (f : C.R →ₐ[k] L) {E : IntermediateField k L}
    {s : Set C.R} (hs : Algebra.adjoin k s = ⊤) (he : f '' s ⊆ E) :
    Set.range f ⊆ E := by
  rintro _ ⟨a, rfl⟩
  have ha : a ∈ Algebra.adjoin k s := by simp [hs]
  induction ha using Algebra.adjoin_induction with
  | mem a h => exact he ⟨a, h, rfl⟩
  | algebraMap r => rw [AlgHom.commutes]; exact E.algebraMap_mem r
  | add a b _ _ h h' => rw [map_add]; exact E.add_mem h h'
  | mul a b _ _ h h' => rw [map_mul]; exact E.mul_mem h h'

variable [TopologicalSpace L] [T2Space L] [IsTopologicalRing L]
  {y : G.Point L} {z : O.R → L}

theorem OriginChart.HasLog.range_subset (h : O.HasLog y z) {E : IntermediateField k L}
    {s : Set O.R} (hs : Algebra.adjoin k s = ⊤) (he : z '' s ⊆ E) :
    Set.range z ⊆ E := by
  have h0 (a : O.R) : O.atZero L a ∈ E := E.algebraMap_mem (O.origin a)
  rintro _ ⟨a, rfl⟩
  have ha : a ∈ Algebra.adjoin k s := by simp [hs]
  induction ha using Algebra.adjoin_induction with
  | mem a h => exact he ⟨a, h, rfl⟩
  | algebraMap r => rw [h.on_scalars]; exact E.zero_mem
  | add a b _ _ ha hb => rw [h.add]; exact E.add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [h.mul]
    exact E.add_mem (E.mul_mem ha (h0 b)) (E.mul_mem (h0 a) hb)

/-- Equality of the all-functions definition of the field in (L) with
its finite-coordinate version. -/
theorem jointField_eq_of_generators (f : C.R →ₐ[k] L) (h : O.HasLog y z)
    {s : Set C.R} {t : Set O.R} (hs : Algebra.adjoin k s = ⊤) (ht : Algebra.adjoin k t = ⊤) :
    jointField f z = IntermediateField.adjoin k (f '' s ∪ z '' t) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    have hm := IntermediateField.subset_adjoin k (f '' s ∪ z '' t)
    exact Set.union_subset (Chart.range_subset f hs (Set.subset_union_left.trans hm))
      (h.range_subset ht (Set.subset_union_right.trans hm))
  · apply IntermediateField.adjoin_le_iff.mpr
    exact (Set.union_subset_union (Set.image_subset_range f s) (Set.image_subset_range z t)).trans
      (IntermediateField.subset_adjoin k _)

theorem jointField_fg (f : C.R →ₐ[k] L) (h : O.HasLog y z) : (jointField f z).FG := by
  obtain ⟨s, hs⟩ := C.generators
  obtain ⟨t, ht⟩ := O.toChart.generators
  rw [jointField_eq_of_generators f h hs ht]
  exact IntermediateField.fg_adjoin_of_finite
    (((s.finite_toSet).image f).union ((t.finite_toSet).image z))

theorem jointField_finite_trdeg (f : C.R →ₐ[k] L) (h : O.HasLog y z) :
    Algebra.trdeg k (jointField f z) < Cardinal.aleph0 := by
  have := IntermediateField.essFiniteType_iff.mpr (jointField_fg f h)
  exact trdeg_lt_aleph0 k _

/-- One finite local field contains both lists of chosen coordinates.
The copy of the algebraically closed base need not lie in this field. -/
theorem finite_padic_coordinates {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
    (f : C.R →ₐ[k] PadicAlgCl p) (z : O.R → PadicAlgCl p)
    (s : Finset C.R) (t : Finset O.R) :
    ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
      f '' (s : Set C.R) ∪ z '' (t : Set O.R) ⊆ E := by
  let S := f '' (s : Set C.R) ∪ z '' (t : Set O.R)
  have hS : S.Finite := (s.finite_toSet.image f).union (t.finite_toSet.image z)
  let := hS.fintype
  refine ⟨IntermediateField.adjoin ℚ_[p] S, ?_, IntermediateField.subset_adjoin _ _⟩
  exact IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a

end SectionConjecture.AV
