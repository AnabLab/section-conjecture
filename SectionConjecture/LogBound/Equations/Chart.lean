import SectionConjecture.LogBound.Extension.Choice

/-!
# Spreading a chart identity over its ring of definition

The projected point in (12.1) is specified by a group operation and
also by chart values. Compare them before specializing. This uses
separatedness over the base field and a dominant morphism from the
local point. The logarithm is used here only to reduce to finitely
many coordinates, via its derivation rule at zero.
-/

open SAV AlgebraicGeometry CategoryTheory

open Filter Topology MvPolynomial

namespace SectionConjecture.LogBound.Equations

noncomputable section

variable {k L : Type} [Field k] [Field L] [Algebra k L] {ι : Type}

open AV

variable {G : AbVar k} {S : Subalgebra k L}

/-- Injectivity for an integral ring of definition, which need not
be a field. -/
theorem injective (G : AbVar k) (S : Subalgebra k L) :
    Function.Injective (G.map S.val) := by
  have : IsDominant (specMap S.val).left := by
    constructor
    change DenseRange (PrimeSpectrum.comap S.val.toRingHom)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    intro x hx
    have h : x = 0 := Subtype.ext (show S.val x = 0 from hx)
    rw [h]
    exact Ideal.zero_mem _
  have : AlgebraicGeometry.IsReduced (spec k S).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of S)))
  intro a b hab
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply ext_of_isDominant_of_isSeparated G.sch.hom
    ((Additive.toMul a).w.trans (Additive.toMul b).w.symm) (specMap S.val).left
  exact congrArg (fun z => (Additive.toMul z).left) hab

theorem chart_range {C : Chart G} (f : C.R →ₐ[k] L) {s : Set C.R}
    (hs : Algebra.adjoin k s = ⊤) (he : f '' s ⊆ S) : ∀ a, f a ∈ S := by
  intro a
  have ha : a ∈ Algebra.adjoin k s := by simp [hs]
  induction ha using Algebra.adjoin_induction with
  | mem a h => exact he ⟨a, h, rfl⟩
  | algebraMap r => rw [AlgHom.commutes]; exact S.algebraMap_mem r
  | add a b _ _ h h' => rw [map_add]; exact S.add_mem h h'
  | mul a b _ _ h h' => rw [map_mul]; exact S.mul_mem h h'

theorem log_range [TopologicalSpace L] [T2Space L] [IsTopologicalRing L]
    {T : OriginChart G} {y : G.Point L} {z : T.R → L}
    (h : T.HasLog y z) {s : Set T.R} (hs : Algebra.adjoin k s = ⊤)
    (he : z '' s ⊆ S) : ∀ a, z a ∈ S := by
  have h₀ (a : T.R) : T.atZero L a ∈ S := S.algebraMap_mem (T.origin a)
  intro a
  have ha : a ∈ Algebra.adjoin k s := by simp [hs]
  induction ha using Algebra.adjoin_induction with
  | mem a h => exact he ⟨a, h, rfl⟩
  | algebraMap r => rw [h.on_scalars]; exact S.zero_mem
  | add a b _ _ ha hb => rw [h.add]; exact S.add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [h.mul]
    exact S.add_mem (S.mul_mem ha (h₀ b)) (S.mul_mem (h₀ a) hb)

/-- An algebra containing every regular chart and logarithm entry,
even though the graph only records a finite list of input values.
The algebra is contained in the full input field. -/
theorem finite_algebra [TopologicalSpace L] [T2Space L] [IsTopologicalRing L]
    [Finite ι] (a : ι → L) {T : OriginChart G} {y : G.Point L}
    (q : T.R →ₐ[k] L) {z : T.R → L} (hz : T.HasLog y z)
    {n : ℕ} (v : Fin n → L)
    (he : Vertical.enlarged (jointField q z) v ≤ IntermediateField.adjoin k (Set.range a)) :
    ∃ S : Subalgebra k L, S.FG ∧ Algebra.adjoin k (Set.range a) ≤ S ∧
      S ≤ (IntermediateField.adjoin k (Set.range a)).toSubalgebra ∧
      (∀ r, q r ∈ S) ∧ (∀ r, z r ∈ S) ∧ ∀ i, v i ∈ S := by
  obtain ⟨t, ht⟩ := T.toChart.generators
  let s := Set.range a ∪ (q '' (t : Set T.R) ∪ z '' (t : Set T.R)) ∪ Set.range v
  have h : Set.Finite s := ((Set.finite_range a).union
    ((t.finite_toSet.image q).union (t.finite_toSet.image z))).union (Set.finite_range v)
  let S := Algebra.adjoin k s
  have hi : s ⊆ S := Algebra.subset_adjoin
  refine ⟨S, Subalgebra.fg_def.mpr ⟨s, h, rfl⟩,
    Algebra.adjoin_le (fun _ hr => hi (.inl (.inl hr))), ?_,
    chart_range (C := T.toChart) q ht (fun _ hr => hi (.inl (.inr (.inl hr)))),
    log_range hz ht (fun _ hr => hi (.inl (.inr (.inr hr)))),
    fun j => hi (.inr (Set.mem_range_self j))⟩
  apply Algebra.adjoin_le
  intro x hx
  rcases hx with (hx | hx) | ⟨j, rfl⟩
  · exact IntermediateField.subset_adjoin k _ hx
  · apply he
    apply Vertical.enlarged_base
    exact IntermediateField.subset_adjoin k _
      (Set.union_subset_union (Set.image_subset_range q _) (Set.image_subset_range z _) hx)
  · exact he (Vertical.enlarged_coord _ _ _)

end
end SectionConjecture.LogBound.Equations
