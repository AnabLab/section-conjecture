import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Selecting parameters among the given coordinates

Trperiod 779–795. For a rational origin in a finitely generated
algebra select the coordinates whose differences form a basis of
the cotangent space. Keep the original indices for the local tuple.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open Module

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R] (q : R →ₐ[k] k)

/-- The augmentation ideal of the given origin. -/
abbrev aug : Ideal R := RingHom.ker q

/-- Subtract the value at the origin. -/
def diff : R →ₗ[k] aug q :=
  (LinearMap.id - (Algebra.linearMap k R).comp q.toLinearMap : R →ₗ[k] R).codRestrict ((aug q).restrictScalars k)
    (fun r => by change q (r - algebraMap k R (q r)) = 0; simp)

theorem diff_val (r : R) : (diff q r).val = r - algebraMap k R (q r) := rfl

/-- Linear part of a function at the origin. -/
def linear : R →ₗ[k] (aug q).Cotangent :=
  ((aug q).toCotangent.restrictScalars k).comp (diff q)

@[simp] theorem linear_base (r : k) : linear q (algebraMap k R r) = 0 := by
  have h : diff q (algebraMap k R r) = 0 := by ext; simp [diff_val]
  simp [linear, h]

theorem linear_mul (a b : R) :
    linear q (a * b) = q a • linear q b + q b • linear q a := by
  rw [← map_smul, ← map_smul, ← map_add]
  unfold linear
  simp only [LinearMap.comp_apply]
  apply ((aug q).toCotangent_eq).mpr
  have h := Ideal.mul_mem_mul (diff q a).property (diff q b).property
  rw [sq]
  convert h using 1
  simp only [diff_val, Algebra.smul_def]
  simp only [map_add, AlgHom.commutes,
    map_mul, (show ∀ x : k, algebraMap k k x = x from fun _ => rfl)]
  ring

theorem linear_surjective : Function.Surjective (linear q) := by
  intro z
  obtain ⟨a, rfl⟩ := (aug q).toCotangent_surjective z
  have ha : q a.val = 0 := a.property
  have hd : diff q a.val = a := by ext; simp [diff_val, ha]
  exact ⟨a.val, congrArg (aug q).toCotangent hd⟩

variable (u : σ → R)

theorem linear_span (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    Submodule.span k (Set.range (linear q ∘ u)) = ⊤ := by
  let N := Submodule.span k (Set.range (linear q ∘ u))
  refine top_unique fun z _ => ?_
  obtain ⟨r, rfl⟩ := linear_surjective q z
  have hr : r ∈ Algebra.adjoin k (Set.range u) := by simp [hu]
  refine Algebra.adjoin_induction (p := fun a _ => linear q a ∈ N) ?_ ?_ ?_ ?_ hr
  · rintro a ⟨i, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self i)
  · intro r; rw [linear_base]; exact N.zero_mem
  · intro a b _ _ ha hb; rw [map_add]; exact N.add_mem ha hb
  · intro a b _ _ ha hb; rw [linear_mul]; exact N.add_mem (N.smul_mem _ hb) (N.smul_mem _ ha)

/-- A sublist of the generators adapted to the origin. -/
structure Parameters where
  J : Type
  [finite : Fintype J]
  index : J → σ
  injective : Function.Injective index
  basis : Basis J k (aug q).Cotangent
  selected : ∀ j, basis j = linear q (u (index j))

attribute [instance] Parameters.finite

theorem Parameters.exists_for [Finite σ] (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    Nonempty (Parameters q u) := by
  obtain ⟨J, ν, hi, hs, hl⟩ := exists_linearIndependent' k (linear q ∘ u)
  let : Finite J := Finite.of_injective _ hi
  let := Fintype.ofFinite J
  rw [linear_span q u hu] at hs
  exact ⟨⟨J, ν, hi, Basis.mk hl hs.ge, fun j => Basis.mk_apply ..⟩⟩

end
end SectionConjecture.LogBound.InverseChart
