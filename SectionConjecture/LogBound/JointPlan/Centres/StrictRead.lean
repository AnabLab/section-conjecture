import SectionConjecture.LogBound.JointPlan.Centres.RationalCuts

/-!
# Rational strictness on the moving restriction

For #2720, #2721 and doubt 5 of #3672. Intersect a rational space with
a full lattice, then restrict the read map to this intersection. Equality
of the rational filtered images gives the input to model_bounds.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice

variable {M X : Type} [AddCommGroup M] [AddCommGroup X] [Module ℚ X]

open scoped nonZeroDivisors in
/-- The intersection with a full lattice spans the specified rational
subspace, including for a restriction followed by a weight cutoff. -/
theorem span_intersection (i : M →ₗ[ℤ] X) (full : Submodule.span ℚ (Set.range i) = ⊤)
    (A : Submodule ℚ X) :
    Submodule.span ℚ (i '' (((A.restrictScalars ℤ).comap i) : Set M)) = A := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  intro x hx
  obtain ⟨r, hr⟩ := multiple_mem_span_of_mem_localization_span ℤ⁰ ℚ (Set.range i) x
    (by rw [full]; trivial)
  have h : (r : ℤ) • x ∈ LinearMap.range i :=
    (Submodule.span_le.mpr (fun _ ⟨m,hm⟩ => ⟨m,hm⟩) :
      Submodule.span ℤ (Set.range i) ≤ LinearMap.range i) hr
  obtain ⟨m, hm⟩ := h
  have hn : (r : ℤ) ≠ 0 := nonZeroDivisors.ne_zero r.property
  apply (Submodule.smul_mem_iff _ (show ((r : ℤ) : ℚ) ≠ 0 by exact_mod_cast hn)).mp
  rw [Int.cast_smul_eq_zsmul]
  refine Submodule.subset_span ⟨m, ?_, hm⟩
  change i m ∈ A
  rw [hm, ← Int.cast_smul_eq_zsmul ℚ]
  exact A.smul_mem _ hx

/-- The restriction is the kernel of p. The chosen integral read f is
the restriction of g on the rational subspace L. Both identifications
are made in the original coordinates before changing either lattice. -/
theorem read_image {Q Z Y : Type} [AddCommGroup Q] [AddCommGroup Z]
    [AddCommGroup Y] [Module ℚ Y]
    (p : M →ₗ[ℤ] Q) (f : p.ker →ₗ[ℤ] Z)
    (i : M →ₗ[ℤ] X) (full : Submodule.span ℚ (Set.range i) = ⊤)
    (k : Z →ₗ[ℤ] Y)
    (L : Submodule ℚ X) (hL : ∀ m, m ∈ p.ker ↔ i m ∈ L)
    (g : L →ₗ[ℚ] Y)
    (agree : ∀ m : p.ker, g ⟨i m, (hL m).mp m.property⟩ = k (f m))
    (A : Submodule ℚ X) :
    Submodule.span ℚ (k '' (((((A.restrictScalars ℤ).comap i).comap
      p.ker.subtype).map f) : Set Z)) = (A.comap L.subtype).map g := by
  let j : p.ker →ₗ[ℤ] L := (i.comp p.ker.subtype).codRestrict (L.restrictScalars ℤ)
    fun m => (hL m).mp m.property
  have hj : Submodule.span ℚ (Set.range j) = ⊤ := by
    have hi : (Submodule.span ℚ (Set.range j)).map L.subtype = L := by
      rw [Submodule.map_span]
      conv_rhs => rw [← span_intersection i full L]
      congr 1
      ext x
      constructor
      · rintro ⟨z, ⟨m, rfl⟩, rfl⟩
        exact ⟨m, (hL m).mp m.property, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨j ⟨m, (hL m).mpr hm⟩, ⟨_, rfl⟩, rfl⟩
    apply top_unique
    intro z _
    have hz : (z : X) ∈ (Submodule.span ℚ (Set.range j)).map L.subtype := by rw [hi]; exact z.property
    obtain ⟨u, hu, he⟩ := hz
    exact L.subtype_injective he ▸ hu
  conv_rhs => rw [← span_intersection j hj (A.comap L.subtype), Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨z, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨j m, ⟨m, hm, rfl⟩, agree m⟩
  · rintro ⟨z, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨f m, ⟨m, hm, rfl⟩, (agree m).symm⟩

/-- The read-side input to model_bounds from the strict rational map.
In the application B is the prescribed rational weight cut, and its
inverse image under k is the prescribed integral monomial cut. -/
theorem strict_of_rational {Q Z Y : Type} [AddCommGroup Q] [AddCommGroup Z]
    [AddCommGroup Y] [Module ℚ Y]
    (p : M →ₗ[ℤ] Q) (f : p.ker →ₗ[ℤ] Z)
    (i : M →ₗ[ℤ] X) (full : Submodule.span ℚ (Set.range i) = ⊤)
    (k : Z →ₗ[ℤ] Y)
    (L : Submodule ℚ X) (hL : ∀ m, m ∈ p.ker ↔ i m ∈ L)
    (g : L →ₗ[ℚ] Y)
    (agree : ∀ m : p.ker, g ⟨i m, (hL m).mp m.property⟩ = k (f m))
    (A : ℝ → Submodule ℚ X) (B : ℝ → Submodule ℚ Y)
    (strict : ∀ t, ((A t).comap L.subtype).map g = B t) :
    ∀ t, ((B t).restrictScalars ℤ).comap k =
      rationalCut k (((((A t).restrictScalars ℤ).comap i).comap p.ker.subtype).map f) := by
  intro t
  unfold rationalCut
  rw [read_image p f i full k L hL g agree (A t), strict t]

end SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice
