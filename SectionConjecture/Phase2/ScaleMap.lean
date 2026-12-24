import SectionConjecture.AbelianVarieties.ClosedDimension
import SectionConjecture.AbelianVarieties.Subvariety.Image

/-!
# Images of the subgroups used in height scaling

In §2 of the abelian Zilber–Pink preprint, the scaled points have a positive
multiple in the image of the corresponding subgroup. A homomorphism acting as
a scalar on that image acts by the same scalar after passage to the height space.
-/

open AlgebraicGeometry CategoryTheory SAV
open scoped MonObj

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}

/-- A represented endomorphism sends a point of a torsion coset into the
division hull of a subgroup of at most the original dimension. This gives
the scaling step in `prop:sequence-implies-nondensity` of the abelian
Zilber–Pink preprint. -/
theorem TorsionCoset.exists_image_of_represented [IsAlgClosed k] (C : TorsionCoset G)
    {ρ : G.Point k →+ G.Point k} (hρ : Represented ρ) {d : ℕ} (hd : C.B.dim ≤ d)
    {x : G.Point k} (hx : x ∈ C.points) :
    ∃ H : Subvariety G, H.dim ≤ d ∧ H.inDivisionHull (ρ x) := by
  obtain ⟨g, hg⟩ := hρ
  let f := ρ.comp (C.B.embed (K := k))
  let s := C.B.varietyInclusion ≫ g
  have hf (z : C.B.variety.Point k) : Additive.toMul (f z) = Additive.toMul z ≫ s := by
    change Additive.toMul (ρ (C.B.embed z)) = _
    rw [hg]
    exact Category.assoc _ _ _
  obtain ⟨H, hH⟩ := image_subgroup s hf
  have : IsProper (s.left ≫ G.sch.hom) := by rw [Over.w]; infer_instance
  have : IsProper s.left := IsProper.of_comp s.left G.sch.hom
  have hdim : topologicalKrullDim C.B.variety.sch.left ≤ (d : WithBot ℕ∞) :=
    C.B.model_dim.le.trans hd
  refine ⟨H, ?_, ?_⟩
  · change topologicalKrullDim H.carrier ≤ (d : WithBot ℕ∞)
    rw [hH]
    exact topologicalKrullDim_range s.left.continuous s.left.isClosedMap hdim
  · obtain ⟨n, hn, hτ⟩ := C.torsion
    have hm := C.B.points.nsmul_mem (show x - C.τ ∈ C.B.points from hx) n
    rw [smul_sub, hτ, sub_zero] at hm
    obtain ⟨z, hz⟩ := (C.B.range_embed (n • x)).mpr hm
    refine ⟨n, hn, ?_⟩
    change image (n • ρ x) ∈ H.carrier
    rw [hH]
    exact (image_membership hf _).mpr ⟨z, by
      change ρ (C.B.embed z) = n • ρ x
      rw [hz, map_nsmul]⟩

/-- Two additive maps to a real normed vector space that agree on a subgroup
agree throughout its division hull. -/
theorem Subvariety.eq_of_inDivisionHull (B : Subvariety G) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f g : G.Point k →+ V)
    (he : ∀ x ∈ B.points, f x = g x) {x : G.Point k} (hx : B.inDivisionHull x) :
    f x = g x := by
  obtain ⟨n, hn, hx⟩ := hx
  have h := he _ hx
  rw [map_nsmul, map_nsmul] at h
  exact smul_right_injective V (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0) <|
    by simpa only [Nat.cast_smul_eq_nsmul] using h

end

end SectionConjecture.AV
