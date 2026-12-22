import SectionConjecture.AbelianVarieties.Locus
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Rational points of an abelian variety

A point over the ground field is a section of the separated structure
morphism, hence a closed immersion: its underlying scheme point is closed.
Two points over the ground field with the same underlying scheme point agree,
since a homomorphism of `k`-algebras to `k` is determined by its kernel.
-/

open CategoryTheory AlgebraicGeometry SAV

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}

/-- The underlying scheme point of a rational point is closed. -/
theorem isClosed_image (y : G.Point k) : IsClosed ({image y} : Set G.sch.left) := by
  have hc : (Additive.toMul y).left ≫ G.sch.hom = 𝟙 _ := by
    rw [Over.w]
    exact Spec.map_id _
  have : IsClosedImmersion ((Additive.toMul y).left ≫ G.sch.hom) := by
    rw [hc]
    infer_instance
  have : IsClosedImmersion (Additive.toMul y).left := IsClosedImmersion.of_comp _ G.sch.hom
  have hr := (Additive.toMul y).left.isClosedEmbedding.isClosed_range
  convert hr using 1
  ext x
  constructor
  · rintro rfl
    exact ⟨(default : PrimeSpectrum k), rfl⟩
  · rintro ⟨p, rfl⟩
    change _ = image y
    unfold image
    rw [Subsingleton.elim (α := PrimeSpectrum k) p default]

/-- A rational point is determined by its underlying scheme point. -/
theorem image_injective : Function.Injective (image : G.Point k → G.sch.left) := by
  intro y z h
  obtain ⟨C, f, rfl⟩ := exists_chart y
  obtain ⟨g, hg⟩ := SAV.lift_spec_patch C.inclusion (Additive.toMul z) (by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum k) x default]
    change image z ∈ _
    rw [← h, Chart.point_image]
    exact ⟨_, rfl⟩)
  have hz : C.point g = z := congrArg Additive.ofMul hg
  subst hz
  rw [Chart.point_image, Chart.point_image] at h
  have hk : RingHom.ker f = RingHom.ker g :=
    congrArg PrimeSpectrum.asIdeal (C.inclusion.left.isOpenEmbedding.injective h)
  congr 1
  ext r
  have hm : r - algebraMap k C.R (f r) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker]
    simp
  rw [hk, RingHom.mem_ker] at hm
  have hm' : g r - f r = 0 := by simpa using hm
  exact (sub_eq_zero.mp hm').symm

end

end SectionConjecture.AV
