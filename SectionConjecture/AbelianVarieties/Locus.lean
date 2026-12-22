import SectionConjecture.AbelianVarieties.Points
import Mathlib.RingTheory.Nullstellensatz

/-!
# Locally closed conditions in (1.1)

A single principal open suffices near the point after imposing all
algebraic relations. The same principal open can be used over every
field extension. This gives a specialization to an algebraic point.
-/

open SAV AlgebraicGeometry PrimeSpectrum Topology

namespace SectionConjecture.AV.Chart

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} {C : Chart G}
  {L : Type} [Field L] [Algebra k L] {M : Type} [Field M] [Algebra k M]

/-- Point of the spectrum supported at the kernel of the coordinates. -/
def support (f : C.R →ₐ[k] L) : PrimeSpectrum C.R :=
  ⟨RingHom.ker f, RingHom.ker_isPrime f⟩

theorem point_image (f : C.R →ₐ[k] L) :
    image (C.point f) = C.inclusion.left (support f) := by
  change C.inclusion.left (PrimeSpectrum.comap f.toRingHom (default : PrimeSpectrum L)) = _
  have hb : (default : PrimeSpectrum L) = ⟨⊥, inferInstance⟩ := Subsingleton.elim _ _
  rw [hb]
  rfl

theorem specializes {f : C.R →ₐ[k] L} {g : C.R →ₐ[k] M}
    (h : RingHom.ker f ≤ RingHom.ker g) :
    image (C.point f) ⤳ image (C.point g) := by
  rw [point_image, point_image]
  exact ((le_iff_specializes (support f) (support g)).mp h).map C.inclusion.left.continuous

/-- A principal neighborhood inside the locally closed condition on the
locus of f. This is the chart reduction of §11 (`sec:kummer2`). -/
theorem principal {U : Set G.sch.left} (hU : IsLocallyClosed U)
    (f : C.R →ₐ[k] L) (hf : image (C.point f) ∈ U) :
    ∃ a : C.R, f a ≠ 0 ∧ ∀ (M : Type) [Field M] [Algebra k M] (g : C.R →ₐ[k] M),
      RingHom.ker f ≤ RingHom.ker g → g a ≠ 0 → image (C.point g) ∈ U := by
  obtain ⟨V, Z, hV, hZ, rfl⟩ := hU
  obtain ⟨hv, hz⟩ := hf
  rw [point_image] at hv
  have ho : C.inclusion.left ⁻¹' V ∈ 𝓝 (support f) :=
    (hV.preimage C.inclusion.left.continuous).mem_nhds hv
  obtain ⟨_, ⟨a, rfl⟩, ha, hs⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp ho
  refine ⟨a, (mem_basicOpen a (support f)).mp ha, ?_⟩
  intro M _ _ g h hga
  refine ⟨?_, (specializes h).mem_closed hZ hz⟩
  rw [point_image]
  exact hs ((mem_basicOpen a (support g)).mpr hga)

/-- Descend a specialization of a polynomial presentation to its coordinate ring. -/
theorem lift_specialization {R : Type} [CommRing R] [Algebra k R] (π : R →ₐ[k] C.R)
    (hπ : Function.Surjective π) (f : C.R →ₐ[k] L) (v : R →ₐ[k] M)
    (hv : RingHom.ker (f.comp π) ≤ RingHom.ker v) :
    ∃ g : C.R →ₐ[k] M, RingHom.ker f ≤ RingHom.ker g ∧ ∀ r, g (π r) = v r := by
  have hn : RingHom.ker π.toRingHom ≤ RingHom.ker v.toRingHom := by
    intro r hr
    apply hv
    change f (π r) = 0
    change π r = 0 at hr
    rw [hr, map_zero]
  let g := π.liftOfSurjective hπ v hn
  have he (r) : g (π r) = v r := AlgHom.liftOfSurjective_apply π hπ v hn r
  refine ⟨g, ?_, he⟩
  intro a ha
  obtain ⟨r, rfl⟩ := hπ a
  change g (π r) = 0
  rw [he]
  exact hv (show r ∈ RingHom.ker (f.comp π) from ha)

/-- The functions on a chart that vanish on a set of the group. -/
def vanishing (C : Chart G) (Z : Set G.sch.left) : Ideal C.R :=
  vanishingIdeal (C.inclusion.left ⁻¹' Z)

theorem apply_eq_zero_of_mem_vanishing {C : Chart G} {Z : Set G.sch.left}
    (f : C.R →ₐ[k] L) (hf : image (C.point f) ∈ Z) {a : C.R} (ha : a ∈ C.vanishing Z) :
    f a = 0 := by
  rw [point_image] at hf
  exact (mem_vanishingIdeal _ _).1 ha (support f) hf

variable [IsAlgClosed k]

/-- Specialize all coordinate functions simultaneously while preserving one
inequation. This uses the Nullstellensatz for the prime ideal of f. -/
theorem exists_specialization (f : C.R →ₐ[k] L) {a : C.R} (ha : f a ≠ 0) :
    ∃ g : C.R →ₐ[k] k, RingHom.ker f ≤ RingHom.ker g ∧ g a ≠ 0 := by
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k C.R)
  obtain ⟨P, rfl⟩ := hπ a
  let I := RingHom.ker (f.comp π)
  have : I.IsPrime := RingHom.ker_isPrime _
  have hP : P ∉ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k I) := by
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    exact ha
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hP
  push Not at hP
  obtain ⟨x, hx, hne⟩ := hP
  obtain ⟨g, hg, he⟩ := lift_specialization π hπ f (MvPolynomial.aeval x)
    (fun r hr => (MvPolynomial.mem_zeroLocus_iff.mp hx) r hr)
  exact ⟨g, hg, by rw [he]; exact hne⟩

/-- Every field-valued point in the locally closed locus has an algebraic
specialization in it. The specialization satisfies every additional closed
condition over k imposed on the original point. -/
theorem algebraic_point {U : Set G.sch.left} (hU : IsLocallyClosed U)
    (y : G.Point L) (hy : image y ∈ U) :
    ∃ b : G.Point k, image b ∈ U ∧ image y ⤳ image b := by
  obtain ⟨D, f, rfl⟩ := exists_chart y
  obtain ⟨a, ha, hu⟩ := principal hU f hy
  obtain ⟨g, hg, hga⟩ := exists_specialization f ha
  exact ⟨D.point g, hu k g hg hga, specializes hg⟩

end
end SectionConjecture.AV.Chart
