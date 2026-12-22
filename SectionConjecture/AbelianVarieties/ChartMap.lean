import SectionConjecture.AbelianVarieties.Coordinates
import SectionConjecture.AbelianVarieties.Locus

/-!
# Descent through an affine chart

For the moving arithmetic points of Proposition 11.1 it suffices to
present a fixed morphism near the original point. The principal open
and all numerator and denominator functions are independent of the
evaluating point. The source affine algebra need not be of finite
type over the target's field of definition.
-/

open SAV AlgebraicGeometry CategoryTheory PrimeSpectrum Topology

namespace SectionConjecture.AV

noncomputable section

variable {F K R : Type} [Field F] [Field K] [Algebra F K]
  [CommRing R] [Algebra F R] {A : AbVar F}

theorem Chart.descend {C : Chart A} (f : C.R →ₐ[F] K)
    {s : Finset C.R} (hs : Algebra.adjoin F (s : Set C.R) = ⊤)
    (L : IntermediateField F K) (he : ∀ i : s, f i ∈ L) :
    ∃ v : A.Point L, A.map L.val v = C.point f := by
  have h : ∀ x, f x ∈ L := fun x => Chart.range_subset f hs
    (by rintro _ ⟨a, ha, rfl⟩; exact he ⟨a, ha⟩) ⟨x, rfl⟩
  let g : C.R →ₐ[F] L := f.codRestrict L.toSubalgebra h
  exact ⟨C.point g, C.map_point L.val g⟩

namespace Plot

/-- Finite local presentation of the map to a chosen affine chart. -/
structure Formula (x : A.Point R) where
  C : Chart A
  s : Finset C.R
  gen : Algebra.adjoin F (s : Set C.R) = ⊤
  r : R
  b : s → R
  n : s → ℕ
  computes : ∀ q : R →ₐ[F] K, q r ≠ 0 →
    ∃ g : C.R →ₐ[F] K, C.point g = A.map q x ∧ ∀ i : s, g i * q r ^ n i = q (b i)

theorem Formula.descend {x : A.Point R} (D : Formula (K := K) x)
    (q : R →ₐ[F] K) (hq : q D.r ≠ 0)
    (L : IntermediateField F K) (hr : q D.r ∈ L) (hb : ∀ i, q (D.b i) ∈ L) :
    ∃ v : A.Point L, A.map L.val v = A.map q x := by
  obtain ⟨g, he, hg⟩ := D.computes q hq
  rw [← he]
  refine Chart.descend g D.gen L fun i => ?_
  rw [(eq_div_iff (pow_ne_zero _ hq)).mpr (hg i)]
  exact L.div_mem (hb i) (pow_mem hr (D.n i))

theorem exists_formula (x : A.Point R) (p : R →ₐ[F] K) :
    ∃ D : Formula (K := K) x, p D.r ≠ 0 := by
  let v := Additive.toMul x
  let z : PrimeSpectrum R := ⟨RingHom.ker p, RingHom.ker_isPrime p⟩
  obtain ⟨B, _, _, i, hi, hm⟩ := exists_spec_patch (X := A.sch) (v.left z)
  let C : Chart A := { R := B, inclusion := i }
  have ho : v.left ⁻¹' Set.range i.left ∈ 𝓝 z :=
    (i.left.isOpenEmbedding.isOpen_range.preimage v.left.continuous).mem_nhds hm
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp ho
  let l : R →ₐ[F] Localization.Away r := IsScalarTower.toAlgHom F R _
  have hd : Set.range (specMap l ≫ v).left ⊆ Set.range i.left := by
    rintro _ ⟨u, rfl⟩
    apply hsub
    intro h
    change algebraMap R (Localization.Away r) r ∈ u.asIdeal at h
    exact u.isPrime.ne_top (u.asIdeal.eq_top_of_isUnit_mem h
      (IsLocalization.Away.algebraMap_isUnit _))
  obtain ⟨f, hf⟩ := lift_spec_patch C.inclusion (specMap l ≫ v) hd
  obtain ⟨s, hs⟩ := C.generators
  choose n b he using fun a : s => IsLocalization.Away.surj r (f a)
  refine ⟨⟨C, s, hs, r, b, n, ?_⟩, (mem_basicOpen r z).mp hr⟩
  intro q hq
  have hu : ∀ y : Submonoid.powers r, IsUnit (q y) := by
    rintro ⟨_, m, rfl⟩
    exact (map_pow q r m).symm ▸ (isUnit_iff_ne_zero.mpr hq).pow m
  let q' : Localization.Away r →ₐ[F] K := IsLocalization.liftAlgHom hu
  have hl : q'.comp l = q := by
    ext z
    exact IsLocalization.lift_eq (g := q.toRingHom) hu _
  refine ⟨q'.comp f, ?_, fun a => ?_⟩
  · change Additive.ofMul (specMap (q'.comp f) ≫ C.inclusion) =
      Additive.ofMul (specMap q ≫ v)
    rw [specMap_comp, Category.assoc, hf, ← Category.assoc, ← specMap_comp, hl]
  · have h : f a * l r ^ n a = l (b a) := he a
    rw [← hl, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      ← map_pow, ← map_mul, h]

end Plot
end
end SectionConjecture.AV
