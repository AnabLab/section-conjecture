import SectionConjecture.AbelianVarieties.ChartMap

set_option autoImplicit false

namespace SectionConjecture.AV.Plot

open SAV

/-- Two evaluations that agree on the denominator and on all numerators of a
local formula give the same image point, once the denominator is nonzero. -/
theorem Formula.map_eq_map {F R K : Type} [Field F] [CommRing R] [Algebra F R] [Field K]
    [Algebra F K] {A : AbVar F} {x : A.Point R} (D : Formula (K := K) x)
    (u v : R →ₐ[F] K) (hu : u D.r ≠ 0) (hr : u D.r = v D.r)
    (hb : ∀ i, u (D.b i) = v (D.b i)) : A.map u x = A.map v x := by
  obtain ⟨g, hg, hgb⟩ := D.computes u hu
  obtain ⟨g', hg', hgb'⟩ := D.computes v (hr ▸ hu)
  rw [← hg, ← hg']
  congr 1
  refine AlgHom.ext_of_adjoin_eq_top D.gen fun a ha => ?_
  have h := hgb ⟨a, ha⟩
  rw [hr, hb, ← hgb' ⟨a, ha⟩] at h
  exact mul_right_cancel₀ (pow_ne_zero _ (hr ▸ hu)) h

open AlgebraicGeometry CategoryTheory PrimeSpectrum Topology in
/-- Near any prime of the source, finitely many functions, with one of them
nonzero at the prime, test equality of image points for all extensions. -/
theorem exists_local_tests {F R : Type} [Field F] [CommRing R] [Algebra F R]
    {A : AbVar F} (x : A.Point R) (z : PrimeSpectrum R) :
    ∃ r : R, r ∉ z.asIdeal ∧ ∃ t : Finset R,
      ∀ {K : Type} [Field K] [Algebra F K] (u v : R →ₐ[F] K), u r ≠ 0 →
        (∀ a ∈ t, u a = v a) → A.map u x = A.map v x := by
  classical
  let w := Additive.toMul x
  obtain ⟨B, _, _, i, hi, hm⟩ := exists_spec_patch (X := A.sch) (w.left z)
  let C : Chart A := { R := B, inclusion := i }
  have ho : w.left ⁻¹' Set.range i.left ∈ 𝓝 z :=
    (i.left.isOpenEmbedding.isOpen_range.preimage w.left.continuous).mem_nhds hm
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp ho
  let l : R →ₐ[F] Localization.Away r := IsScalarTower.toAlgHom F R _
  have hd : Set.range (specMap l ≫ w).left ⊆ Set.range i.left := by
    rintro _ ⟨p, rfl⟩
    apply hsub
    intro h
    change algebraMap R (Localization.Away r) r ∈ p.asIdeal at h
    exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem h
      (IsLocalization.Away.algebraMap_isUnit _))
  obtain ⟨f, hf⟩ := lift_spec_patch C.inclusion (specMap l ≫ w) hd
  obtain ⟨s, hs⟩ := C.generators
  choose n b he using fun a : s => IsLocalization.Away.surj r (f a)
  refine ⟨r, (mem_basicOpen r z).mp hr, insert r (Finset.univ.image b), ?_⟩
  intro K _ _ u v hu huv
  have hc : ∀ q : R →ₐ[F] K, q r ≠ 0 →
      ∃ g : C.R →ₐ[F] K, C.point g = A.map q x ∧ ∀ a : s, g a * q r ^ n a = q (b a) := by
    intro q hq
    have hq' : ∀ y : Submonoid.powers r, IsUnit (q y) := by
      rintro ⟨_, m, rfl⟩
      exact (map_pow q r m).symm ▸ (isUnit_iff_ne_zero.mpr hq).pow m
    let q' : Localization.Away r →ₐ[F] K := IsLocalization.liftAlgHom hq'
    have hl : q'.comp l = q := by
      ext y
      exact IsLocalization.lift_eq (g := q.toRingHom) hq' _
    refine ⟨q'.comp f, ?_, fun a => ?_⟩
    · change Additive.ofMul (specMap (q'.comp f) ≫ C.inclusion) =
        Additive.ofMul (specMap q ≫ w)
      rw [specMap_comp, Category.assoc, hf, ← Category.assoc, ← specMap_comp, hl]
    · have h : f a * l r ^ n a = l (b a) := he a
      rw [← hl, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
        ← map_pow, ← map_mul, h]
  exact Formula.map_eq_map (K := K) ⟨C, s, hs, r, b, n, hc⟩ u v hu
    (huv r (Finset.mem_insert_self r _)) fun a =>
      huv _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem b (Finset.mem_univ a)))

/-- Finitely many functions on the source determine the image point,
uniformly over all extensions of the field of definition. -/
theorem finite_tests {F R : Type} [Field F] [CommRing R] [Algebra F R]
    {A : AbVar F} (x : A.Point R) :
    ∃ s : Finset R, ∀ {K : Type} [Field K] [Algebra F K] (u v : R →ₐ[F] K),
      (∀ a ∈ s, u a = v a) → A.map u x = A.map v x := by
  classical
  choose r hr t ht using fun z : PrimeSpectrum R => exists_local_tests x z
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun z => (PrimeSpectrum.basicOpen (r z) : Set (PrimeSpectrum R)))
    (fun _ => PrimeSpectrum.isOpen_basicOpen)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, (PrimeSpectrum.mem_basicOpen _ _).mpr (hr z)⟩)
  refine ⟨S.biUnion t, ?_⟩
  intro K _ _ u v huv
  obtain ⟨z, hz, hp⟩ := Set.mem_iUnion₂.mp
    (hS (Set.mem_univ (⟨RingHom.ker u, RingHom.ker_isPrime u⟩ : PrimeSpectrum R)))
  have hu : u (r z) ≠ 0 := fun h =>
    (PrimeSpectrum.mem_basicOpen _ _).mp hp (RingHom.mem_ker.mpr h)
  exact ht z u v hu fun a ha => huv a (Finset.mem_biUnion.mpr ⟨z, hz, ha⟩)

end SectionConjecture.AV.Plot
