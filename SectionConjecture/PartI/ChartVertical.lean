import SectionConjecture.PartI.ChartDisk
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Cancelling a denominator at the generic point of the special fibre

For a standard étale chart with integral special fibre a function that is nonzero on
that fibre is regular modulo every nonzero constant. First treat a polynomial with a unit
coefficient by valuation-ring content and flatness. A principal ideal in the special
fibre contains such a polynomial, and the error in lifting it is nilpotent modulo the
constant. This gives the vertical step of `mem_localSubring_of_forall_ord_nonneg`
(draft §3, `metrodisks.tex`, lines 62–80).
-/

namespace SectionConjecture

open MvPolynomial IsLocalRing

private theorem mul_has_unit_coeff {R σ : Type*} [CommRing R] [IsLocalRing R]
    (h k : MvPolynomial σ R) (hh : ∃ m, IsUnit (h.coeff m)) (hk : ∃ m, IsUnit (k.coeff m)) :
    ∃ m, IsUnit ((h * k).coeff m) := by
  let r := MvPolynomial.map (σ := σ) (residue R)
  have hn (f : MvPolynomial σ R) (hf : ∃ m, IsUnit (f.coeff m)) : r f ≠ 0 := by
    obtain ⟨m, hm⟩ := hf
    intro he
    apply (residue_ne_zero_iff_isUnit _).2 hm
    rw [← MvPolynomial.coeff_map, show MvPolynomial.map (residue R) f = 0 from he]
    rfl
  have hprod : r (h * k) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (hn h hh) (hn k hk)
  obtain ⟨m, hm⟩ := support_nonempty.mpr hprod
  refine ⟨m, (residue_ne_zero_iff_isUnit _).1 ?_⟩
  simpa only [r, coeff_map] using (mem_support_iff.mp hm)

private theorem C_dvd_of_primitive_mul {R σ : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R] (h : MvPolynomial σ R)
    (hh : ∃ m, IsUnit (h.coeff m)) (c : R) (b : MvPolynomial σ R)
    (hb : C c ∣ h * b) : C c ∣ b := by
  classical
  by_cases hb0 : b = 0
  · simp [hb0]
  obtain ⟨m, hm, hmax⟩ := b.support.exists_max_image
    (fun i ↦ (Ideal.span {b.coeff i} : Ideal R)) (support_nonempty.mpr hb0)
  have ha (i : σ →₀ ℕ) : b.coeff m ∣ b.coeff i := by
    by_cases hi : i ∈ b.support
    · exact Ideal.mem_span_singleton.mp (hmax i hi (Ideal.mem_span_singleton_self _))
    · rw [show MvPolynomial.coeff i b = 0 from MvPolynomial.notMem_support_iff.mp hi]
      exact dvd_zero _
  let a := b.coeff m
  have ha0 : a ≠ 0 := mem_support_iff.mp hm
  obtain ⟨k, hk⟩ := (C_dvd_iff_dvd_coeff _ _).mpr ha
  change b = C a * k at hk
  have hkm : k.coeff m = 1 := by
    apply mul_left_cancel₀ ha0
    rw [← coeff_C_mul, ← hk, mul_one]
  obtain ⟨i, hi⟩ := mul_has_unit_coeff h k hh ⟨m, hkm ▸ isUnit_one⟩
  have hdiv := (C_dvd_iff_dvd_coeff _ _).mp hb i
  rw [hk, ← mul_left_comm, coeff_C_mul] at hdiv
  have hca : c ∣ a := hi.dvd_mul_right.mp hdiv
  rw [hk]
  exact dvd_mul_of_dvd_left (map_dvd C hca) _

private theorem mem_map_of_mul_mem_of_quotient_regular {A S : Type*}
    [CommRing A] [CommRing S] [Algebra A S] [Module.Flat A S]
    (I : Ideal A) (a : A) (ha : IsSMulRegular (A ⧸ I) (Ideal.Quotient.mk I a))
    (b : S) (hb : algebraMap A S a * b ∈ I.map (algebraMap A S)) :
    b ∈ I.map (algebraMap A S) := by
  let J := I.map (algebraMap A S)
  have : Module.Flat (A ⧸ I) (S ⧸ J) :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toLinearEquiv
  have hr := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S ⧸ J)
    (show Ideal.Quotient.mk I a ∈ nonZeroDivisors (A ⧸ I) from
      mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ ha (hx.trans (mul_zero _).symm))
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  apply hr
  change Ideal.Quotient.mk I a • Ideal.Quotient.mk J b = Ideal.Quotient.mk I a • (0 : S ⧸ J)
  rw [smul_zero]
  rw [Ideal.Quotient.mk_smul_mk_quotient_map_quotient]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hb

/-- A polynomial with a unit coefficient can be cancelled modulo a constant in every
flat algebra over the polynomial ring of a valuation ring. -/
theorem mem_span_singleton_of_primitive_mul_mem {R S σ : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R] [CommRing S] [Algebra R S]
    [Algebra (MvPolynomial σ R) S] [IsScalarTower R (MvPolynomial σ R) S]
    [Module.Flat (MvPolynomial σ R) S] (h : MvPolynomial σ R)
    (hh : ∃ m, IsUnit (h.coeff m)) (b : S) (c : R)
    (hb : algebraMap (MvPolynomial σ R) S h * b ∈ Ideal.span {algebraMap R S c}) :
    b ∈ Ideal.span {algebraMap R S c} := by
  let B := MvPolynomial σ R
  let I : Ideal B := Ideal.span {C c}
  have hI : I.map (algebraMap B S) = Ideal.span {algebraMap R S c} := by
    change Ideal.map (algebraMap B S) (Ideal.span {C c}) = _
    rw [Ideal.map_span, Set.image_singleton, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R B S]
  rw [← hI] at hb ⊢
  refine mem_map_of_mul_mem_of_quotient_regular I h ?_ b hb
  intro x y he
  apply sub_eq_zero.mp
  have he0 : Ideal.Quotient.mk I h * (x - y) = 0 := by
    change Ideal.Quotient.mk I h * x = Ideal.Quotient.mk I h * y at he
    rwa [mul_sub, sub_eq_zero]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x - y)
  rw [← hr, ← map_mul] at he0
  rw [← hr, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact C_dvd_of_primitive_mul h hh c r
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he0))

end SectionConjecture
namespace SectionConjecture

open IsLocalRing

/-- In a standard étale algebra with integral special fibre, a nonzero principal ideal of
the special fibre contains the image of a polynomial with a unit coefficient. -/
theorem exists_isUnit_coeff_sub_mul_mem_of_isStandardEtale {R S σ : Type*}
    [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S] [Algebra (MvPolynomial σ R) S]
    [IsScalarTower R (MvPolynomial σ R) S] [Algebra.IsStandardEtale (MvPolynomial σ R) S]
    (hJ : ((maximalIdeal R).map (algebraMap R S)).IsPrime)
    {u : S} (hu : u ∉ (maximalIdeal R).map (algebraMap R S)) :
    ∃ (h : MvPolynomial σ R) (d : S), (∃ m, IsUnit (h.coeff m)) ∧
      algebraMap (MvPolynomial σ R) S h - u * d ∈ (maximalIdeal R).map (algebraMap R S) := by
  classical
  let B := MvPolynomial σ R
  let J := (maximalIdeal R).map (algebraMap R S)
  have : J.IsPrime := hJ
  let Q := S ⧸ J
  let q : S →+* Q := Ideal.Quotient.mk J
  let I : Ideal Q := Ideal.span {q u}
  let e := Ideal.Quotient.mk I
  have hint (z : Q) : ∃ v : Q, IsUnit v ∧ IsIntegral B (v * z) := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨v, hv, hvs⟩ := exists_isUnit_mul_isIntegral (R := B) s
    refine ⟨q v, hv.map q, ?_⟩
    change IsIntegral B (q v * q s)
    rw [← map_mul]
    exact IsIntegral.map (Ideal.Quotient.mkₐ B J) hvs
  by_contra h
  have he (r : B) (hr : e (algebraMap B Q r) = 0) : algebraMap B Q r = 0 := by
    obtain ⟨d', hd'⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hr)
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d'
    have hd : algebraMap B S r - u * d ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_mul, sub_eq_zero]
      exact hd'
    have hm (m : σ →₀ ℕ) : r.coeff m ∈ maximalIdeal R :=
      (mem_maximalIdeal _).mpr fun hunit ↦ h ⟨r, d, ⟨m, hunit⟩, hd⟩
    change Ideal.Quotient.mk J (algebraMap B S r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.as_sum r, map_sum]
    refine J.sum_mem fun m _ ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R B S]
    exact J.mul_mem_right _ (Ideal.mem_map_of_mem _ (hm m))
  have hinj := injective_of_forall_isIntegral hint e he
  refine hu (Ideal.Quotient.eq_zero_iff_mem.mp (hinj ?_))
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)



variable {p : ℕ} [Fact p.Prime]

/-- Every element of the special-fibre ideal is nilpotent modulo any nonzero constant. -/
theorem map_maximalIdeal_le_radical_span {S : Type} [CommRing S] [Algebra (PadicComplexInt p) S]
    {c : PadicComplexInt p} (hc : c ≠ 0) :
    (maximalIdeal (PadicComplexInt p)).map (algebraMap _ S) ≤
      (Ideal.span {algebraMap (PadicComplexInt p) S c}).radical := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  have hc' : (c : ℂ_[p]) ≠ 0 := fun h ↦ hc (Subtype.ext h)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hc')
    ((MetroSeries.mem_maximalIdeal_iff a).mp ha)
  have hdiv : (a : ℂ_[p]) ^ n / c ∈ PadicComplexInt p := by
    rw [MetroSeries.mem_iff_norm_le_one, norm_div, norm_pow]
    exact (div_le_one (norm_pos_iff.mpr hc')).mpr hn.le
  let d : PadicComplexInt p := ⟨_, hdiv⟩
  have h : a ^ n = c * d := Subtype.ext (mul_div_cancel₀ _ hc').symm
  refine ⟨n, Ideal.mem_span_singleton.mpr ⟨algebraMap _ S d, ?_⟩⟩
  rw [← map_pow, h, map_mul]

/-- The nonmembers of the ideal of a localization in a field are closed under products. -/
theorem isPrime_of_localization_eq_subring {S F : Type} [CommRing S] [Field F]
    (ι : S →+* F) (hι : Function.Injective ι) (V : Subring F) (J : Ideal S)
    (hV : ∀ g, g ∈ V ↔ ∃ a s : S, s ∉ J ∧ g * ι s = ι a) : J.IsPrime := by
  have hinv (s : S) (hs : s ∉ J) : (ι s)⁻¹ ∈ V := by
    have hs0 : ι s ≠ 0 := fun h ↦ hs (by rw [(map_eq_zero_iff ι hι).mp h]; exact J.zero_mem)
    exact (hV _).mpr ⟨1, s, hs, by rw [map_one, inv_mul_cancel₀ hs0]⟩
  constructor
  · obtain ⟨_, s, hs, _⟩ := (hV 1).mp V.one_mem
    exact fun h ↦ hs (by rw [h]; trivial)
  · intro a b hab
    by_contra! h
    have he : ι (a * b) ≠ 0 := by
      rw [map_mul, mul_ne_zero_iff, map_ne_zero_iff _ hι, map_ne_zero_iff _ hι]
      exact ⟨fun h0 ↦ h.1 (h0 ▸ J.zero_mem), fun h0 ↦ h.2 (h0 ▸ J.zero_mem)⟩
    have hv : (ι (a * b))⁻¹ ∈ V := by
      rw [map_mul, mul_inv]
      exact V.mul_mem (hinv a h.1) (hinv b h.2)
    obtain ⟨r, s, hs, eq⟩ := (hV _).mp hv
    have hsr : s = a * b * r := hι (by rw [map_mul, ← eq, mul_inv_cancel_left₀ he])
    exact hs (hsr.symm ▸ J.mul_mem_right r hab)

/-- An element nonzero in the integral special fibre of a standard étale chart is regular
modulo every nonzero constant. -/
theorem mem_span_of_mul_mem_of_isStandardEtale {S : Type} [CommRing S]
    [Algebra (PadicComplexInt p) S] [Algebra (MvPolynomial (Fin 1) (PadicComplexInt p)) S]
    [IsScalarTower (PadicComplexInt p) (MvPolynomial (Fin 1) (PadicComplexInt p)) S]
    [Algebra.IsStandardEtale (MvPolynomial (Fin 1) (PadicComplexInt p)) S]
    (hJ : ((maximalIdeal (PadicComplexInt p)).map (algebraMap _ S)).IsPrime)
    {c : PadicComplexInt p} (hc : c ≠ 0) {u : S}
    (hu : u ∉ (maximalIdeal (PadicComplexInt p)).map (algebraMap _ S)) (b : S)
    (hb : u * b ∈ Ideal.span {algebraMap (PadicComplexInt p) S c}) :
    b ∈ Ideal.span {algebraMap (PadicComplexInt p) S c} := by
  obtain ⟨h, d, hcoeff, hdiff⟩ :=
    exists_isUnit_coeff_sub_mul_mem_of_isStandardEtale (σ := Fin 1) hJ hu
  let I := Ideal.span {algebraMap (PadicComplexInt p) S c}
  let e := algebraMap (MvPolynomial (Fin 1) (PadicComplexInt p)) S h - u * d
  obtain ⟨n, hn⟩ := map_maximalIdeal_le_radical_span hc hdiff
  have he : e ^ n * b ∈ I := I.mul_mem_right b hn
  clear hn
  induction n generalizing b with
  | zero => simpa using he
  | succ n ih =>
    rw [pow_succ, mul_assoc] at he
    have hub : u * (e * b) ∈ I := by rw [mul_left_comm]; exact I.mul_mem_left e hb
    have he' := ih _ hub he
    apply mem_span_singleton_of_primitive_mul_mem h hcoeff
    have hd := I.add_mem he' (I.mul_mem_left d hb)
    have heq : e * b + d * (u * b) = algebraMap (MvPolynomial (Fin 1) (PadicComplexInt p)) S h * b := by
      unfold e
      ring
    rwa [heq] at hd

end SectionConjecture
