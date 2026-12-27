import SectionConjecture.Curves.Pi1
import SectionConjecture.Curves.TauCetiPlaces
import SectionConjecture.PartI.MetroDimension
import SectionConjecture.Standard.LichtenbaumIndex
import SectionConjecture.Standard.SectionNeighbourhood
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# The index of a p-adic curve whose fundamental group splits

The index of a curve is the greatest common divisor of the degrees of its divisors, that is, the
positive generator of the subgroup of `ℤ` formed by these degrees.
-/

namespace SectionConjecture.Standard

/-- A divisor over a finite extension of function fields has the same degree as its pushforward
by restriction of places, with each coefficient multiplied by the residue-field degree.
This gives the descent of degrees for the finite neighbourhood in Stix, *On the period-index
problem in light of the section conjecture*, Theorem 15 (§5.3), arXiv:0802.4125. -/
theorem exists_divisor_deg_eq_of_finiteExtension {k F E : Type} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E]
    (D : Divisor k E) : ∃ A : Divisor k F, A.deg = D.deg := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp only [← Divisor.degHom_apply, map_zero]⟩
  | add D₁ D₂ ih₁ ih₂ =>
    obtain ⟨A₁, h₁⟩ := ih₁
    obtain ⟨A₂, h₂⟩ := ih₂
    exact ⟨A₁ + A₂, by rw [Divisor.deg_add, Divisor.deg_add, h₁, h₂]⟩
  | single P n =>
    let P' := Place.tauCetiEquiv (AlgEquiv.refl : E ≃ₐ[k] E) P
    let Q := P'.restrict k F
    let Q₀ := (Place.tauCetiEquiv (AlgEquiv.refl : F ≃ₐ[k] F)).symm Q
    let f := TauCeti.Place.relativeDegree k F P'
    have hQ : Q.degree = Q₀.degree := by
      simpa only [Q₀, Equiv.apply_symm_apply] using
        Place.degree_tauCetiEquiv (AlgEquiv.refl : F ≃ₐ[k] F) Q₀
    have hP : P.degree = Q₀.degree * f := calc
      P.degree = P'.degree := (Place.degree_tauCetiEquiv _ P).symm
      _ = Q.degree * f := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree k F P'
      _ = Q₀.degree * f := by rw [hQ]
    refine ⟨Finsupp.single Q₀ (n * (f : ℤ)), ?_⟩
    rw [Divisor.deg_single, Divisor.deg_single, hP, Nat.cast_mul]
    ac_rfl

section Neighbourhood

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The even-degree cover step in Stix, arXiv:0802.4125, Theorem 15 (§5.3).
The level-one abelian cover for the prime 2 is a neighbourhood of the section and has odd
genus by Riemann–Hurwitz. Its degree is `2 ^ (2 * g)` with `g > 0`. -/
theorem exists_odd_genus_neighbourhood [CharZero k] (hF : IsCurveFunctionField k F)
    (hg : 0 < genus k F) (s : GaloisSection k F) :
    ∃ E : IntermediateField F (Ω F), FiniteDimensional F E ∧ IsCurveFunctionField k E ∧
      Odd (genus k E) ∧ Nonempty (GaloisSection k E) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hres (g : GK k F) : pi1Res k F (s.toHom g) = g := by
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (s.toHom g)
    rw [← hσ]
    exact s.isSection g σ hσ
  have hab (g h : GK k F) :
      s.toHom (g * h) * (s.toHom g * s.toHom h)⁻¹ ∈ abelianLevel k F 2 1 := by
    rw [map_mul, mul_inv_cancel]
    exact one_mem _
  let H : OpenSubgroup (Pi1 k F) :=
    ⟨coverSubgroup s.toHom 2 1,
      isOpen_coverSubgroup hF s.toHom s.toHom.continuous_toFun hres 2 1 hab⟩
  obtain ⟨hE, hsection⟩ :=
    exists_section_of_openSubgroup hF s H (mem_coverSubgroup s.toHom 2 1)
  refine ⟨coverField s.toHom 2 1, finiteDimensional_fixedField_open_preimage H, hE, ?_, hsection⟩
  apply (Int.odd_coe_nat _).mp
  rw [genus_coverField hF s.toHom s.toHom.continuous_toFun hres 2 1 hab]
  have hpow : Even ((2 : ℤ) ^ (2 * genus k F * 1)) :=
    (show Even (2 : ℤ) from ⟨1, by norm_num⟩).pow_of_ne_zero (by omega)
  exact (hpow.mul_left _).one_add

end Neighbourhood

/-- The numerical step of Stix, Theorem 15. For odd genus and odd `p`, the integer
`p ^ n + 1 - g` rules out a factor of two in the index. -/
theorem exists_eq_prime_pow_of_odd_genus {p i n g : ℕ} (hp : p.Prime) (hg : Odd g)
    (h₂ : i ∣ 2 * p ^ n) (h₁ : (i : ℤ) ∣ (p : ℤ) ^ n + 1 - g) :
    ∃ m : ℕ, i = p ^ m := by
  suffices i ∣ p ^ (n + 1) by
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp this
    exact ⟨m, hm⟩
  rcases hp.eq_two_or_odd' with rfl | ho
  · rwa [pow_succ']
  have hi : Odd i := by
    by_contra he
    have h := dvd_trans (show (2 : ℤ) ∣ (i : ℤ) by exact_mod_cast
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he))) h₁
    have hodd : Odd (p ^ n) := ho.pow
    rw [← Nat.cast_pow] at h
    rw [Nat.odd_iff] at hg hodd
    omega
  exact dvd_trans ((Nat.coprime_two_right.mpr hi).dvd_of_dvd_mul_left h₂)
    (pow_dvd_pow p (Nat.le_succ n))

/-- Stix, Theorem 15, after passing to an odd-genus neighbourhood. -/
theorem exists_divisor_prime_pow_of_odd_genus (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [CharZero k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] {F : Type} [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : Odd (genus k F)) (s : GaloisSection k F) :
    ∃ (m : ℕ) (A : Divisor k F), A.deg = (p : ℤ) ^ m := by
  obtain ⟨n, hn⟩ := exists_period_eq_prime_pow_of_section p hF s
  obtain ⟨i, hi⟩ := exists_curveIndex k F
  have h := index_dvd_period_add_one_sub_genus p hF hi hn
  have h₂ := hi.dvd_two_mul_of_dvd_add_one_sub_genus hF h
  rw [Nat.cast_pow] at h
  obtain ⟨m, hm⟩ := exists_eq_prime_pow_of_odd_genus Fact.out hg h₂ h
  obtain ⟨A, hA⟩ := hi.1
  exact ⟨m, A, by rw [hA, hm, Nat.cast_pow]⟩

/-- **Standard result.** J. Stix, *On the period-index problem in light of the section
conjecture*, Amer. J. Math. 132 (2010), 157–180 (arXiv:0802.4125), Theorem 15 (§5.3): let `X` be
a smooth projective curve of genus `g > 0` over a finite extension `k` of `ℚ_p` such that
`π₁(X/k)` splits. Then the index of `X` is a power of `p`. In other words, for some `n` there is a
divisor of degree `p ^ n`, and `p ^ n` divides the degree of every divisor.

The genus must be positive: for `p` odd, a conic without rational points has `π₁(X) = G_k`, which
splits, and index `2`.

The proof of the source: by the section, the Brauer obstruction vanishes on torsion classes
(Proposition 12), so by Mattuck's theorem `Br⁰(X/k) = Pic⁰_X(k)/Pic⁰(X)` is a `p`-group. Its order
is the period (Theorem 9; S. Lichtenbaum, *Duality theorems for curves over p-adic fields*,
Invent. Math. 7 (1969), Theorem 3), so that is a power of `p` (Corollary 14). As `Br(X/k)`, of
order the index, embeds in `Br(X'/k)` for a finite étale cover `X'`, one may pass to an `X'` of even
degree to which the section lifts. Its genus is odd, and Lichtenbaum's relations between period,
index and genus (Theorem 10; loc. cit., Theorem 7) show that its index is a power of `p`.

Here we use the abelian cover modulo two and push forward a divisor of prime-power degree
from the cover to the original curve. -/
theorem exists_index_eq_prime_pow_of_section (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 0 < genus k F) (s : GaloisSection k F) :
    ∃ n : ℕ, (∃ A : Divisor k F, A.deg = (p : ℤ) ^ n) ∧
      ∀ A : Divisor k F, (p : ℤ) ^ n ∣ A.deg := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨E, hfin, hE, hodd, ⟨t⟩⟩ := exists_odd_genus_neighbourhood hF hg s
  obtain ⟨m, D, hD⟩ := exists_divisor_prime_pow_of_odd_genus p hE hodd t
  obtain ⟨B, hB⟩ := exists_divisor_deg_eq_of_finiteExtension (F := F) D
  obtain ⟨i, hi⟩ := exists_curveIndex k F
  have h := hi.2 B
  rw [hB, hD] at h
  obtain ⟨n, -, rfl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (show i ∣ p ^ m by exact_mod_cast h)
  exact ⟨n, by simpa only [Nat.cast_pow, IsCurveIndex] using hi⟩

end SectionConjecture.Standard
