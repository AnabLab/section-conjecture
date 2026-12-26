import SectionConjecture.PartI.ConstantPlace
import TauCeti.FieldTheory.FunctionField.SeparablyGenerated

/-!
# Riemann–Roch spaces of conorms under an extension of the constants

Let `E/K` be a function field of one variable over an algebraically closed field `K`, `k/K` any
field extension and `L = Frac(k ⊗_K E)`. Every place `q` of `E` prolongs to a unique place `Q_q`
of `L` (`IsConstantPlace`), and the conorm of a divisor `D` of `E` is `∑ D(q) Q_q`. Its
Riemann–Roch space is `k ⊗_K L(D)`: every function of `L(Con D)` comes from `k ⊗_K E`
(`exists_algebraMap_eq_of_mem_riemannRochSpace`), and its coordinates in a basis of `k` over `K`
lie in `L(D)` (`equivFinsuppOfBasisLeft_mem_riemannRochSpace`). This is flat base change for
global sections (R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977,
Proposition III.9.3).

* At `Q_q` the order of `∑ b_i ⊗ x_i` is the least order of the `x_i` at `q`: the residue of
  `∑ b_i ⊗ x_i` is `∑ b_i x_i(q)`, which vanishes only if every `x_i(q)` does
  (`IsConstantPlace.ord_algebraMap_le`, `IsConstantPlace.ord_inc`).
* A place of `L` at which some function of `E` has a pole prolongs a place of `E`
  (`exists_isConstantPlace_of_inc_notMem`).
* An affine chart of `E` is smooth over the perfect field `K`, so its scalar extension to `k` is
  normal, with fraction field `L`. A function of `L` regular on the chart therefore comes from
  `k ⊗_K E` (`exists_algebraMap_eq_of_mem_chart`).
-/

namespace SectionConjecture.ConstantExtension

open scoped TensorProduct IntermediateField IntermediateField.algebraAdjoinAdjoin
open TauCeti (riemannRochSpace)
open TauCeti.AlgebraicGeometry (WeilDivisor)
open OAI.RingTheory.LocalAlgebra
open OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothLocalDomains.Construction

noncomputable section

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k]
  [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L]

/-- The coordinates of `w * (1 ⊗ e)` in a basis of `k` over `K` are those of `w`, times `e`. -/
theorem equivFinsuppOfBasisLeft_mul_one_tmul {ι : Type} [DecidableEq ι] (b : Module.Basis ι K k)
    (w : k ⊗[K] E) (e : E) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b (w * (1 ⊗ₜ[K] e)) i =
      TensorProduct.equivFinsuppOfBasisLeft b w i * e := by
  induction w using TensorProduct.inductionOn with
  | tmul a x =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
    simp
  | add x y hx hy => rw [add_mul, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply,
      add_mul]

/-- Distinct places of `E` have distinct prolongations. -/
theorem injective_of_forall_isConstantPlace {Q : TauCeti.Place K E → TauCeti.Place k L}
    (hQ : ∀ q, IsConstantPlace q (Q q)) : Function.Injective Q := by
  intro q₁ q₂ h
  apply TauCeti.Place.integers_injective
  ext e
  rw [← hQ q₁ e, ← hQ q₂ e, h]

/-- The coefficient of the conorm of `D` at the prolongation of `q` is the coefficient of `D`
at `q`. -/
theorem mapDomain_apply_of_forall_isConstantPlace {Q : TauCeti.Place K E → TauCeti.Place k L}
    (hQ : ∀ q, IsConstantPlace q (Q q)) (D : TauCeti.Divisor K E) (q : TauCeti.Place K E) :
    Finsupp.mapDomain Q D (Q q) = D q :=
  Finsupp.mapDomain_apply_of_injective (injective_of_forall_isConstantPlace hQ) D q

variable [IsScalarTower k (k ⊗[K] E) L]

namespace IsConstantPlace

variable {q : TauCeti.Place K E} {Q : TauCeti.Place k L}

/-- If every `x_i` is regular at `q` and one of them is a unit there, then `∑ b_i ⊗ x_i` is a unit
at the prolongation: its residue is `∑ b_i x_i(q) ≠ 0`. -/
theorem valuation_algebraMap_eq_one (hQ : IsConstantPlace q Q) (hq : q.degree = 1)
    {ι : Type} [DecidableEq ι] (b : Module.Basis ι K k) {w : k ⊗[K] E}
    (hw : ∀ i, TensorProduct.equivFinsuppOfBasisLeft b w i ∈ q.integers) {j : ι}
    (hj : q.valuation (TensorProduct.equivFinsuppOfBasisLeft b w j) = 1) :
    Q.valuation (algebraMap (k ⊗[K] E) L w) = 1 := by
  set c := TensorProduct.equivFinsuppOfBasisLeft b w with hc
  let w₀ : k ⊗[K] q.integers := ∑ i ∈ c.support, b i ⊗ₜ[K] (⟨c i, hw i⟩ : q.integers)
  have hw₀ : constantIntegerMap k L q w₀ = algebraMap (k ⊗[K] E) L w := by
    have hsum : w = ∑ i ∈ c.support, b i ⊗ₜ[K] c i := by
      rw [← Finsupp.sum, ← TensorProduct.equivFinsuppOfBasisLeft_symm_apply, hc,
        LinearEquiv.symm_apply_apply]
    rw [hsum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  have hjs : j ∈ c.support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    rw [h0, map_zero] at hj
    exact zero_ne_one hj
  have hev : constantEval k q hq w₀ ≠ 0 := by
    intro h0
    simp only [w₀, map_sum, constantEval_tmul] at h0
    have h1 : ∑ i ∈ c.support, constantResidue q hq ⟨c i, hw i⟩ • b i = 0 := by
      rw [← h0]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, mul_comm]
    have h2 := linearIndependent_iff'.mp b.linearIndependent c.support _ h1 j hjs
    have h3 : IsLocalRing.residue q.integers ⟨c j, hw j⟩ = 0 := by
      rw [← IsLocalRing.ResidueField.algebraMap_eq]
      have h4 := congrArg (q.residueFieldEquivOfDegreeEqOne hq) h2
      rw [map_zero] at h4
      rw [← h4]
      simp [constantResidue]
    rw [q.residue_eq_zero_iff_valuation_lt_one] at h3
    exact (ne_of_lt h3) hj
  have hunit : IsUnit (⟨constantIntegerMap k L q w₀, hQ.mem_integers w₀⟩ : Q.integers) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hQ.residue_eq hq w₀]
    exact (map_ne_zero _).mpr hev
  rw [Q.isUnit_iff_valuation_eq_one] at hunit
  rw [← hw₀]
  exact hunit

omit [IsScalarTower k (k ⊗[K] E) L] in
/-- At the prolongation, the order of a function of `E` is its order at `q` times the order of
a prime element of `q`. -/
theorem ord_inc_eq_mul (hQ : IsConstantPlace q Q) {t : E} (ht : q.ord t = 1) (x : E) :
    Q.ord (inc (K := K) k L x) = q.ord x * Q.ord (inc (K := K) k L t) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  obtain ⟨u, hu0, hu, hxu⟩ : ∃ u : E, u ≠ 0 ∧ q.ord u = 0 ∧ x = u * t ^ q.ord x := by
    refine ⟨x * t ^ (-q.ord x), mul_ne_zero hx (zpow_ne_zero _ ht0), ?_, ?_⟩
    · rw [q.ord_mul hx (zpow_ne_zero _ ht0), q.ord_zpow, ht]
      ring
    · rw [mul_assoc, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero, mul_one]
  have h1 := Q.mem_integers_iff_ord_nonneg.mp ((hQ u).mpr
    (q.mem_integers_iff_ord_nonneg.mpr hu.ge))
  have h2 := Q.mem_integers_iff_ord_nonneg.mp ((hQ u⁻¹).mpr
    (q.mem_integers_iff_ord_nonneg.mpr (by rw [q.ord_inv, hu, neg_zero])))
  rw [map_inv₀, Q.ord_inv] at h2
  conv_lhs => rw [hxu]
  rw [map_mul, map_zpow₀, Q.ord_mul ((map_ne_zero _).mpr hu0)
    (zpow_ne_zero _ ((map_ne_zero _).mpr ht0)), Q.ord_zpow]
  omega

/-- At the prolongation, the order of `∑ b_i ⊗ x_i ≠ 0` is the least order of the `x_i ≠ 0` at
`q`, times the order of a prime element of `q`. -/
theorem exists_ord_algebraMap_eq (hQ : IsConstantPlace q Q) (hq : q.degree = 1)
    {ι : Type} [DecidableEq ι] (b : Module.Basis ι K k) {t : E} (ht : q.ord t = 1)
    {w : k ⊗[K] E} (hw : w ≠ 0) :
    ∃ m : ℤ, (∀ i, TensorProduct.equivFinsuppOfBasisLeft b w i ≠ 0 →
        m ≤ q.ord (TensorProduct.equivFinsuppOfBasisLeft b w i)) ∧
      Q.ord (algebraMap (k ⊗[K] E) L w) = m * Q.ord (inc (K := K) k L t) := by
  set c := TensorProduct.equivFinsuppOfBasisLeft b w with hc
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hc0 : c ≠ 0 := (LinearEquiv.map_ne_zero_iff _).mpr hw
  obtain ⟨j, hj, hmin⟩ := c.support.exists_min_image (fun i ↦ q.ord (c i))
    (Finsupp.support_nonempty_iff.mpr hc0)
  refine ⟨q.ord (c j), fun i hi ↦ hmin i (Finsupp.mem_support_iff.mpr hi), ?_⟩
  have hj0 : c j ≠ 0 := Finsupp.mem_support_iff.mp hj
  set m := q.ord (c j) with hm
  have hc' (i : ι) : TensorProduct.equivFinsuppOfBasisLeft b (w * (1 ⊗ₜ[K] (t ^ (-m)))) i =
      c i * t ^ (-m) :=
    equivFinsuppOfBasisLeft_mul_one_tmul b w _ i
  have hw' : ∀ i, TensorProduct.equivFinsuppOfBasisLeft b (w * (1 ⊗ₜ[K] (t ^ (-m)))) i ∈
      q.integers := by
    intro i
    rw [hc']
    rcases eq_or_ne (c i) 0 with h0 | h0
    · rw [h0, zero_mul]
      exact zero_mem _
    rw [q.mem_integers_iff_ord_nonneg, q.ord_mul h0 (zpow_ne_zero _ ht0), q.ord_zpow, ht]
    have := hmin i (Finsupp.mem_support_iff.mpr h0)
    linarith
  have hj' : q.valuation (TensorProduct.equivFinsuppOfBasisLeft b (w * (1 ⊗ₜ[K] (t ^ (-m)))) j)
      = 1 := by
    rw [hc', q.valuation_eq_exp_neg_ord (mul_ne_zero hj0 (zpow_ne_zero _ ht0)),
      q.ord_mul hj0 (zpow_ne_zero _ ht0), q.ord_zpow, ht, ← hm]
    simp
  have hv := valuation_algebraMap_eq_one hQ hq b hw' hj'
  have hne : algebraMap (k ⊗[K] E) L (w * (1 ⊗ₜ[K] (t ^ (-m)))) ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact zero_ne_one hv
  have hord : Q.ord (algebraMap (k ⊗[K] E) L (w * (1 ⊗ₜ[K] (t ^ (-m))))) = 0 := by
    rw [Q.ord_def, hv]
    simp
  have hww : algebraMap (k ⊗[K] E) L w =
      algebraMap (k ⊗[K] E) L (w * (1 ⊗ₜ[K] (t ^ (-m)))) * inc (K := K) k L t ^ m := by
    rw [← map_zpow₀, map_mul, mul_assoc]
    change _ = algebraMap (k ⊗[K] E) L w * (algebraMap (k ⊗[K] E) L (1 ⊗ₜ[K] (t ^ (-m))) *
      algebraMap (k ⊗[K] E) L (1 ⊗ₜ[K] (t ^ m)))
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← zpow_add₀ ht0,
      neg_add_cancel, zpow_zero, ← Algebra.TensorProduct.one_def, map_one, mul_one]
  rw [hww, Q.ord_mul hne (zpow_ne_zero _ ((map_ne_zero _).mpr ht0)), hord, Q.ord_zpow,
    zero_add]

variable [IsFractionRing (k ⊗[K] E) L]

/-- The prolongation of a rational place is unramified: a prime element of `q` stays prime. -/
theorem ord_inc_eq_one (hQ : IsConstantPlace q Q) (hq : q.degree = 1) {t : E}
    (ht : q.ord t = 1) : Q.ord (inc (K := K) k L t) = 1 := by
  classical
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hpos : 0 < Q.ord (inc (K := K) k L t) := by
    have h1 : q.valuation t < 1 :=
      (q.valuation_lt_one_iff_ord_pos ht0).mpr (by rw [ht]; exact one_pos)
    exact (Q.valuation_lt_one_iff_ord_pos ((map_ne_zero _).mpr ht0)).mp
      ((hQ.valuation_lt_one_iff t).mpr h1)
  obtain ⟨π, hπ0, hπ⟩ := Q.exists_ne_zero_ord_eq 1
  obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (k ⊗[K] E) π
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hπ0
  let b := Module.Free.chooseBasis K k
  obtain ⟨ma, -, hma⟩ := hQ.exists_ord_algebraMap_eq hq b ht ha0
  obtain ⟨md, -, hmd⟩ := hQ.exists_ord_algebraMap_eq hq b ht hd0
  rw [Q.ord_div ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha0)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd0), hma, hmd, ← sub_mul] at hπ
  exact Int.eq_one_of_mul_eq_one_left hpos.le hπ

/-- The prolongation of a rational place does not change the orders of functions of `E`. -/
theorem ord_inc (hQ : IsConstantPlace q Q) (hq : q.degree = 1) (x : E) :
    Q.ord (inc (K := K) k L x) = q.ord x := by
  obtain ⟨t, -, ht⟩ := q.exists_ne_zero_ord_eq 1
  rw [hQ.ord_inc_eq_mul ht, hQ.ord_inc_eq_one hq ht, mul_one]

/-- At the prolongation, the order of `∑ b_i ⊗ x_i` is at most the order at `q` of each
`x_i ≠ 0`. -/
theorem ord_algebraMap_le (hQ : IsConstantPlace q Q) (hq : q.degree = 1)
    {ι : Type} [DecidableEq ι] (b : Module.Basis ι K k) {w : k ⊗[K] E} {i : ι}
    (hi : TensorProduct.equivFinsuppOfBasisLeft b w i ≠ 0) :
    Q.ord (algebraMap (k ⊗[K] E) L w) ≤ q.ord (TensorProduct.equivFinsuppOfBasisLeft b w i) := by
  obtain ⟨t, -, ht⟩ := q.exists_ne_zero_ord_eq 1
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hi
  obtain ⟨m, hm, hord⟩ := hQ.exists_ord_algebraMap_eq hq b ht hw
  rw [hord, hQ.ord_inc_eq_one hq ht, mul_one]
  exact hm i hi

end IsConstantPlace

/-- A place of `L` at which some function of `E` has a pole prolongs a place of `E`. -/
theorem exists_isConstantPlace_of_inc_notMem (hE : TauCeti.IsFunctionField K E)
    (P : TauCeti.Place k L) {x : E} (hx : inc (K := K) k L x ∉ P.integers) :
    ∃ q : TauCeti.Place K E, IsConstantPlace q P := by
  let A := P.integers.comap (inc (K := K) (E := E) k L)
  have hk (c : K) : algebraMap K E c ∈ A := by
    change inc (K := K) k L (algebraMap K E c) ∈ P.integers
    have h : inc (K := K) k L (algebraMap K E c) = algebraMap k L (algebraMap K k c) := by
      change algebraMap (k ⊗[K] E) L (Algebra.TensorProduct.includeRight (algebraMap K E c)) = _
      rw [Algebra.TensorProduct.includeRight.commutes, IsScalarTower.algebraMap_apply K k
        (k ⊗[K] E), ← IsScalarTower.algebraMap_apply k (k ⊗[K] E) L]
    rw [h]
    exact P.algebraMap_mem_integers _
  have hA : A ≠ ⊤ := by
    intro h
    exact hx (show x ∈ A from h ▸ ValuationSubring.mem_top x)
  exact ⟨TauCeti.Place.ofValuationSubring hE hk hA, fun y ↦ by
    rw [TauCeti.Place.integers_ofValuationSubring]
    rfl⟩

omit [IsScalarTower k (k ⊗[K] E) L] in
/-- A Dedekind domain of finite type over a perfect field is smooth over it: its local rings are
regular. A copy of the private `smooth` of `PartI/ConstantCharts.lean`, over a perfect field. -/
private theorem smooth_of_perfectField [PerfectField K] (A : Type) [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsDedekindDomain A] : Algebra.Smooth K A := by
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_of_forall fun p ↦ ?_), this⟩
  exact (regular_iff_formallySmooth K (Localization.AtPrime p.asIdeal)).mp inferInstance

omit [IsScalarTower k (k ⊗[K] E) L] in
/-- If `S` is a localization of the domain `R` and `R → S` is injective, then a fraction field of
`S` is one of `R`. A copy of the private `fraction_tower` of `PartI/ConstantCharts.lean`. -/
private theorem isFractionRing_of_tower {R S : Type} [CommRing R] [CommRing S] [IsDomain R]
    [IsDomain S] [Algebra R S] [Algebra R L] [Algebra S L] [IsScalarTower R S L]
    (M : Submonoid R) [IsLocalization M S] [IsFractionRing S L]
    (hi : Function.Injective (algebraMap R S)) : IsFractionRing R L := by
  have h := IsLocalization.localization_localization_isLocalization_of_has_all_units
    M (nonZeroDivisors S) L (fun _ hx ↦ hx.mem_nonZeroDivisors)
  have he : (nonZeroDivisors S).comap (algebraMap R S) = nonZeroDivisors R := by
    ext x
    simp [mem_nonZeroDivisors_iff_ne_zero, map_eq_zero_iff _ hi]
  rwa [he] at h

variable [IsFractionRing (k ⊗[K] E) L]

/-- **The scalar extension of an affine chart is normal.** Over a perfect field `K`, the integral
closure `A` of `K[x]` in `E`, for a separating element `x`, is smooth over `K`, so `k ⊗_K A` is
integrally closed, with fraction field `L`. Hence a function of `L` integral over `k[x]` comes
from `k ⊗_K A`. This is `lift_regular` over a perfect field instead of one of characteristic
zero, with the same proof. -/
theorem exists_algebraMap_eq_of_mem_chart [PerfectField K] (hE : TauCeti.IsFunctionField K E)
    {x : E} (hx : Transcendental K x) [Algebra.IsSeparable K⟮x⟯ E] {y : L}
    (hy : y ∈ chart k (inc (K := K) k L x)) :
    ∃ w : k ⊗[K] E, algebraMap (k ⊗[K] E) L w = y := by
  have : FiniteDimensional K⟮x⟯ E := hE.finiteDimensional_adjoin hx
  have : IsPrincipalIdealRing (Algebra.adjoin K {x}) :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental K x hx).surjective
  have : IsDedekindDomain (chart K x) :=
    integralClosure.isDedekindDomain (Algebra.adjoin K {x}) K⟮x⟯ E
  have : IsFractionRing (chart K x) E :=
    integralClosure.isFractionRing_of_finite_extension K⟮x⟯ E
  let R := Algebra.adjoin K {x}
  have : Algebra.FiniteType K R := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  have : Module.Finite R (integralClosure R E) :=
    IsIntegralClosure.finite R K⟮x⟯ E (integralClosure R E)
  have : Algebra.FiniteType K (chart K x) :=
    Algebra.FiniteType.trans (R := K) (S := R) (A := integralClosure R E)
      inferInstance inferInstance
  have hxA : x ∈ chart K x :=
    (integralClosure (Algebra.adjoin K {x}) E).algebraMap_mem
      ⟨x, Algebra.self_mem_adjoin_singleton K x⟩
  set A := chart K x
  let f : k ⊗[K] A →ₐ[k] k ⊗[K] E := Algebra.TensorProduct.map (AlgHom.id k k) A.val
  have hf : Function.Injective f := TensorProduct.map_injective_of_flat_flat
    (AlgHom.id K k).toLinearMap A.val.toLinearMap Function.injective_id Subtype.val_injective
  let : Algebra (k ⊗[K] A) (k ⊗[K] E) := f.toAlgebra
  have : IsScalarTower k (k ⊗[K] A) (k ⊗[K] E) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (f.commutes a).symm
  let : Algebra (k ⊗[K] A) L := ((algebraMap (k ⊗[K] E) L).comp f.toRingHom).toAlgebra
  have : IsScalarTower (k ⊗[K] A) (k ⊗[K] E) L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k (k ⊗[K] A) L := IsScalarTower.to₁₂₄ k (k ⊗[K] A) (k ⊗[K] E) L
  have : IsDomain (k ⊗[K] E) :=
    (IsFractionRing.injective (k ⊗[K] E) L).isDomain (algebraMap (k ⊗[K] E) L)
  have : IsDomain (k ⊗[K] A) := hf.isDomain f.toRingHom
  have hloc := IsLocalization.tensorProduct_tensorProduct_right K k (nonZeroDivisors A) E
    (by ext a; rfl)
  have : IsFractionRing (k ⊗[K] A) L := isFractionRing_of_tower
    ((nonZeroDivisors A).map (Algebra.TensorProduct.includeRight (R := K) (A := k))) hf
  have := smooth_of_perfectField (K := K) A
  have := smooth_field_domain_isIntegrallyClosed k (k ⊗[K] A)
  let g := IsScalarTower.toAlgHom k (k ⊗[K] A) L
  have hle : Algebra.adjoin k {inc (K := K) k L x} ≤ g.range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨1 ⊗ₜ[K] (⟨x, hxA⟩ : A), rfl⟩)
  let r := (Algebra.adjoin k {inc (K := K) k L x}).val
  let e := AlgEquiv.ofInjective g (IsFractionRing.injective _ _)
  let h := e.symm.toAlgHom.comp (Subalgebra.inclusion hle)
  have he : (algebraMap (k ⊗[K] A) L).comp h.toRingHom = (RingHom.id L).comp r.toRingHom := by
    ext z
    exact congrArg Subtype.val (e.apply_symm_apply (Subalgebra.inclusion hle z))
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.map_of_comp_eq _ _ he (show IsIntegral _ y from hy))
  exact ⟨f z, hz⟩

omit [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L] in
/-- A nonzero function of `E` whose order at every place where `x` has no pole is at least the
coefficient of `D` there. -/
theorem exists_le_ord (hdeg : ∀ q : TauCeti.Place K E, q.degree = 1) {x : E}
    (hx : Transcendental K x) (D : TauCeti.Divisor K E) :
    ∃ h : E, h ≠ 0 ∧ ∀ q : TauCeti.Place K E, x ∈ q.integers → D q ≤ q.ord h := by
  classical
  have hc (q : TauCeti.Place K E) :
      ∃ c : K, x ∈ q.integers → q.valuation (x - algebraMap K E c) < 1 := by
    by_cases hxq : x ∈ q.integers
    · obtain ⟨c, hc⟩ := q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp (hdeg q) x hxq
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ absurd h hxq⟩
  choose c hc using hc
  have hne (q : TauCeti.Place K E) : x - algebraMap K E (c q) ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    exact hx (h0 ▸ isAlgebraic_algebraMap (c q))
  refine ⟨∏ p ∈ D.support, (x - algebraMap K E (c p)) ^ (D p).toNat,
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (hne p), fun q hxq ↦ ?_⟩
  rw [q.ord_prod _ fun p _ ↦ pow_ne_zero _ (hne p)]
  have hnn (p : TauCeti.Place K E) : 0 ≤ q.ord ((x - algebraMap K E (c p)) ^ (D p).toNat) := by
    rw [q.ord_pow]
    refine mul_nonneg (Int.natCast_nonneg _) ?_
    rw [← q.mem_integers_iff_ord_nonneg]
    exact sub_mem hxq (q.algebraMap_mem_integers _)
  by_cases hq : q ∈ D.support
  · rw [← Finset.add_sum_erase _ _ hq]
    have h1 : D q ≤ q.ord ((x - algebraMap K E (c q)) ^ (D q).toNat) := by
      rw [q.ord_pow]
      have h2 : 0 < q.ord (x - algebraMap K E (c q)) :=
        (q.valuation_lt_one_iff_ord_pos (hne q)).mp (hc q hxq)
      calc D q ≤ ((D q).toNat : ℤ) := Int.self_le_toNat (D q)
        _ ≤ ((D q).toNat : ℤ) * q.ord (x - algebraMap K E (c q)) :=
          le_mul_of_one_le_right (Int.natCast_nonneg _) h2
    have h3 := Finset.sum_nonneg fun p (_ : p ∈ D.support.erase q) ↦ hnn p
    linarith
  · rw [Finsupp.notMem_support_iff.mp hq]
    exact Finset.sum_nonneg fun p _ ↦ hnn p

variable [IsAlgClosed K]

/-- **Functions of `L(Con D)` come from `k ⊗_K E`.** Multiply by a function of `E` that clears the
poles allowed by `D` on the chart of a separating element `x`; the product is regular wherever
`x` is, and so comes from `k ⊗_K E` (`exists_algebraMap_eq_of_mem_chart`). -/
theorem exists_algebraMap_eq_of_mem_riemannRochSpace (hE : TauCeti.IsFunctionField K E)
    (hL : TauCeti.IsFunctionField k L) {Q : TauCeti.Place K E → TauCeti.Place k L}
    (hQ : ∀ q, IsConstantPlace q (Q q)) {D : TauCeti.Divisor K E} {z : L}
    (hz : z ∈ riemannRochSpace (Finsupp.mapDomain Q D)) :
    ∃ w : k ⊗[K] E, algebraMap (k ⊗[K] E) L w = z := by
  have hdeg (q : TauCeti.Place K E) : q.degree = 1 :=
    q.degree_eq_one_of_isAlgClosed_of_isFunctionField hE
  obtain ⟨x, hx, hsep⟩ := hE.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  obtain ⟨h, h0, hh⟩ := exists_le_ord hdeg hx D
  have hy : inc (K := K) k L h * z ∈ chart k (inc (K := K) k L x) := by
    rw [chart, TauCeti.restrictScalars_integralClosure_eq_holomorphyRing hL,
      TauCeti.mem_holomorphyRing_iff]
    intro P hP
    have hxP : inc (K := K) k L x ∈ P.integers := P.adjoin_le_integers_iff.mp hP
    by_cases hall : ∀ e : E, inc (K := K) k L e ∈ P.integers
    · have hP0 : Finsupp.mapDomain Q D P = 0 := by
        refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨q, rfl⟩
        obtain ⟨e, he⟩ : ∃ e : E, e ∉ q.integers := by
          by_contra! hcon
          exact q.integers_ne_top (eq_top_iff.mpr fun e _ ↦ hcon e)
        exact he ((hQ q e).mp (hall e))
      have hzP := TauCeti.mem_riemannRochSpace_iff.mp hz P
      rw [WeilDivisor.coeff, hP0, WithZero.exp_zero] at hzP
      exact mul_mem (hall h) hzP
    · simp only [not_forall] at hall
      obtain ⟨e, he⟩ := hall
      obtain ⟨q, hq⟩ := exists_isConstantPlace_of_inc_notMem hE P he
      obtain rfl : Q q = P := IsConstantPlace.eq (hdeg q) (hQ q) hq
      have hxq : x ∈ q.integers := (hQ q x).mp hxP
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [mul_zero]
        exact zero_mem _
      rw [TauCeti.Place.mem_integers_iff_ord_nonneg,
        (Q q).ord_mul ((map_ne_zero _).mpr h0) hz0, (hQ q).ord_inc (hdeg q)]
      have h1 := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz (Q q)
      rw [WeilDivisor.coeff, mapDomain_apply_of_forall_isConstantPlace hQ] at h1
      have h2 := hh q hxq
      linarith
  obtain ⟨w, hw⟩ := exists_algebraMap_eq_of_mem_chart hE hx hy
  refine ⟨w * (1 ⊗ₜ[K] h⁻¹), ?_⟩
  rw [map_mul, hw]
  change inc (K := K) k L h * z * inc (K := K) k L h⁻¹ = z
  rw [map_inv₀, mul_comm, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).mpr h0), one_mul]

/-- **The coordinates of a function of `L(Con D)` lie in `L(D)`**, for any basis of `k` over `K`:
at the prolongation of `q`, the order of `∑ b_i ⊗ x_i` is the least order of the `x_i` at `q`. -/
theorem equivFinsuppOfBasisLeft_mem_riemannRochSpace (hE : TauCeti.IsFunctionField K E)
    {Q : TauCeti.Place K E → TauCeti.Place k L} (hQ : ∀ q, IsConstantPlace q (Q q))
    {D : TauCeti.Divisor K E} {ι : Type} [DecidableEq ι] (b : Module.Basis ι K k)
    {w : k ⊗[K] E} (hw : algebraMap (k ⊗[K] E) L w ∈ riemannRochSpace (Finsupp.mapDomain Q D))
    (i : ι) : TensorProduct.equivFinsuppOfBasisLeft b w i ∈ riemannRochSpace D := by
  rcases eq_or_ne (TensorProduct.equivFinsuppOfBasisLeft b w i) 0 with h0 | h0
  · rw [h0]
    exact zero_mem _
  have hw0 : algebraMap (k ⊗[K] E) L w ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
    rintro rfl
    simp at h0
  rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord h0]
  intro q
  have h1 := (TauCeti.mem_riemannRochSpace_iff_neg_le_ord hw0).mp hw (Q q)
  rw [WeilDivisor.coeff, mapDomain_apply_of_forall_isConstantPlace hQ] at h1
  have h2 := (hQ q).ord_algebraMap_le (q.degree_eq_one_of_isAlgClosed_of_isFunctionField hE) b h0
  rw [WeilDivisor.coeff]
  linarith

/-- If the Riemann–Roch space of the conorm of `D` is nonzero, then so is that of `D`. -/
theorem exists_ne_zero_mem_riemannRochSpace (hE : TauCeti.IsFunctionField K E)
    (hL : TauCeti.IsFunctionField k L) {Q : TauCeti.Place K E → TauCeti.Place k L}
    (hQ : ∀ q, IsConstantPlace q (Q q)) {D : TauCeti.Divisor K E} {z : L}
    (hz : z ∈ riemannRochSpace (Finsupp.mapDomain Q D)) (hz0 : z ≠ 0) :
    ∃ g : E, g ≠ 0 ∧ g ∈ riemannRochSpace D := by
  classical
  obtain ⟨w, rfl⟩ := exists_algebraMap_eq_of_mem_riemannRochSpace hE hL hQ hz
  let b := Module.Free.chooseBasis K k
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hz0
  obtain ⟨i, hi⟩ : ∃ i, TensorProduct.equivFinsuppOfBasisLeft b w i ≠ 0 := by
    by_contra! h
    exact hw ((LinearEquiv.map_eq_zero_iff _).mp (Finsupp.ext h))
  exact ⟨_, hi, equivFinsuppOfBasisLeft_mem_riemannRochSpace hE hQ b hz i⟩

end

end SectionConjecture.ConstantExtension
