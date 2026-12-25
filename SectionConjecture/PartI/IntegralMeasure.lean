import Mathlib.Data.Nat.Find
import Mathlib.RepresentationTheory.Basic
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Integral measures on a profinite group

In draft §4, Proposition 4.4 (`prop:splitrank`) and §5, Lemma 5.2 (`lem:approx`),
the completed group ring is the inverse limit of the group rings of the open
normal quotients. We use `TauCeti.completedGroupAlgebra` with its topology,
the projections `proj` and the point masses `of`. In particular the left and
right translations are multiplication on the corresponding side by a point
mass. See also §5, `eq:diffprod`, for the use of right translation.
-/

namespace SectionConjecture.PartI

open TauCeti
open TauCeti.completedGroupAlgebra (of proj)

/-- The integral measures `ℤ_p[[Γ]]` of draft §§4–5. -/
abbrev IntegralMeasure (p : ℕ) [Fact p.Prime] (Γ : Type*) [Group Γ] [TopologicalSpace Γ] :=
  completedGroupAlgebra ℤ_[p] Γ

namespace IntegralMeasure

section Translation

variable {R Γ : Type*} [CommRing R] [Group Γ] [TopologicalSpace Γ]

/-- Passing to a cofinal system of levels, for example congruence kernels, still
detects equality of measures. -/
theorem ext_of_cofinal {ι : Type*} (U : ι → OpenNormalSubgroup Γ)
    (hU : ∀ V : OpenNormalSubgroup Γ, ∃ i, U i ≤ V)
    {μ ν : completedGroupAlgebra R Γ} (h : ∀ i, proj R Γ (U i) μ = proj R Γ (U i) ν) :
    μ = ν := by
  apply completedGroupAlgebra.ext
  intro V
  obtain ⟨i, hi⟩ := hU V
  rw [← completedGroupAlgebra.mapDomain_mapOfLE_proj hi μ, h,
    completedGroupAlgebra.mapDomain_mapOfLE_proj hi ν]

/-- The mass of a coset after left translation by `a`. -/
theorem coeff_leftTranslate (μ : completedGroupAlgebra R Γ) (a : Γ)
    (U : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup) :
    (proj R Γ U (of R Γ a * μ)).coeff g =
      (proj R Γ U μ).coeff ((a : Γ ⧸ U.toSubgroup)⁻¹ * g) := by
  simp only [map_mul, completedGroupAlgebra.proj_of, MonoidAlgebra.coeff_single_mul_apply,
    one_mul]

/-- The mass of a coset after right translation by `a` (draft §5, `eq:diffprod`). -/
theorem coeff_rightTranslate (μ : completedGroupAlgebra R Γ) (a : Γ)
    (U : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup) :
    (proj R Γ U (μ * of R Γ a)).coeff g =
      (proj R Γ U μ).coeff (g * (a : Γ ⧸ U.toSubgroup)⁻¹) := by
  simp only [map_mul, completedGroupAlgebra.proj_of, MonoidAlgebra.coeff_mul_single_apply,
    mul_one]

/-- Annihilation by the difference of two point masses is translation invariance
on every open normal quotient, as used in §5 just after `eq:diffprod`. -/
theorem mul_sub_one_eq_zero_iff (μ : completedGroupAlgebra R Γ) (a : Γ) :
    μ * (of R Γ a - 1) = 0 ↔
      ∀ (U : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup),
        (proj R Γ U μ).coeff (g * (a : Γ ⧸ U.toSubgroup)⁻¹) = (proj R Γ U μ).coeff g := by
  rw [mul_sub, mul_one, sub_eq_zero]
  simp_rw [← coeff_rightTranslate]
  constructor
  · intro h
    rw [h]
    exact fun _ _ ↦ rfl
  · intro h
    exact completedGroupAlgebra.ext fun U ↦ MonoidAlgebra.ext (Finsupp.ext (h U))

end Translation

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable {R : Type*} [CommRing R]

section Specialization

variable {A : Type*} [Semiring A] [Algebra R A]

/-- Extend a representation of an open normal quotient linearly and compose it with
the projection from the completed group algebra. -/
noncomputable def specializeQuotient (U : OpenNormalSubgroup Γ) (ρ : (Γ ⧸ U.toSubgroup) →* A) :
    completedGroupAlgebra R Γ →ₐ[R] A :=
  (MonoidAlgebra.lift R A (Γ ⧸ U.toSubgroup) ρ).comp (proj R Γ U)

/-- A Dirac element acts through its class in the chosen quotient. -/
@[simp]
theorem specializeQuotient_of (U : OpenNormalSubgroup Γ) (ρ : (Γ ⧸ U.toSubgroup) →* A) (γ : Γ) :
    specializeQuotient (R := R) U ρ (completedGroupAlgebra.of R Γ γ) = ρ (γ : Γ ⧸ U.toSubgroup) := by
  simp only [specializeQuotient, AlgHom.comp_apply, completedGroupAlgebra.proj_of,
    MonoidAlgebra.lift_single, one_smul]

/-- Compatible representations at two comparable levels induce the same
specialization on the completed group algebra. -/
theorem specializeQuotient_eq_of_le {U V : OpenNormalSubgroup Γ} (hUV : U ≤ V)
    (ρU : (Γ ⧸ U.toSubgroup) →* A) (ρV : (Γ ⧸ V.toSubgroup) →* A)
    (hρ : ∀ γ : Γ, ρU (γ : Γ ⧸ U.toSubgroup) = ρV (γ : Γ ⧸ V.toSubgroup)) :
    specializeQuotient (R := R) U ρU = specializeQuotient (R := R) V ρV := by
  let q := TauCeti.QuotientGroup.mapOfLE (show U.toSubgroup ≤ V.toSubgroup from hUV)
  let f := MonoidAlgebra.lift R A (Γ ⧸ U.toSubgroup)
  let g := MonoidAlgebra.lift R A (Γ ⧸ V.toSubgroup)
  have he : f ρU = (g ρV).comp (MonoidAlgebra.mapDomainAlgHom R R q) := by
    apply f.symm.injective
    apply MonoidHom.ext
    intro x
    obtain ⟨γ, rfl⟩ := _root_.QuotientGroup.mk_surjective x
    simp only [f, MonoidAlgebra.lift_symm_apply, AlgHom.comp_apply]
    change f ρU (MonoidAlgebra.single (γ : Γ ⧸ U.toSubgroup) 1) =
      g ρV (MonoidAlgebra.mapDomain q (MonoidAlgebra.single (γ : Γ ⧸ U.toSubgroup) 1))
    simp only [f, g, q, MonoidAlgebra.mapDomain_single, TauCeti.QuotientGroup.mapOfLE_mk,
      MonoidAlgebra.lift_single, one_smul]
    exact hρ γ
  apply AlgHom.ext
  intro μ
  change f ρU (proj R Γ U μ) = g ρV (proj R Γ V μ)
  rw [he]
  change g ρV (MonoidAlgebra.mapDomain q (proj R Γ U μ)) = g ρV (proj R Γ V μ)
  exact congrArg (g ρV) (completedGroupAlgebra.mapDomain_mapOfLE_proj hUV μ)

/-- The specialization depends only on the induced action of the original group.
Two quotient levels can be compared at the intersection of their kernels. -/
theorem specializeQuotient_eq {U V : OpenNormalSubgroup Γ}
    (ρU : (Γ ⧸ U.toSubgroup) →* A) (ρV : (Γ ⧸ V.toSubgroup) →* A)
    (hρ : ∀ γ : Γ, ρU (γ : Γ ⧸ U.toSubgroup) = ρV (γ : Γ ⧸ V.toSubgroup)) :
    specializeQuotient (R := R) U ρU = specializeQuotient (R := R) V ρV := by
  let W := U ⊓ V
  have hWU : W ≤ U := inf_le_left
  have hWV : W ≤ V := inf_le_right
  let ρW := ρU.comp (TauCeti.QuotientGroup.mapOfLE (show W.toSubgroup ≤ U.toSubgroup from hWU))
  have hρW (γ : Γ) : ρW (γ : Γ ⧸ W.toSubgroup) = ρU (γ : Γ ⧸ U.toSubgroup) := by
    change ρU (TauCeti.QuotientGroup.mapOfLE _ (γ : Γ ⧸ W.toSubgroup)) =
      ρU (γ : Γ ⧸ U.toSubgroup)
    rw [TauCeti.QuotientGroup.mapOfLE_mk]
  exact (specializeQuotient_eq_of_le hWU ρW ρU hρW).symm.trans
    (specializeQuotient_eq_of_le hWV ρW ρV fun γ ↦ (hρW γ).trans (hρ γ))

end Specialization

section Permutation

variable {T : Type*} (U : OpenNormalSubgroup Γ) [MulAction (Γ ⧸ U.toSubgroup) T]

private noncomputable def finsuppPermutation :
    (Γ ⧸ U.toSubgroup) →* Module.End R (T →₀ R) :=
  ((MonoidAlgebra.coeffLinearEquiv R).conjRingEquiv.toRingHom.toMonoidHom).comp
    (Representation.ofMulAction R (Γ ⧸ U.toSubgroup) T)

private theorem finsuppPermutation_single (g : Γ ⧸ U.toSubgroup) (t : T) (r : R) :
    finsuppPermutation U g (Finsupp.single t r) = Finsupp.single (g • t) r := by
  let c : MonoidAlgebra R T ≃ₗ[R] (T →₀ R) := MonoidAlgebra.coeffLinearEquiv R
  change c (Representation.ofMulAction R (Γ ⧸ U.toSubgroup) T g (c.symm (Finsupp.single t r))) = _
  have h : c (MonoidAlgebra.single t r) = Finsupp.single t r := MonoidAlgebra.coeff_single t r
  rw [← h, c.symm_apply_apply, Representation.ofMulAction_single]
  exact MonoidAlgebra.coeff_single _ _

/-- Permutation specialization of a measure for an action through an open normal quotient.
For the affine action on `T_n`, this is the operator `ρ_n` of draft `prop:splitrank`. -/
noncomputable def permutationSpecialization :
    completedGroupAlgebra R Γ →ₐ[R] Module.End R (T →₀ R) :=
  specializeQuotient U (finsuppPermutation U)

/-- The Dirac measure of a group element permutes the corresponding basis vectors,
preserving their coefficients. -/
@[simp]
theorem permutationSpecialization_of_single (γ : Γ) (t : T) (r : R) :
    permutationSpecialization U (completedGroupAlgebra.of R Γ γ) (Finsupp.single t r) =
      Finsupp.single ((γ : Γ ⧸ U.toSubgroup) • t) r := by
  rw [permutationSpecialization, specializeQuotient_of, finsuppPermutation_single]

end Permutation

/-- The permutation specialization is unchanged when another quotient induces
the same action on the underlying set. -/
theorem permutationSpecialization_eq {T : Type*} {U V : OpenNormalSubgroup Γ}
    [MulAction (Γ ⧸ U.toSubgroup) T] [MulAction (Γ ⧸ V.toSubgroup) T]
    (h : ∀ (γ : Γ) (t : T), (γ : Γ ⧸ U.toSubgroup) • t = (γ : Γ ⧸ V.toSubgroup) • t) :
    permutationSpecialization (R := R) (T := T) U = permutationSpecialization (R := R) (T := T) V := by
  unfold permutationSpecialization
  apply specializeQuotient_eq
  intro γ
  apply Finsupp.lhom_ext
  intro t r
  rw [finsuppPermutation_single, finsuppPermutation_single, h]

private theorem coeff_proj_smul {R : Type*} [CommRing R]
    (r : R) (μ : completedGroupAlgebra R Γ) (U : OpenNormalSubgroup Γ)
    (g : Γ ⧸ U.toSubgroup) :
    (proj R Γ U (r • μ)).coeff g = r * (proj R Γ U μ).coeff g := by
  rw [map_smul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]

private theorem eq_of_smul_eq_smul {R Q : Type*} [CommRing R] [IsDomain R]
    {r : R} (hr : r ≠ 0) {x y : MonoidAlgebra R Q} (h : r • x = r • y) :
    x = y := by
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun g ↦ mul_left_cancel₀ hr ?_
  simpa only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul] using
    congrArg (fun z : MonoidAlgebra R Q ↦ z.coeff g) h

/-- A nonzero scalar divides a completed group algebra element if and only if
it divides every coefficient of every quotient projection. The coefficientwise
quotients are compatible by cancellation of the scalar. -/
theorem exists_smul_iff_dvd_coeff {R : Type*} [CommRing R] [IsDomain R]
    (μ : completedGroupAlgebra R Γ) {r : R} (hr : r ≠ 0) :
    (∃ ν, r • ν = μ) ↔ ∀ (U : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup),
      r ∣ (proj R Γ U μ).coeff g := by
  classical
  constructor
  · rintro ⟨ν, rfl⟩ U g
    exact ⟨(proj R Γ U ν).coeff g, coeff_proj_smul r ν U g⟩
  · intro h
    choose d hd using h
    let level (U : OpenNormalSubgroup Γ) : MonoidAlgebra R (Γ ⧸ U.toSubgroup) :=
      .ofCoeff (Finsupp.onFinset (proj R Γ U μ).coeff.support (d U) fun g hg ↦ by
        by_contra hnot
        have hz := Finsupp.notMem_support_iff.mp hnot
        exact hg ((mul_eq_zero.mp ((hd U g).symm.trans hz)).resolve_left hr))
    have heq (U : OpenNormalSubgroup Γ) : r • level U = proj R Γ U μ := by
      apply MonoidAlgebra.coeff_injective
      refine Finsupp.ext fun g ↦ ?_
      simp only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, level, Finsupp.onFinset_apply]
      exact (hd U g).symm
    have hcompat ⦃U V : OpenNormalSubgroup Γ⦄ (hUV : U ≤ V) :
        MonoidAlgebra.mapDomain (QuotientGroup.mapOfLE hUV) (level U) = level V := by
      apply eq_of_smul_eq_smul hr
      rw [← MonoidAlgebra.mapDomain_smul, heq U, heq V,
        completedGroupAlgebra.mapDomain_mapOfLE_proj hUV]
    let ν := completedGroupAlgebra.mk R Γ level hcompat
    refine ⟨ν, completedGroupAlgebra.ext fun U ↦ ?_⟩
    rw [map_smul, completedGroupAlgebra.proj_mk]
    exact heq U

/-- A nonzero integral measure has a greatest `p`-power divisor, and the
quotient has a nonzero coefficient modulo `p` at some level. This is the
normalization in draft Proposition 4.4 (`prop:splitrank`). -/
theorem exists_padicOrder {p : ℕ} [Fact p.Prime] (μ : completedGroupAlgebra ℤ_[p] Γ)
    (hμ : μ ≠ 0) :
    ∃ (h₀ : ℕ) (ν : completedGroupAlgebra ℤ_[p] Γ), (p : ℤ_[p]) ^ h₀ • ν = μ ∧
      (∀ n, (∃ η : completedGroupAlgebra ℤ_[p] Γ, (p : ℤ_[p]) ^ n • η = μ) → n ≤ h₀) ∧
      ∃ (U : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup),
        PadicInt.toZMod ((proj ℤ_[p] Γ U ν).coeff g) ≠ 0 := by
  classical
  have hcoeff : ∃ (U : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup),
      (proj ℤ_[p] Γ U μ).coeff g ≠ 0 := by
    by_contra! h
    apply hμ
    refine completedGroupAlgebra.ext fun U ↦ MonoidAlgebra.coeff_injective (Finsupp.ext fun g ↦ ?_)
    simpa only [map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] using h U g
  obtain ⟨U, g, hg⟩ := hcoeff
  let P (n : ℕ) := ∃ η : completedGroupAlgebra ℤ_[p] Γ, (p : ℤ_[p]) ^ n • η = μ
  let bound := ((proj ℤ_[p] Γ U μ).coeff g).valuation
  have hbound (n : ℕ) (hn : P n) : n ≤ bound := by
    obtain ⟨η, hη⟩ := hn
    have he := (coeff_proj_smul ((p : ℤ_[p]) ^ n) η U g).symm.trans
      (congrArg (fun z ↦ (proj ℤ_[p] Γ U z).coeff g) hη)
    have hηg : (proj ℤ_[p] Γ U η).coeff g ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at he
      exact hg he.symm
    dsimp only [bound]
    rw [← he, PadicInt.valuation_p_pow_mul n _ hηg]
    exact Nat.le_add_right _ _
  let h₀ := Nat.findGreatest P bound
  have hzero : P 0 := ⟨μ, by simp⟩
  obtain ⟨ν, hν⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le bound) hzero
  have hmax (n : ℕ) (hn : P n) : n ≤ h₀ := Nat.le_findGreatest (hbound n hn) hn
  refine ⟨h₀, ν, hν, hmax, ?_⟩
  by_contra! h
  have hp : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
  have hdiv (V : OpenNormalSubgroup Γ) (x : Γ ⧸ V.toSubgroup) :
      (p : ℤ_[p]) ∣ (proj ℤ_[p] Γ V ν).coeff x := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact h V x
  obtain ⟨ξ, hξ⟩ := (exists_smul_iff_dvd_coeff ν hp).mpr hdiv
  have hn : P (h₀ + 1) := ⟨ξ, by rw [pow_succ, mul_smul, hξ, hν]⟩
  exact (Nat.not_succ_le_self h₀) (hmax _ hn)

variable {p : ℕ} [Fact p.Prime] (μ : IntegralMeasure p Γ) (hμ : μ ≠ 0)

/-- The greatest exponent `h₀` with `μ ∈ p ^ h₀ ℤ_p[[Γ]]` in draft Proposition 4.4. -/
noncomputable def padicOrder (hμ : μ ≠ 0) : ℕ :=
  (exists_padicOrder μ hμ).choose

/-- The integral measure `p ^ (-h₀) μ` used for reduction modulo `p` in
draft Proposition 4.4. -/
noncomputable def primitivePart (hμ : μ ≠ 0) : IntegralMeasure p Γ :=
  (exists_padicOrder μ hμ).choose_spec.choose

/-- Recover the given measure from its primitive part. -/
theorem smul_primitivePart : (p : ℤ_[p]) ^ μ.padicOrder hμ • μ.primitivePart hμ = μ :=
  (exists_padicOrder μ hμ).choose_spec.choose_spec.1

/-- Any power of `p` dividing the measure has exponent at most `h₀`. -/
theorem le_padicOrder {n : ℕ} {ν : IntegralMeasure p Γ} (hν : (p : ℤ_[p]) ^ n • ν = μ) :
    n ≤ μ.padicOrder hμ :=
  (exists_padicOrder μ hμ).choose_spec.choose_spec.2.1 n ⟨ν, hν⟩

/-- The primitive part has a coefficient nonzero modulo `p` at a finite level. -/
theorem primitivePart_nonzero_mod :
    ∃ (U : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup),
      PadicInt.toZMod ((proj ℤ_[p] Γ U (μ.primitivePart hμ)).coeff g) ≠ 0 :=
  (exists_padicOrder μ hμ).choose_spec.choose_spec.2.2

end IntegralMeasure
end SectionConjecture.PartI
