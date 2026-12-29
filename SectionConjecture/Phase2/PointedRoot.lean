import SectionConjecture.Foundations.EtaleValueGroup
import SectionConjecture.Ported.WeilCurves.FunctionField.Place
import SectionConjecture.Standard.CyclicNorm
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Valuation.Basic

/-!
# An integral root that makes a cover a power map

Let `A` be a Dedekind domain with fraction field `K`, and `v` a valuation on the algebraic closure
of `K` whose residue field is the image of `A` and has characteristic zero. Let `E / K` be a finite
Galois extension with ramification index `e` at `v`. We construct an integral element `θ` that
vanishes at `v`, is a simple root of its minimal polynomial there, and is such that `E` and an
`e`-th root of a uniformizer generate the same extension of `K(θ)`.

In the application to §3, `lem:local-normal-form`, of *The p-adic section conjecture* (6 October
2026), `A` is the ring of an affine curve and `v` a geometric point on it. The preprint works on a
small analytic disk about this point. Here the finite extension `K(θ)` of `K` replaces the disk.
-/

namespace SectionConjecture.Phase2

open Polynomial
open scoped IntermediateField

/-- A valuation on an extension `L` of `A` whose residue field has characteristic zero and is the
image of `A`. If `L` is algebraically closed, then `v` is a prolongation of a geometric point of
`Spec A`. -/
structure IsGeometricPoint (A : Type*) {L Γ₀ : Type*} [CommRing A] [Field L] [Algebra A L]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) : Prop where
  le_one : ∀ a : A, v (algebraMap A L a) ≤ 1
  exists_sub_lt : ∀ x : L, v x ≤ 1 → ∃ a : A, v (x - algebraMap A L a) < 1
  natCast : ∀ n : ℕ, n ≠ 0 → v (n : L) = 1

namespace IsGeometricPoint

variable {A K M Γ₀ : Type*} [CommRing A] [Field K] [Algebra A K] [Field M] [Algebra K M]
  [Algebra A M] [IsScalarTower A K M] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation M Γ₀}

open WeilCurves.FunctionField IsDedekindDomain in
/-- Approximation in a Dedekind domain `B`: some `b : B` is close to `1` for the valuation `w i₀`
and close to `0` for finitely many valuations which are not equivalent to `w i₀`. -/
private theorem exists_sub_one_lt_of_not_isEquiv {B ι : Type*} [CommRing B] [IsDedekindDomain B]
    [Algebra B M] [IsFractionRing B M] (w : ι → Valuation M Γ₀) (hw : ∀ i, (w i).IsNontrivial)
    (hB : ∀ i (b : B), w i (algebraMap B M b) ≤ 1) (i₀ : ι) (s : Finset ι)
    (hs : ∀ i ∈ s, ¬ (w i₀).IsEquiv (w i)) :
    ∃ b : B, w i₀ (algebraMap B M b - 1) < 1 ∧ ∀ i ∈ s, w i (algebraMap B M b) < 1 := by
  have hO (i) : (w i).valuationSubring ≠ ⊤ := by simpa using hw i
  let P (i) : HeightOneSpectrum B := heightOneBelow (w i).valuationSubring (hO i) (hB i)
  have hP (i b) : b ∈ (P i).asIdeal ↔ w i (algebraMap B M b) < 1 :=
    mem_heightOneBelow.trans (w i).isEquiv_valuation_valuationSubring.symm.lt_one_iff_lt_one
  have hsup (i) (hi : i ∈ s) : (P i₀).asIdeal ⊔ (P i).asIdeal = ⊤ := by
    refine (P i₀).isMaximal.coprime_of_ne (P i).isMaximal fun h ↦ hs i hi ?_
    rw [Valuation.isEquiv_iff_valuationSubring,
      ← valuationSubringAtPrime_heightOneBelow _ (hO i₀) (hB i₀),
      ← valuationSubringAtPrime_heightOneBelow _ (hO i) (hB i)]
    exact congrArg _ (HeightOneSpectrum.ext h)
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 (Ideal.sup_iInf_eq_top hsup))
  simp only [Submodule.mem_iInf] at hb
  refine ⟨b, ?_, fun i hi ↦ (hP i b).1 (hb i hi)⟩
  rwa [← map_one (algebraMap B M), ← map_sub, ← hP, ← hab, sub_add_cancel_right, neg_mem_iff]

/-- Let `A` be a Dedekind domain and `M` a finite Galois extension of its fraction field. For a
nontrivial geometric point `v` of `M` there is a `θ` integral over `A` which vanishes at `v`, such
that every automorphism either fixes `θ` and preserves `v` up to equivalence, or maps `θ` to an
element congruent to `-1`. So `θ` generates the decomposition field of `v`. -/
theorem exists_decomposition_root [IsDedekindDomain A] [IsFractionRing A K]
    [FiniteDimensional K M] [IsGalois K M] (hv : IsGeometricPoint A v)
    (hnt : ∃ x : M, x ≠ 0 ∧ v x < 1) :
    ∃ θ : M, IsIntegral A θ ∧ v θ < 1 ∧
      ∀ σ : Gal(M/K), (σ θ = θ ∧ v.IsEquiv (v.comap (σ : M →+* M))) ∨ v (σ θ + 1) < 1 := by
  classical
  have := integralClosure.isDedekindDomain A K M
  have := integralClosure.isFractionRing_of_finite_extension (A := A) K M
  obtain ⟨x, hx, hx₁⟩ := hnt
  have hle (y : M) (hy : IsIntegral A y) : v y ≤ 1 :=
    (Valuation.valuationSubring.integers v).mem_of_integral <| hy.map_of_comp_eq
      ((algebraMap A M).codRestrict v.valuationSubring hv.le_one) (.id M) rfl
  have hmul (y z : M) (hy : v y < 1) (hz : v z < 1) : v (y * z) < 1 :=
    (v.map_mul y z).trans_lt (mul_lt_of_le_one_of_lt hy.le hz)
  -- `S` is the decomposition group; `b` is close to `1` at `v` and to `0` at `v ∘ σ` for `σ ∉ S`.
  obtain ⟨S, hS⟩ : ∃ S : Finset Gal(M/K), ∀ σ, σ ∈ S ↔ v.IsEquiv (v.comap (σ : M →+* M)) :=
    ⟨Finset.univ.filter fun σ ↦ v.IsEquiv (v.comap (σ : M →+* M)), by simp⟩
  obtain ⟨b, hb₁, hb⟩ := exists_sub_one_lt_of_not_isEquiv (B := integralClosure A M)
    (fun σ : Gal(M/K) ↦ v.comap (σ : M →+* M))
    (fun σ ↦ (Valuation.isNontrivial_iff_exists_lt_one _).2 ⟨σ.symm x, by simpa, by simpa⟩)
    (fun σ b ↦ hle _ (b.2.map σ)) 1 Sᶜ fun σ hσ h ↦ Finset.mem_compl.1 hσ ((hS σ).2 h)
  refine ⟨∏ ρ ∈ S, ρ b - 1, (IsIntegral.prod _ fun ρ _ ↦ b.2.map ρ).sub isIntegral_one, ?_,
    fun σ ↦ ?_⟩
  · refine Finset.prod_induction _ (fun y ↦ v (y - 1) < 1) (fun y z hy hz ↦ ?_) (by simp)
      fun ρ hρ ↦ ?_
    · rw [show y * z - 1 = (y - 1) * (z - 1) + (y - 1) + (z - 1) by ring]
      exact v.map_add_lt (v.map_add_lt (hmul _ _ hy hz) hy) hz
    · rw [← map_one ρ, ← map_sub]
      exact ((hS ρ).1 hρ).lt_one_iff_lt_one.1 hb₁
  rw [map_sub, map_one, sub_add_cancel, map_prod]
  by_cases hσ : σ ∈ S
  · refine .inl ⟨congrArg (· - 1) ?_, (hS σ).1 hσ⟩
    have h (ρ : Gal(M/K)) := ((hS σ).1 hσ).comap (ρ : M →+* M)
    exact Finset.prod_equiv (Equiv.mulLeft σ) (fun ρ ↦ (hS ρ).trans <| .trans
      ⟨(·.trans (h ρ)), (·.trans (h ρ).symm)⟩ (hS (σ * ρ)).symm) (by simp)
  · refine .inr <| Finset.prod_induction_nonempty _ (v · < 1) hmul ⟨1, (hS 1).2 .refl⟩
      fun ρ hρ ↦ hb (σ * ρ) ?_
    simp only [Finset.mem_compl, hS] at hσ hρ ⊢
    exact fun h ↦ hσ fun y z ↦ by simpa using (hρ.symm.trans h) (ρ.symm y) (ρ.symm z)

/-- If every `r ∈ s` is `-1` modulo the maximal ideal of `v`, then `∏ (X - r)` has constant
coefficient `1` modulo this ideal, and its linear coefficient is integral. -/
private theorem coeff_prod_X_sub_C (s : Multiset M) (hs : ∀ r ∈ s, v (r + 1) < 1) :
    v ((s.map (X - C ·)).prod.coeff 0 - 1) < 1 ∧ v ((s.map (X - C ·)).prod.coeff 1) ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons r s ih =>
    obtain ⟨h0, h1⟩ := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have hr := hs r (Multiset.mem_cons_self r s)
    rw [Multiset.map_cons, Multiset.prod_cons, coeff_X_sub_C_mul]
    set q := (s.map (X - C ·)).prod
    have hq : v (q.coeff 0) = 1 := by simpa using v.map_one_add_of_lt h0
    have hr1 : v r = 1 := by simpa using v.map_one_sub_of_lt hr
    refine ⟨?_, v.map_sub_le hq.le (by simpa [hr1] using h1)⟩
    convert v.map_sub_lt h0 (y := (r + 1) * q.coeff 0) (by simpa [hq] using hr) using 2
    rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero]
    ring

omit [CommRing A] [Algebra A K] [Algebra A M] [IsScalarTower A K M] in
/-- Modulo the maximal ideal of `v`, suppose that `θ` is `0` and its other conjugates over `K` are
`-1`. Then the minimal polynomial of `θ` has constant coefficient `0` and linear coefficient `1`
modulo this ideal, and its derivative at `θ` is a unit. -/
private theorem coeff_minpoly [IsGalois K M] {θ : M} (hθ : v θ < 1)
    (h : ∀ σ : Gal(M/K), σ θ = θ ∨ v (σ θ + 1) < 1) :
    v (algebraMap K M ((minpoly K θ).coeff 0)) < 1 ∧
      v (algebraMap K M ((minpoly K θ).coeff 1) - 1) < 1 ∧
      v (aeval θ (derivative (minpoly K θ))) = 1 := by
  classical
  have hint : IsIntegral K θ := IsGalois.integral K θ
  have hroots (r : M) : r ∈ (minpoly K θ).aroots M ↔ aeval r (minpoly K θ) = 0 := by
    simp [minpoly.ne_zero hint]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ((hroots θ).2 (minpoly.aeval K θ))
  have hnodup : (θ ::ₘ s).Nodup := hs ▸ nodup_roots (Separable.map (IsGalois.separable K θ))
  have hr (r) (hr : r ∈ s) : v (r + 1) < 1 := by
    obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' hint.isAlgebraic
      ((hroots r).1 (hs ▸ Multiset.mem_cons_of_mem hr))
    exact (h σ).resolve_left fun h ↦ (Multiset.nodup_cons.1 hnodup).1 (h ▸ hr)
  obtain ⟨h0, h1⟩ := coeff_prod_X_sub_C s hr
  have hder : v (aeval θ (derivative (minpoly K θ))) = 1 := by
    rw [← eval_map_algebraMap, ← derivative_map, (IsGalois.splits K θ).eval_root_derivative
      ((minpoly.monic hint).map _) ((hroots θ).2 (minpoly.aeval K θ)), ← aroots_def, hs,
      Multiset.erase_cons_head, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun y hy ↦ ?_
    obtain ⟨r, hrs, rfl⟩ := Multiset.mem_map.1 hy
    rw [Function.comp_apply, show θ - r = 1 + (θ - (r + 1)) by ring]
    exact v.map_one_add_of_lt (v.map_sub_lt hθ (hr r hrs))
  have hprod : (minpoly K θ).map (algebraMap K M) = (X - C θ) * (s.map (X - C ·)).prod := by
    rw [← Multiset.prod_cons, ← Multiset.map_cons (X - C ·), ← hs]
    exact (IsGalois.splits K θ).eq_prod_roots_of_monic ((minpoly.monic hint).map _)
  rw [← coeff_map, ← coeff_map, hprod, coeff_X_sub_C_mul, mul_coeff_zero]
  set q := (s.map (X - C ·)).prod
  have hq : v (q.coeff 0) = 1 := by simpa using v.map_one_add_of_lt h0
  refine ⟨by simpa [hq] using hθ, ?_, hder⟩
  rw [sub_right_comm]
  exact v.map_sub_lt h0 (by simpa using mul_lt_one_of_lt_of_le hθ h1)

/-- Suppose that `θ` is integral and a simple root of its minimal polynomial at `v`. Then every
value of `v` on `K⟮θ⟯` is also a value of `v` on `K`. -/
private theorem exists_same_value [IsDedekindDomain A] [IsFractionRing A K]
    [FiniteDimensional K M] [IsGalois K M] (hv : IsGeometricPoint A v) {θ : M}
    (hθ : IsIntegral A θ) (hder : v (aeval θ (derivative (minpoly K θ))) = 1)
    {b : M} (hb : b ∈ K⟮θ⟯) : ∃ a : K, v (algebraMap K M a) = v b := by
  rcases eq_or_ne b 0 with rfl | hb0
  · exact ⟨0, by simp⟩
  have hV := v.isEquiv_valuation_valuationSubring
  have : IsScalarTower A K⟮θ⟯ M := .of_algebraMap_eq fun _ ↦ rfl
  have hgen (p : A[X]) : (aeval (IntermediateField.AdjoinSimple.gen K θ) p : M) = aeval θ p :=
    (aeval_algebraMap_apply M (IntermediateField.AdjoinSimple.gen K θ) p).symm
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hθ, derivative_map,
    aeval_map_algebraMap] at hder
  obtain ⟨a, ha⟩ := EtaleValueGroup.exists_valuation_algebraMap_eq v.valuationSubring
    (fun a ↦ by simpa [← IsScalarTower.algebraMap_apply] using hv.le_one a) (minpoly.monic hθ)
    (θ := IntermediateField.AdjoinSimple.gen K θ)
    (IntermediateField.lift_injective _ (by simp)) (Subtype.ext (by simp [hgen])) K⟮θ⟯.val
    (hV.eq_one_iff_eq_one.1 (by simpa [hgen] using hder)) (y := ⟨b, hb⟩) fun h ↦ hb0 congr($h)
  exact ⟨a, hV.eq_iff.2 ha⟩

/-- A geometric point of `L` restricts to a geometric point of every subfield over `A`. -/
private theorem comap {A M L Γ₀ : Type*} [CommRing A] [Field M] [Field L]
    [Algebra A M] [Algebra A L] [Algebra M L] [IsScalarTower A M L]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} (hv : IsGeometricPoint A v) :
    IsGeometricPoint A (v.comap (algebraMap M L)) where
  le_one a := by simpa [← IsScalarTower.algebraMap_apply] using hv.le_one a
  exists_sub_lt x hx := by
    simpa [← IsScalarTower.algebraMap_apply] using hv.exists_sub_lt (algebraMap M L x) hx
  natCast n hn := by simpa using hv.natCast n hn

/-- For a finite Galois extension `M` of `K` in `L` there is an integral `θ` such that `0` is a
simple root of its minimal polynomial modulo `v < 1`, `v` takes no more values on `K⟮θ⟯` than on
`K`, and `Gal(L/K⟮θ⟯)` acts trivially on the residue field of `M`. -/
private theorem exists_root {A K L Γ₀ : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
    (hv : IsGeometricPoint A v) (M : IntermediateField K L) [FiniteDimensional K M] [IsGalois K M]
    (hnt : ∃ x ∈ M, x ≠ 0 ∧ v x < 1) :
    ∃ θ : L, IsIntegral A θ ∧ v (algebraMap K L ((minpoly K θ).coeff 0)) < 1 ∧
      v (algebraMap K L ((minpoly K θ).coeff 1) - 1) < 1 ∧
      (∀ b ∈ K⟮θ⟯, ∃ a : K, v (algebraMap K L a) = v b) ∧
      ∀ σ : Gal(L/K⟮θ⟯), ∀ x ∈ M, v x ≤ 1 → v (σ x - x) < 1 := by
  obtain ⟨x, hxM, hx0, hx1⟩ := hnt
  have : IsScalarTower A M L := .of_algebraMap_eq fun _ ↦ rfl
  have hv' : IsGeometricPoint A (v.comap (algebraMap M L)) := hv.comap
  obtain ⟨θ, hθ, hθ1, h⟩ :=
    hv'.exists_decomposition_root (K := K) ⟨⟨x, hxM⟩, fun h ↦ hx0 congr($h), hx1⟩
  have h' : ∀ σ : Gal(M/K), σ θ = θ ∨ v.comap (algebraMap M L) (σ θ + 1) < 1 :=
    fun σ ↦ (h σ).imp_left And.left
  have hmin : minpoly K (θ : L) = minpoly K θ := minpoly.algebraMap_eq (algebraMap M L).injective θ
  obtain ⟨h0, h1, hder⟩ := coeff_minpoly hθ1 h'
  refine ⟨θ, hθ.algebraMap, ?_, ?_, fun b hb ↦ ?_, fun σ x hx hx1 ↦ ?_⟩
  · simpa [hmin] using h0
  · simpa [hmin] using h1
  · rw [← IntermediateField.lift_adjoin_simple] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    exact hv'.exists_same_value hθ hder hb
  · obtain ⟨a, ha⟩ := hv.exists_sub_lt x hx1
    have hρ (y : M) : ((σ.restrictScalars K).restrictNormal M y : L) = σ y :=
      AlgEquiv.restrictNormal_commutes _ M y
    have hρθ : (σ.restrictScalars K).restrictNormal M θ = θ :=
      Subtype.ext ((hρ θ).trans (σ.commutes (IntermediateField.AdjoinSimple.gen K (θ : L))))
    have hρv (y : L) (hy : y ∈ M) (hy1 : v y < 1) : v (σ y) < 1 := by
      obtain ⟨-, h⟩ | h := h ((σ.restrictScalars K).restrictNormal M)
      · simpa [hρ] using (h.lt_one_iff_lt_one (x := ⟨y, hy⟩)).1 hy1
      · rw [hρθ, Valuation.map_add_eq_of_lt_right _ (by simpa using hθ1), map_one] at h
        exact absurd h (lt_irrefl _)
    have hσa : σ (algebraMap A L a) = algebraMap A L a := σ.commutes (algebraMap A K⟮(θ : L)⟯ a)
    have haM : algebraMap A L a ∈ M := (algebraMap A M a).2
    simpa [hσa] using v.map_sub_lt (hρv _ (sub_mem hx haM) ha) ha

end IsGeometricPoint

/-- An `e`-th root `τ` of `ϖ` with `v τ < 1` has degree `e` over `N` if all values of `N` are powers
of `v ϖ`. -/
private theorem minpoly_eq_X_pow_sub_C {N L Γ₀ : Type*} [Field N] [Field L] [Algebra N L]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} {e : ℕ} (he : 0 < e)
    {ϖ : N} {τ : L} (hτ : τ ^ e = algebraMap N L ϖ) (hτ0 : τ ≠ 0) (hτ1 : v τ < 1)
    (hN : ∀ b : N, b ≠ 0 → ∃ n : ℤ, v (algebraMap N L b) = v (algebraMap N L ϖ) ^ n) :
    minpoly N τ = X ^ e - C ϖ := by
  have hmonic : (X ^ e - C ϖ : N[X]).Monic := monic_X_pow_sub_C ϖ he.ne'
  have hroot : aeval τ (X ^ e - C ϖ) = 0 := by simp [hτ]
  have hint : IsIntegral N τ := ⟨_, hmonic, hroot⟩
  -- the norm `c` of `τ` has the value `v τ ^ d`, where `d` is the degree of `τ`
  obtain ⟨c, hc⟩ : ∃ c : N, c ^ e = ϖ ^ (minpoly N τ).natDegree := by
    refine ⟨Algebra.norm N (IntermediateField.AdjoinSimple.gen N τ), ?_⟩
    rw [← map_pow, ← IntermediateField.adjoin.finrank hint, ← Algebra.norm_algebraMap]
    exact congrArg _ (Subtype.ext (by simpa using hτ))
  have hvc : v (algebraMap N L c) = v τ ^ (minpoly N τ).natDegree := by
    rw [← pow_left_inj₀ zero_le zero_le he.ne', ← map_pow, ← map_pow, hc, map_pow, map_pow, ← hτ,
      map_pow, pow_right_comm]
  obtain ⟨n, hn⟩ := hN c fun h ↦ by simp [h, hτ0, eq_comm (a := (0 : Γ₀))] at hvc
  rw [hvc, ← hτ, map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    zpow_right_inj₀ (by simpa [zero_lt_iff] using hτ0) hτ1.ne] at hn
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic
    (minpoly.dvd N τ hroot) ?_).symm
  rw [natDegree_X_pow_sub_C]
  exact Nat.le_of_dvd (minpoly.natDegree_pos hint) (Int.natCast_dvd_natCast.1 ⟨n, hn⟩)

/-- If `n` terms all have the same leading part `c ≠ 0` and `v n = 1`, their sum is not zero. -/
private theorem sum_ne_zero_of_map_sub_lt {L Γ₀ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} {n : ℕ} (hn : v (n : L) = 1) {c : L}
    (hc : c ≠ 0) {f : ℕ → L} (hf : ∀ i, v (f i - c) < v c) : ∑ i ∈ Finset.range n, f i ≠ 0 := by
  intro h
  have h1 : v (∑ i ∈ Finset.range n, (f i - c)) < v c :=
    v.map_sum_lt (by simpa using hc) fun i _ ↦ hf i
  simp [Finset.sum_sub_distrib, h, hn] at h1

/-- In residue characteristic zero, let `E / K` be normal and `τ ^ e ∈ N`. If `Gal(L/N)` acts
trivially on the residue field of `M`, which contains `E` and `τ`, and the values of `E` are the
powers of `v τ`, then `E` and `τ` generate the same extension of `N`. -/
private theorem adjoin_range_eq_adjoin_simple {K E L Γ₀ : Type*} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L] [FiniteDimensional K E]
    [Normal K E] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
    (hv : ∀ n : ℕ, n ≠ 0 → v (n : L) = 1) {N M : IntermediateField K L} [IsGalois N L]
    (hσ : ∀ σ : Gal(L/N), ∀ x ∈ M, v x ≤ 1 → v (σ x - x) < 1)
    (hEM : ∀ x : E, algebraMap E L x ∈ M) {e : ℕ} (he : e ≠ 0) {τ : L} (hτM : τ ∈ M)
    (hτN : τ ^ e ∈ N) (hτ0 : τ ≠ 0)
    (hE : ∀ x : E, x ≠ 0 → ∃ n : ℤ, v (algebraMap E L x) = v τ ^ n)
    (hE' : ∃ x : E, v (algebraMap E L x) = v τ) :
    IntermediateField.adjoin N (Set.range (algebraMap E L)) = N⟮τ⟯ := by
  have key (σ : Gal(L/N)) {x t : L} (hx : x ∈ M) (ht : t ∈ M) (ht0 : t ≠ 0) (hσt : σ t = t)
      (hxt : v x = v t) : v (σ x - x) < v x := by
    have hvt : v t ≠ 0 := v.ne_zero_iff.2 ht0
    have := hσ σ (x / t) (div_mem hx ht) (by rw [map_div₀, hxt, div_self hvt])
    rwa [map_div₀, hσt, ← sub_div, map_div₀, div_lt_one₀ (zero_lt_iff.2 hvt), ← hxt] at this
  have h (σ : Gal(L/N)) : (∀ x : E, σ (algebraMap E L x) = algebraMap E L x) ↔ σ τ = τ := by
    refine ⟨fun h ↦ ?_, fun h z ↦ ?_⟩
    · -- `σ τ / τ` is an `e`-th root of unity with the same residue class as `1`
      have hvτ : v τ ≠ 0 := v.ne_zero_iff.2 hτ0
      obtain ⟨x, hx⟩ := hE'
      have hV := v.isEquiv_valuation_valuationSubring
      refine (div_eq_one_iff_eq hτ0).1 <| Standard.CyclicNorm.eq_one_of_pow_eq_one
        v.valuationSubring (hV.eq_one_iff_eq_one.1 (hv e he)) ?_ (hV.lt_one_iff_lt_one.1 ?_)
      · have : σ (τ ^ e) = τ ^ e := σ.commutes ⟨τ ^ e, hτN⟩
        rw [div_pow, ← map_pow, this, div_self (pow_ne_zero e hτ0)]
      · rw [div_sub_one hτ0, map_div₀, div_lt_one₀ (zero_lt_iff.2 hvτ)]
        exact key σ hτM (hEM x) (v.ne_zero_iff.1 (hx ▸ hvτ)) (h x) hx.symm
    · -- the terms `σ ^ i (σ z - z)` add up to zero, but have the same leading part
      let φ : Gal(L/N) →* Gal(E/K) :=
        (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K)
      have hφ (σ : Gal(L/N)) (x : E) : algebraMap E L (φ σ x) = σ (algebraMap E L x) :=
        AlgEquiv.restrictNormal_commutes _ E x
      have hy : algebraMap E L (φ σ z - z) = σ (algebraMap E L z) - algebraMap E L z := by
        rw [map_sub, hφ]
      by_contra hne
      have hy0 : algebraMap E L (φ σ z - z) ≠ 0 := by rwa [hy, sub_ne_zero]
      obtain ⟨m, hm⟩ := hE _ ((_root_.map_ne_zero _).1 hy0)
      have hfix (i : ℕ) : (σ ^ i) τ = τ := (MulAction.stabilizer Gal(L/N) τ).pow_mem h i
      refine sum_ne_zero_of_map_sub_lt (hv (Nat.card Gal(E/K)) Nat.card_pos.ne') hy0
        (f := fun i ↦ (σ ^ i) (algebraMap E L (φ σ z - z))) (fun i ↦ ?_) ?_
      · exact key (σ ^ i) (hEM _) (zpow_mem hτM m) (zpow_ne_zero m hτ0)
          (by rw [map_zpow₀, hfix]) (by rw [hm, map_zpow₀])
      · calc
          _ = ∑ i ∈ Finset.range (Nat.card Gal(E/K)),
              ((σ ^ (i + 1)) (algebraMap E L z) - (σ ^ i) (algebraMap E L z)) := by
            simp [hy, pow_succ]
          _ = 0 := by
            rw [Finset.sum_range_sub (fun i ↦ (σ ^ i) (algebraMap E L z)), ← hφ, map_pow,
              pow_card_eq_one']
            simp
  rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin N _),
    ← InfiniteGalois.fixedField_fixingSubgroup N⟮τ⟯]
  congr 1
  ext σ
  simp only [IntermediateField.mem_fixingSubgroup_iff, ← AlgEquiv.smul_def,
    IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
  simpa using h σ

/-- **A cover is a power map over one integral root.** Let `v` be a geometric point of the
Dedekind domain `A` and `E` a finite normal extension of `K = Frac A`. Suppose that `ϖ` generates
the values of `K`, and an `e`-th root `τ` of `ϖ` those of `E`. Then there is an integral `θ` such
that `0` is a simple root at `v` of the minimal polynomial of `θ`, and such that `τ` has degree `e`
over `K(θ)` and generates the compositum `E(θ)`. The field `K(θ)` replaces the analytic disk of §3,
`lem:local-normal-form`, of *The p-adic section conjecture* (6 October 2026). -/
theorem exists_pointed_root {A K E L Γ₀ : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    [Field L] [IsAlgClosed L] [Algebra K L] [Algebra.IsAlgebraic K L] [Algebra A L]
    [IsScalarTower A K L] [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [FiniteDimensional K E] [Normal K E] [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : IsGeometricPoint A v) {e : ℕ} (he : 0 < e) {ϖ : K} {τ : L}
    (hτ : τ ^ e = algebraMap K L ϖ) (hτ0 : τ ≠ 0) (hτ1 : v τ < 1)
    (hK : ∀ a : K, a ≠ 0 → ∃ n : ℤ, v (algebraMap K L a) = v (algebraMap K L ϖ) ^ n)
    (hE : ∀ x : E, x ≠ 0 → ∃ n : ℤ, v (algebraMap E L x) = v τ ^ n)
    (hE' : ∃ x : E, v (algebraMap E L x) = v τ) :
    ∃ θ : L, IsIntegral A θ ∧
      v (algebraMap K L ((minpoly K θ).coeff 0)) < 1 ∧
      v (algebraMap K L ((minpoly K θ).coeff 1) - 1) < 1 ∧
      minpoly K⟮θ⟯ τ = X ^ e - C (algebraMap K K⟮θ⟯ ϖ) ∧
      IntermediateField.adjoin K⟮θ⟯ (Set.range (algebraMap E L)) = K⟮θ⟯⟮τ⟯ := by
  -- a finite Galois extension `M` of `K` in `L` which contains `E` and `τ`
  let E' : IntermediateField K L := (IsScalarTower.toAlgHom K E L).fieldRange
  let M : IntermediateField K L :=
    IntermediateField.normalClosure K (E' ⊔ K⟮τ⟯ : IntermediateField K L) L
  have : FiniteDimensional K E' :=
    (IsScalarTower.toAlgHom K E L).toLinearMap.finiteDimensional_range
  have : FiniteDimensional K K⟮τ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral τ)
  have : IsAlgClosure K L := ⟨inferInstance, inferInstance⟩
  have hle : E' ⊔ K⟮τ⟯ ≤ M := IntermediateField.le_normalClosure _
  have hEM (x : E) : algebraMap E L x ∈ M := hle (le_sup_left (a := E') ⟨x, rfl⟩)
  have hτM : τ ∈ M := hle (le_sup_right (a := E') (IntermediateField.mem_adjoin_simple_self K τ))
  obtain ⟨θ, hθ, h0, h1, hval, hσ⟩ := hv.exists_root M ⟨τ, hτM, hτ0, hτ1⟩
  refine ⟨θ, hθ, h0, h1, ?_, ?_⟩
  · refine minpoly_eq_X_pow_sub_C (v := v) he hτ hτ0 hτ1 fun b hb ↦ ?_
    obtain ⟨a, ha⟩ := hval b b.2
    obtain ⟨n, hn⟩ := hK a fun h ↦ hb (Subtype.ext (v.zero_iff.1 (by rw [← ha, h]; simp)))
    exact ⟨n, ha.symm.trans hn⟩
  · exact adjoin_range_eq_adjoin_simple hv.natCast hσ hEM he.ne' hτM
      (hτ ▸ algebraMap_mem _ ϖ) hτ0 hE hE'

end SectionConjecture.Phase2
