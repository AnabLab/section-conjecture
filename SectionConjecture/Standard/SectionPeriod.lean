import SectionConjecture.Foundations.CurveJacobian
import SectionConjecture.Standard.AbelJacobiSystem
import SectionConjecture.Standard.CocycleRepresentatives
import SectionConjecture.Standard.LocalTateH1Finite
import SectionConjecture.Standard.PadicSylow
import SectionConjecture.Standard.SectionDivision

/-!
# Invariant divisor classes of degree prime to `q` on a curve with a section

Let `X` be a smooth projective curve with function field `F` over a finite extension `k` of `ℚ_p`,
`J` its Jacobian and `q ≠ p` a prime. If `π₁(X) → G_k` has a section, then `X_{k̄}` has a Galois
invariant divisor class of degree prime to `q` (`exists_invariant_class_of_section`). This is the
part away from `p` of J. Stix, *On the period-index problem in light of the section conjecture*,
Amer. J. Math. 132 (2010), 157–180, arXiv:0802.4125, Corollary 14 (§5.2).

The period of `X` is the order of the class `[Pic¹_X] ∈ H¹(k, J)`, the class of the cocycle
`σ ↦ [σ x₀ - x₀]` for a point `x₀ ∈ X(k̄)`.
* The groups `H¹(k, J[q^n])` have bounded order (`exists_card_H1_levelZ_le`), by Tate's local
  Euler characteristic formula and local duality. So one power `q^e` kills the `q`-primary part of
  `H¹(k, J)`: `q^e c` is a coboundary for every cocycle `c` with values in some `J[q^r]`
  (`exists_pow_nsmul_eq_coboundary`).
* The section gives a cocycle `c` with `q^e c(σ) = [σ x₀ - x₀]` (`exists_cocycle_of_section`).
* Some `d > 0` kills `[Pic¹_X]`: the poles of a nonconstant function in `F` form an invariant
  divisor (`exists_invariant_divisor_pos`). Write `d = q^a m` with `q ∤ m`. Then `m [c]` is killed
  by a power of `q`, so `m q^e [c] = m [Pic¹_X]` vanishes, and there is an invariant class of
  degree `m`.

This is the argument of D. Harari and T. Szamuely, *Galois sections for abelianized fundamental
groups*, Math. Ann. 344 (2009), 779–800, arXiv:0808.2556: Theorem 1.2 (a section makes the class
divisible), Fact 3.2 (`H¹(k, A)` is a finite group plus a power of `ℚ_p/ℤ_p`) and the proof of
Proposition 3.3 (so a divisible class has order a power of `p`). Stix argues dually: the Brauer
obstruction vanishes on torsion classes (Proposition 12), `Pic⁰_X(k)` is a finite group times a
pro-`p` group (Mattuck), and the order of `Pic⁰_X(k) / Pic⁰(X)` is the period (Theorem 9, due to
Roquette and Lichtenbaum). The argument here does not need Theorem 9.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory SAV AbelKummer ConstantExtension Module
open scoped TensorProduct

/-! ### The `q`-primary part of `H¹(k, A)` -/

section Bound

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] (A : AbVar k) {q : ℕ} [Fact q.Prime]

include p in
/-- For `k` finite over `ℚ_p` and a prime `q ≠ p`, the orders of `H¹(G_k, A[q^n])` are bounded
(compare `TateLevels.exists_card_H1_le`). -/
theorem exists_card_H1_levelZ_le (hqp : q ≠ p) :
    ∃ B : ℕ, ∀ n, Finite (continuousCohomology 1 (TateLevels.levelZ A k q n)) ∧
      Nat.card (continuousCohomology 1 (TateLevels.levelZ A k q n)) ≤ B := by
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] k
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] k
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] k
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨B₀, hB₀⟩ := TateLevels.exists_card_H0_le A k q
  obtain ⟨B₂, hB₂⟩ := TateLevels.exists_card_H2_le A k q
  refine ⟨B₀ * B₂, fun n ↦ ⟨TateLevels.finite_H1 A k q n, ?_⟩⟩
  have hM := TateLevels.isFiniteDiscreteRep_levelZ A k q n
  rw [card_continuousCohomology_one_padic p k _ ⟨hM.finite, hM.discrete, hM.continuous_action⟩]
  have hv : padicValNat p (Nat.card (TateLevels.levelZ A k q n)) = 0 := by
    rw [show Nat.card (TateLevels.levelZ A k q n) = _ from
      card_tateModuleLevel_eq A (AlgebraicClosure k) q n, ← pow_mul]
    refine padicValNat.eq_zero_of_not_dvd fun h ↦ hqp ?_
    exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)).mp
      ((Fact.out : p.Prime).dvd_of_dvd_pow h)).symm
  rw [hv, mul_zero, pow_zero, mul_one]
  exact Nat.mul_le_mul (hB₀ n) (hB₂ n)

include p in
/-- **One power of `q` kills the `q`-primary part of `H¹(k, A)`**, for `k` finite over `ℚ_p` and
`q ≠ p`: there is `e` such that `q^e c` is a coboundary for every continuous cocycle
`c : G_k → A(k̄)` killed by a power of `q`. -/
theorem exists_pow_nsmul_eq_coboundary (hqp : q ≠ p) (Kb : Type) [Field Kb] [Algebra k Kb]
    [IsAlgClosure k Kb] :
    ∃ e : ℕ, ∀ (r : ℕ) (c : Gal(Kb / k) → A.Point Kb), IsLocallyConstant c →
      (∀ σ τ, c (σ * τ) = c σ + A.map σ.toAlgHom (c τ)) → (∀ σ, q ^ r • c σ = 0) →
        ∃ t : A.Point Kb, ∀ σ, q ^ e • c σ = A.map σ.toAlgHom t - t := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨B, hB⟩ := exists_card_H1_levelZ_le p A hqp
  refine ⟨B, fun r c hc hcoc hr ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := hB r
  let φ : AlgebraicClosure k ≃ₐ[k] Kb := IsAlgClosure.equiv k _ _
  let M := TateLevels.levelZ A k q r
  have hX := TateLevels.continuous_levelZ_action A k q r
  -- the cocycle, transported to `AlgebraicClosure k`
  let c' : Field.absoluteGaloisGroup k → M := fun σ ↦
    (⟨A.map φ.symm.toAlgHom (c (φ.autCongr σ)), AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [← map_nsmul, hr, map_zero])⟩ : TauCeti.TateModuleLevel q (A.Point (AlgebraicClosure k)) r)
  have hc' : IsLocallyConstant c' := by
    refine IsLocallyConstant.desc c' (fun x : M ↦
      ((show TauCeti.TateModuleLevel q (A.Point (AlgebraicClosure k)) r from x) :
        A.Point (AlgebraicClosure k))) ?_ Subtype.val_injective
    exact (hc.comp_continuous (continuous_algEquiv_autCongr φ)).comp (A.map φ.symm.toAlgHom)
  have hmem : c' ∈ contZ1 M := by
    refine mem_contZ1_iff.mpr ⟨hc'.continuous,
      fun σ τ : Gal(AlgebraicClosure k / k) ↦ Subtype.ext ?_⟩
    change A.map φ.symm.toAlgHom (c (φ.autCongr (σ * τ))) =
      A.map φ.symm.toAlgHom (c (φ.autCongr σ)) +
        A.map σ.toAlgHom (A.map φ.symm.toAlgHom (c (φ.autCongr τ)))
    have h1 : c (φ.autCongr (σ * τ)) = c (φ.autCongr σ) +
        A.map (φ.autCongr σ).toAlgHom (c (φ.autCongr τ)) :=
      (congrArg c (map_mul φ.autCongr σ τ)).trans (hcoc _ _)
    have h2 : φ.symm.toAlgHom.comp (φ.autCongr σ).toAlgHom = σ.toAlgHom.comp φ.symm.toAlgHom :=
      AlgHom.ext fun x ↦ φ.symm_apply_apply (σ (φ.symm x))
    refine (congrArg _ h1).trans ?_
    rw [map_add, ← A.map_comp, ← A.map_comp, h2]
  let x := cocycleClass hX ⟨c', hmem⟩
  have hx : q ^ r • x = 0 := by
    rw [← map_nsmul]
    refine (congrArg (cocycleClass hX) (Subtype.ext (funext fun σ ↦ Subtype.ext ?_))).trans
      (map_zero _)
    change q ^ r • A.map φ.symm.toAlgHom (c (φ.autCongr σ)) = 0
    rw [← map_nsmul, hr, map_zero]
  have hxB : q ^ B • x = 0 := by
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp
      (addOrderOf_dvd_of_nsmul_eq_zero hx)
    have h1 : q ^ j ≤ B := hj ▸ (Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard x)).trans hcard
    refine addOrderOf_dvd_iff_nsmul_eq_zero.mp (hj ▸ pow_dvd_pow q ?_)
    exact (Nat.lt_pow_self (Fact.out : q.Prime).one_lt).le.trans h1
  rw [← map_nsmul] at hxB
  obtain ⟨t, ht⟩ := coboundary_of_cocycleClass_eq_zero hX _ hxB
  let t' : A.Point (AlgebraicClosure k) :=
    ((show TauCeti.TateModuleLevel q (A.Point (AlgebraicClosure k)) r from t) :
      A.Point (AlgebraicClosure k))
  refine ⟨A.map φ.toAlgHom t', fun σ ↦ ?_⟩
  have h := congrArg (fun x : M ↦
    ((show TauCeti.TateModuleLevel q (A.Point (AlgebraicClosure k)) r from x) :
      A.Point (AlgebraicClosure k))) (ht (φ.symm.autCongr σ))
  change q ^ B • A.map φ.symm.toAlgHom (c (φ.autCongr (φ.symm.autCongr σ))) =
    A.map (φ.symm.autCongr σ).toAlgHom t' - t' at h
  have hφ : φ.autCongr (φ.symm.autCongr σ) = σ := φ.autCongr.apply_symm_apply σ
  have h' := congrArg (A.map φ.toAlgHom) h
  rw [hφ, map_nsmul, map_sub, ← A.map_comp, ← A.map_comp] at h'
  have e1 : φ.toAlgHom.comp φ.symm.toAlgHom = AlgHom.id k Kb := by ext x; simp
  have e2 : φ.toAlgHom.comp (φ.symm.autCongr σ).toAlgHom = σ.toAlgHom.comp φ.toAlgHom :=
    AlgHom.ext fun x ↦ φ.apply_symm_apply (σ (φ x))
  rw [e1, A.map_id, e2, A.map_comp] at h'
  exact h'

end Bound

/-! ### Divisors -/

section Divisors

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k]
  [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
  [IsFractionRing (k ⊗[K] E) L] [IsAlgClosed k]

/-- The poles of a nonconstant function of `E` form a Galois invariant divisor of positive
degree on `X_k`. -/
theorem exists_invariant_divisor_pos (hL : TauCeti.IsFunctionField k L) {x : E}
    (hx : Transcendental K x) :
    ∃ D : TauCeti.Divisor k L, 0 < TauCeti.Divisor.degree D ∧ ∀ σ : k ≃ₐ[K] k,
      transport σ.toRingEquiv (extendConstants (E := E) (L := L) σ)
        (extendConstants_algebraMap_const σ) D = D := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  let u : Eˣ := Units.mk0 x hx0
  let v : Lˣ := Units.map (inc (K := K) k L).toMonoidHom u
  have htr : Transcendental k (v : L) := inc_transcendental_of_isAlgClosed hx
  refine ⟨TauCeti.Divisor.poles hL v, ?_, fun σ ↦ transport_poles_inc hL σ u⟩
  have : FiniteDimensional (IntermediateField.adjoin k {(v : L)}) L :=
    hL.finiteDimensional_adjoin htr
  rw [TauCeti.Divisor.degree_poles hL v htr]
  exact_mod_cast Module.finrank_pos

end Divisors

/-! ### The invariant class of degree prime to `q` -/

/-- **The period of a curve with a section is prime to every `q ≠ p`.** Let `X` be a smooth
projective curve with function field `F` over a finite extension `k` of `ℚ_p`, such that
`π₁(X) → G_k` has a section, and let `q ≠ p` be a prime. Then on `X_{k̄}`, with function field `L`,
there is a divisor of degree prime to `q` whose class is Galois invariant. This is the part away
from `p` of J. Stix, *On the period-index problem in light of the section conjecture*,
arXiv:0802.4125, Corollary 14 (§5.2). -/
theorem exists_invariant_class_of_section (p : ℕ) [Fact p.Prime] {k F : Type} [Field k]
    [CharZero k] [Field F] [Algebra k F] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (hF : IsCurveFunctionField k F) (s : GaloisSection k F) {q : ℕ} [Fact q.Prime] (hqp : q ≠ p)
    {L : Type} [Field L] [Algebra (Kbar k F) L] [Algebra (Kbar k F ⊗[k] F) L]
    [IsScalarTower (Kbar k F) (Kbar k F ⊗[k] F) L] [IsFractionRing (Kbar k F ⊗[k] F) L]
    (hL : TauCeti.IsFunctionField (Kbar k F) L) :
    ∃ D : TauCeti.Divisor (Kbar k F) L, ¬ (q : ℤ) ∣ TauCeti.Divisor.degree D ∧
      ∀ σ : Kbar k F ≃ₐ[k] Kbar k F, ∃ f : Lˣ, TauCeti.Divisor.principal hL f =
        transport σ.toRingEquiv (extendConstants (E := F) (L := L) σ)
          (extendConstants_algebraMap_const σ) D - D := by
  have : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  have hq : q.Prime := Fact.out
  obtain ⟨𝒥⟩ := hF.model.exists_abelJacobiSystem
  let J := ofTC 𝒥.J
  obtain ⟨R₀⟩ := TauCeti.Place.nonempty hL
  let x₀ := tensorCentre hF.toModel hL R₀
  let α := fun R : TauCeti.Place (Kbar k F) L ↦ pointDiff 𝒥 x₀ (tensorCentre hF.toModel hL R)
  obtain ⟨-, hprin, hsurj⟩ := 𝒥.toJacobianData.abel_jacobi hF.toModel hF.flat_toModel
    hF.mono_toModel hL (hF.model.rationalPointOfSpec x₀)
  -- the cocycle of the torsor `Pic¹`, and the action on Abel sums
  let c₀ (σ : GK k F) : J.Point (Kbar k F) := pointDiff 𝒥 x₀ (specMap σ.toAlgHom ≫ x₀)
  have hdeg (R : TauCeti.Place (Kbar k F) L) : R.degree = 1 :=
    R.degree_eq_one_of_isAlgClosed_of_isFunctionField hL
  have hα (σ : GK k F) (D : TauCeti.Divisor (Kbar k F) L) :
      abelSum α (transport σ.toRingEquiv (extendConstants (E := F) (L := L) σ)
        (extendConstants_algebraMap_const σ) D) =
        J.map σ.toAlgHom (abelSum α D) + TauCeti.Divisor.degree D • c₀ σ := by
    refine abelSum_transport_add _ _ _ hdeg α (J.map σ.toAlgHom) (c₀ σ) (fun R ↦ ?_) D
    exact (congrArg (pointDiff 𝒥 x₀) (tensorCentre_transport hF.toModel hL σ R)).trans
      (abelValue_specMap 𝒥 σ x₀ _)
  -- the class of `Pic¹` has finite order
  obtain ⟨x, hx⟩ : ∃ x : F, Transcendental k x := by
    have : Algebra.Transcendental k F := by
      rw [← trdeg_ne_zero_iff, hF.trdeg_eq_one]
      exact one_ne_zero
    exact Algebra.Transcendental.transcendental
  obtain ⟨P, hPpos, hP⟩ := exists_invariant_divisor_pos (E := F) hL hx
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hPpos.le
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hPpos.ne' hd
  let u := abelSum α P
  have hu (σ : GK k F) : d • c₀ σ = u - J.map σ.toAlgHom u := by
    have h := hα σ P
    rw [hP σ, hd, natCast_zsmul] at h
    rw [eq_sub_iff_add_eq, add_comm]
    exact h.symm
  obtain ⟨a, m, hqm, ham⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd0 q hq.ne_one
  obtain ⟨e, he⟩ := exists_pow_nsmul_eq_coboundary p J hqp (Kbar k F)
  -- the section divides the class by `q ^ e`
  obtain ⟨c, hc, hcoc, hcN⟩ := exists_cocycle_of_section 𝒥 hF.toModel x₀ s (pow_pos hq.pos e)
  obtain ⟨v, hv⟩ := PowAPI.surj J (Kbar k F) (pow_pos hq.pos (e + a)) u
  change q ^ (e + a) • v = u at hv
  have hloc : IsLocallyConstant fun σ : GK k F ↦ J.map σ.toAlgHom v :=
    isLocallyConstant_map_apply v
  obtain ⟨t, ht⟩ := he (e + a) (fun σ ↦ m • c σ - (v - J.map σ.toAlgHom v))
    ((hc.comp (m • ·)).sub ((IsLocallyConstant.const v).sub hloc))
    (fun σ τ ↦ by
      have hmap : J.map (σ * τ).toAlgHom v = J.map σ.toAlgHom (J.map τ.toAlgHom v) :=
        J.map_comp σ.toAlgHom τ.toAlgHom v
      rw [hcoc, hmap, map_sub, map_sub, map_nsmul, smul_add]
      abel)
    (fun σ ↦ by
      have h1 : q ^ (e + a) • m • c σ = d • c₀ σ := by
        rw [ham, show c₀ σ = q ^ e • c σ from (hcN σ).symm, smul_smul, smul_smul]
        congr 1
        ring
      rw [smul_sub, h1, hu, smul_sub, ← map_nsmul, hv, sub_self])
  let w := t - q ^ e • v
  have hw (σ : GK k F) : m • c₀ σ = J.map σ.toAlgHom w - w := by
    have h := ht σ
    have h1 : q ^ e • m • c σ = m • c₀ σ := by rw [smul_comm, hcN σ]
    rw [smul_sub, h1, sub_eq_iff_eq_add] at h
    rw [h]
    simp only [w, map_sub, map_nsmul, smul_sub]
    abel
  -- correct `m R₀` by a divisor of degree zero with class `w`
  obtain ⟨E, hE, hEw⟩ := hsurj w
  change abelSum α E = w at hEw
  let D : TauCeti.Divisor (Kbar k F) L := Finsupp.single R₀ (m : ℤ) - E
  have hDdeg : TauCeti.Divisor.degree D = m := by
    rw [map_sub, hE, TauCeti.Divisor.degree_single, hdeg, Nat.cast_one, mul_one, sub_zero]
  have hDα : abelSum α D = -w := by
    rw [map_sub, hEw, abelSum_single, show α R₀ = 0 from pointDiff_self 𝒥 x₀, smul_zero, zero_sub]
  refine ⟨D, by rwa [hDdeg, Int.natCast_dvd_natCast], fun σ ↦ hprin _ ?_ ?_⟩
  · rw [map_sub, sub_eq_zero]
    exact degree_transport _ _ _ D
  · change abelSum α _ = 0
    rw [map_sub, hα, hDα, hDdeg, natCast_zsmul, hw, map_neg]
    abel

end SectionConjecture.Standard
