import SectionConjecture.PartI.MetroResidueDisk
import SectionConjecture.PartI.HenselLift

/-!
# The residue disk of a standard étale chart (part (b) of `exists_modelDisks`, the algebra)

Step D3.8 of #869 (`exists_residueDisks_kummer`, `MetroDisks.lean`) uses, at each closed point `x`
of the special fibre of a good model `𝒳` of `F/ℂ_p`, the residue disk `]x[` as a `ResidueDisk`
(`MetroResidueDisk.lean`): the local ring `𝒪_{𝒳,x}` inside `F`, a coordinate `t` and the
expansion `𝒪_{𝒳,x} → 𝒪_{ℂ_p}[[T]]` in `t`. `ModelDisks.lean` reduces its construction to a
standard étale chart at `x` (`exists_standardEtaleChart`, the geometry) and the lemma here,
which builds the disk from such a chart by commutative algebra alone.

The chart is an `𝒪_{ℂ_p}`-algebra `S`, standard étale over `𝒪_{ℂ_p}[t]`, embedded in `F` by `ι`,
with a point `ψ : S → κ = 𝔽̄_p`; the local ring at `x` is the localization of `S` at `ker ψ`, and
the Gauss valuation ring `O_Y` is its localization at `𝔪S`.

The first part proves what the construction needs about a standard étale algebra `S` over
`O[t₀]`, for a local ring `O`, and an expansion `e : S → O[[T]]` with `e(t₀) = c + T` (given by
Hensel lifting, `HenselLift.lean`):
* `S` is unramified at a point `ψ : S → κ`: `ker ψ ⊂ (t₀ − c) S_ψ + 𝔪 S_ψ`
  (`exists_mul_sub_mul_mem_of_isStandardEtale`);
* the reduction `S/𝔪S → κ[[T]]` of `e` is injective when `𝔪S` is prime
  (`mem_of_map_residue_eq_zero`);
* if `Tⁿ` divides the reduction of `e(a)`, then `a ≡ (t₀ − c)ⁿ b` modulo `𝔪S`, up to a unit at `ψ`
  (`exists_mul_sub_pow_mul_mem`).

The second part builds the disk (`exists_residueDisk_of_standardEtale`).
-/

noncomputable section

open IsLocalRing

namespace SectionConjecture

/-! ### Standard étale algebras over `O[t₀]` -/

/-- **Elements of a standard étale algebra are integral up to a unit.** With
`S = R[X, 1/g]/(f)`, `f` monic, every `s ∈ S` times a power of the unit `g(x)` is a polynomial in
the root `x` of `f`, hence integral over `R`. -/
theorem exists_isUnit_mul_isIntegral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsStandardEtale R S] (s : S) : ∃ u : S, IsUnit u ∧ IsIntegral R (u * s) := by
  obtain ⟨Q⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := S)
  obtain ⟨q, n, hq⟩ := Q.exists_mul_aeval_x_g_pow_eq_aeval_x s
  have hx : IsIntegral R Q.x :=
    ⟨Q.f, Q.monic_f, by simpa [Polynomial.aeval_def] using Q.hasMap.1⟩
  refine ⟨Polynomial.aeval Q.x Q.g ^ n, Q.hasMap.2.pow n, ?_⟩
  rw [mul_comm, hq]
  exact .of_mem_of_fg _ hx.fg_adjoin_singleton _ (Polynomial.aeval_mem_adjoin_singleton _ _)

open Polynomial in
/-- **An injectivity criterion.** Let `S` be a domain over `R` in which every element is integral
over `R` up to a unit. A ring map `e : S → T` is injective if it kills no nonzero element of the
image of `R`: a nonzero `x ∈ ker e`, integral over `R`, divides the nonzero lowest coefficient of
its integral equation. -/
theorem injective_of_forall_isIntegral {R S T : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [CommRing T]
    (hint : ∀ s : S, ∃ u : S, IsUnit u ∧ IsIntegral R (u * s)) (e : S →+* T)
    (he : ∀ r : R, e (algebraMap R S r) = 0 → algebraMap R S r = 0) :
    Function.Injective e := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  by_contra hs0
  obtain ⟨u, hu, q, hqm, hq⟩ := hint s
  have hx0 : u * s ≠ 0 := mul_ne_zero hu.ne_zero hs0
  have hex : e (u * s) = 0 := by rw [map_mul, hs, mul_zero]
  have hqS : q.map (algebraMap R S) ≠ 0 := (hqm.map _).ne_zero
  set k := (q.map (algebraMap R S)).natTrailingDegree with hk
  have hk0 : (q.map (algebraMap R S)).coeff k ≠ 0 := mt trailingCoeff_eq_zero.mp hqS
  clear_value k
  obtain ⟨q', hq'⟩ : X ^ k ∣ q.map (algebraMap R S) :=
    X_pow_dvd_iff.mpr fun d hd => coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have hev : (q.map (algebraMap R S)).eval (u * s) = 0 := by rw [eval_map]; exact hq
  rw [hq', eval_mul, eval_pow, eval_X] at hev
  have hq'x : q'.eval (u * s) = 0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hx0)
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := q')
  have h0 : q'.coeff 0 = -(u * s * r.eval (u * s)) := by
    have := congrArg (eval (u * s)) hr
    simp only [eval_sub, eval_C, eval_mul, eval_X, hq'x] at this
    linear_combination -this
  have hc : (q.map (algebraMap R S)).coeff k = q'.coeff 0 := by
    rw [hq', coeff_X_pow_mul']
    simp
  rw [coeff_map] at hk0 hc
  apply hk0
  apply he
  rw [hc, h0, map_neg, map_mul, hex, zero_mul, neg_zero]

/-- `K₀[t] → K₀[[T]]`, `t ↦ c + T`, is injective: it is `t ↦ T` after the shift `t ↦ t + c`. -/
theorem injective_aeval_C_add_X {K₀ : Type*} [CommRing K₀] (c : K₀) :
    Function.Injective (MvPolynomial.aeval (fun _ : Fin 1 => PowerSeries.C c + PowerSeries.X) :
      MvPolynomial (Fin 1) K₀ →ₐ[K₀] PowerSeries K₀) := by
  let σ : MvPolynomial (Fin 1) K₀ →ₐ[K₀] MvPolynomial (Fin 1) K₀ :=
    MvPolynomial.aeval fun _ => MvPolynomial.X 0 + MvPolynomial.C c
  let τ : MvPolynomial (Fin 1) K₀ →ₐ[K₀] MvPolynomial (Fin 1) K₀ :=
    MvPolynomial.aeval fun _ => MvPolynomial.X 0 - MvPolynomial.C c
  have hτσ : τ.comp σ = AlgHom.id _ _ := by
    ext i
    fin_cases i
    simp [σ, τ]
  let e₁ : MvPolynomial (Fin 1) K₀ ≃ₐ[K₀] Polynomial K₀ :=
    MvPolynomial.uniqueAlgEquiv K₀ (Fin 1)
  have h : (MvPolynomial.aeval (fun _ : Fin 1 => PowerSeries.C c + PowerSeries.X) :
      MvPolynomial (Fin 1) K₀ →ₐ[K₀] PowerSeries K₀) =
      ((Polynomial.coeToPowerSeries.algHom K₀).comp e₁.toAlgHom).comp σ := by
    ext i
    fin_cases i
    simp [σ, e₁, add_comm]
  have hσ : Function.Injective σ :=
    Function.LeftInverse.injective (g := τ) fun q => congrArg (fun φ => φ q) hτσ
  have hc : Function.Injective
      (Polynomial.coeToPowerSeries.algHom K₀ : Polynomial K₀ →ₐ[K₀] PowerSeries K₀) := by
    intro a b hab
    simp only [Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self,
      PowerSeries.map_id, id] at hab
    exact Polynomial.coe_injective K₀ hab
  rw [h, AlgHom.coe_comp, AlgHom.coe_comp]
  exact Function.Injective.comp (Function.Injective.comp hc e₁.injective) hσ

open Polynomial in
/-- Taylor expansion to first order: `f = f(b) + (X − b) q`, and then `f' = q + (X − b) q'`. -/
theorem exists_eq_C_eval_add_X_sub_C_mul {R : Type*} [CommRing R] (f : R[X]) (b : R) :
    ∃ q : R[X], f = C (f.eval b) + (X - C b) * q ∧ derivative f = q + (X - C b) * derivative q := by
  refine ⟨f /ₘ (X - C b), ?_, ?_⟩
  · conv_lhs => rw [← modByMonic_add_div f (X - C b)]
    rw [modByMonic_X_sub_C_eq_C_eval]
  · conv_lhs => rw [← modByMonic_add_div f (X - C b)]
    simp [derivative_mul]

/-- **A standard étale algebra over `O[t₀]` is unramified at a point** with values in the residue
field `κ` of the local ring `O`. Let `c ∈ O` lift `ψ(t₀)`. Then `ker ψ ⊂ (t₀ − c) S_ψ + 𝔪 S_ψ`:
every `a` with `ψ(a) = 0` has `s a ≡ (t₀ − c) b` modulo `𝔪S`, with `ψ(s) ≠ 0`.

Proof. The elements `a` with `s (a − r) ∈ (t₀ − c, 𝔪)` for some `r ∈ O` and some `s` with
`ψ(s) ≠ 0` form a subring, closed under inverses of units. It contains `O[t₀]`, and the root `x`
of `f`: with `x₀ ∈ O` lifting `ψ(x)`, the Taylor expansion `f = f(x₀) + (X − x₀) q` gives
`(x − x₀) q(x) = −f(x₀) ∈ (t₀ − c, 𝔪)`, and `ψ(q(x)) = ψ(f'(x)) ≠ 0` as `f'(x)` is a unit. So it
is all of `S`, and `r ∈ 𝔪` when `ψ(a) = 0`. -/
theorem exists_mul_sub_mul_mem_of_isStandardEtale {O S : Type*} [CommRing O] [IsLocalRing O]
    [CommRing S] [Algebra O S] [Algebra (MvPolynomial (Fin 1) O) S]
    [IsScalarTower O (MvPolynomial (Fin 1) O) S]
    [Algebra.IsStandardEtale (MvPolynomial (Fin 1) O) S]
    (ψ : S →ₐ[O] ResidueField O) (c : O)
    (hc : ψ (algebraMap (MvPolynomial (Fin 1) O) S (MvPolynomial.X 0)) = residue O c) (a : S)
    (ha : ψ a = 0) :
    ∃ s b : S, ψ s ≠ 0 ∧ s * a - (algebraMap (MvPolynomial (Fin 1) O) S (MvPolynomial.X 0) -
      algebraMap O S c) * b ∈ (maximalIdeal O).map (algebraMap O S) := by
  set t₁ := algebraMap (MvPolynomial (Fin 1) O) S (MvPolynomial.X 0) - algebraMap O S c
  set J := (maximalIdeal O).map (algebraMap O S)
  set J' := Ideal.span {t₁} ⊔ J
  have hψO : ∀ r : O, ψ (algebraMap O S r) = residue O r := fun r => by
    rw [AlgHom.commutes, IsLocalRing.ResidueField.algebraMap_eq]
  have hJ : ∀ r ∈ maximalIdeal O, algebraMap O S r ∈ J := fun r hr => Ideal.mem_map_of_mem _ hr
  have hψJ : ∀ y ∈ J', ψ y = 0 := by
    intro y hy
    have hle : J' ≤ RingHom.ker ψ := by
      refine sup_le ?_ ?_
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
        simp [t₁, hc, hψO]
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        simpa [RingHom.mem_ker, hψO] using (residue_eq_zero_iff r).mpr hr
    exact hle hy
  have hres : ∀ (a r : _) (s : S), ψ s ≠ 0 → s * (a - algebraMap O S r) ∈ J' →
      ψ a = residue O r := by
    intro a r s hs h
    have := hψJ _ h
    rw [map_mul, map_sub, hψO, mul_eq_zero] at this
    exact sub_eq_zero.mp (this.resolve_left hs)
  let T : Subring S :=
    { carrier := {a | ∃ r : O, ∃ s : S, ψ s ≠ 0 ∧ s * (a - algebraMap O S r) ∈ J'}
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro a a' ⟨r, s, hs, h⟩ ⟨r', s', hs', h'⟩
        refine ⟨r + r', s * s', by simp [hs, hs'], ?_⟩
        have : s * s' * (a + a' - algebraMap O S (r + r')) =
            s' * (s * (a - algebraMap O S r)) + s * (s' * (a' - algebraMap O S r')) := by
          rw [map_add]; ring
        rw [this]
        exact J'.add_mem (J'.mul_mem_left _ h) (J'.mul_mem_left _ h')
      mul_mem' := by
        rintro a a' ⟨r, s, hs, h⟩ ⟨r', s', hs', h'⟩
        refine ⟨r * r', s * s', by simp [hs, hs'], ?_⟩
        have : s * s' * (a * a' - algebraMap O S (r * r')) =
            s' * a' * (s * (a - algebraMap O S r)) +
              s * algebraMap O S r * (s' * (a' - algebraMap O S r')) := by
          rw [map_mul]; ring
        rw [this]
        exact J'.add_mem (J'.mul_mem_left _ h) (J'.mul_mem_left _ h')
      neg_mem' := by
        rintro a ⟨r, s, hs, h⟩
        refine ⟨-r, s, hs, ?_⟩
        have : s * (-a - algebraMap O S (-r)) = -(s * (a - algebraMap O S r)) := by
          rw [map_neg]; ring
        rw [this]
        exact J'.neg_mem h }
  have hT : ∀ y, y ∈ T ↔ ∃ r : O, ∃ s : S, ψ s ≠ 0 ∧ s * (y - algebraMap O S r) ∈ J' :=
    fun _ => Iff.rfl
  have hO : ∀ r : O, algebraMap O S r ∈ T := fun r => (hT _).mpr ⟨r, 1, by simp, by simp⟩
  have hinv : ∀ u : Sˣ, (u : S) ∈ T → ((u⁻¹ : Sˣ) : S) ∈ T := by
    intro u hu
    obtain ⟨r, s, hs, h⟩ := (hT _).mp hu
    have hr : IsUnit r := by
      rw [← residue_ne_zero_iff_isUnit, ← hres _ r s hs h]
      exact (u.isUnit.map ψ).ne_zero
    refine (hT _).mpr ⟨↑hr.unit⁻¹, s * u, by simp [hs, (u.isUnit.map ψ).ne_zero], ?_⟩
    have : s * u * (↑u⁻¹ - algebraMap O S ↑hr.unit⁻¹) =
        -(algebraMap O S ↑hr.unit⁻¹ * (s * (u - algebraMap O S r))) := by
      have h1 : algebraMap O S ↑hr.unit⁻¹ * algebraMap O S r = 1 := by
        rw [← map_mul, ← map_one (algebraMap O S)]
        congr 1
        exact hr.val_inv_mul
      linear_combination (-(s : S)) * h1 + s * Units.mul_inv u
    rw [this]
    exact J'.neg_mem (J'.mul_mem_left _ h)
  have ht₀ : algebraMap (MvPolynomial (Fin 1) O) S (MvPolynomial.X 0) ∈ T :=
    (hT _).mpr ⟨c, 1, by simp, by rw [one_mul]; exact Ideal.mem_sup_left (Ideal.subset_span rfl)⟩
  have hB : ∀ q : MvPolynomial (Fin 1) O, algebraMap _ S q ∈ T := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact hO r
    | add q q' hq hq' => rw [map_add]; exact T.add_mem hq hq'
    | mul_X q i hq =>
      rw [map_mul, Subsingleton.elim i 0]
      exact T.mul_mem hq ht₀
  obtain ⟨Q⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation
    (R := MvPolynomial (Fin 1) O) (S := S)
  have hx : Q.x ∈ T := by
    obtain ⟨x₀, hx₀⟩ := residue_surjective (ψ Q.x)
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : MvPolynomial (Fin 1) O, algebraMap _ S b₀ = algebraMap O S x₀ :=
      ⟨algebraMap O _ x₀, (IsScalarTower.algebraMap_apply _ _ _ _).symm⟩
    obtain ⟨q, hf, hf'⟩ := exists_eq_C_eval_add_X_sub_C_mul Q.f b₀
    have h1 : algebraMap _ S (Q.f.eval b₀) + (Q.x - algebraMap O S x₀) * Polynomial.aeval Q.x q =
        0 := by
      have := congrArg (Polynomial.aeval Q.x) hf
      rw [Q.hasMap.1, map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
        Polynomial.aeval_C, hb₀] at this
      exact this.symm
    have hψx : ψ (Q.x - algebraMap O S x₀) = 0 := by rw [map_sub, hψO, hx₀, sub_self]
    have hw : ψ (Polynomial.aeval Q.x q) ≠ 0 := by
      have hd := congrArg (fun φ => ψ (Polynomial.aeval Q.x φ)) hf'
      simp only [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hb₀,
        hψx, zero_mul, add_zero] at hd
      rw [← hd]
      exact (Q.hasMap.isUnit_derivative_f.map ψ).ne_zero
    obtain ⟨r, s, hs, hmem⟩ := (hT _).mp (hB (Q.f.eval b₀))
    have hψ0 : ψ (algebraMap _ S (Q.f.eval b₀)) = 0 := by
      have := congrArg ψ h1
      rwa [map_add, map_mul, hψx, zero_mul, add_zero, map_zero] at this
    have hr : r ∈ maximalIdeal O := by
      rw [← residue_eq_zero_iff, ← hres _ r s hs hmem, hψ0]
    refine (hT _).mpr ⟨x₀, s * Polynomial.aeval Q.x q, by rw [map_mul]; exact mul_ne_zero hs hw, ?_⟩
    have : s * Polynomial.aeval Q.x q * (Q.x - algebraMap O S x₀) =
        -(s * (algebraMap _ S (Q.f.eval b₀) - algebraMap O S r) + s * algebraMap O S r) := by
      linear_combination s * h1
    rw [this]
    exact J'.neg_mem (J'.add_mem hmem (J'.mul_mem_left _ (Ideal.mem_sup_right (hJ r hr))))
  have haeval : ∀ q : Polynomial (MvPolynomial (Fin 1) O), Polynomial.aeval Q.x q ∈ T := by
    intro q
    rw [Polynomial.aeval_eq_sum_range]
    refine T.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact T.mul_mem (hB _) (T.pow_mem hx _)
  have hall : ∀ y : S, y ∈ T := by
    intro y
    obtain ⟨q, n, hq⟩ := Q.exists_mul_aeval_x_g_pow_eq_aeval_x y
    have hu := Q.hasMap.2.pow n
    have : y = Polynomial.aeval Q.x q * ((hu.unit⁻¹ : Sˣ) : S) := by
      rw [← hq, mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [this]
    exact T.mul_mem (haeval q) (hinv _ (by rw [IsUnit.unit_spec]; exact T.pow_mem (haeval _) n))
  obtain ⟨r, s, hs, hmem⟩ := (hT _).mp (hall a)
  have hr : r ∈ maximalIdeal O := by rw [← residue_eq_zero_iff, ← hres _ r s hs hmem, ha]
  have hsa : s * a ∈ J' := by
    have := J'.add_mem hmem (J'.mul_mem_left s (Ideal.mem_sup_right (hJ r hr)))
    rwa [← mul_add, sub_add_cancel] at this
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hsa
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  refine ⟨s, b, hs, ?_⟩
  rw [← hyz, mul_comm b t₁, add_sub_cancel_left]
  exact hz

section Reduction

variable {O S : Type*} [CommRing O] [IsLocalRing O] [CommRing S] [Algebra O S]

/-- The reduction modulo `𝔪` of an `O`-algebra map `e : S → O[[T]]` kills `𝔪S`. -/
theorem map_residue_eq_zero_of_mem (e : S →ₐ[O] PowerSeries O) {y : S}
    (hy : y ∈ (maximalIdeal O).map (algebraMap O S)) :
    PowerSeries.map (residue O) (e y) = 0 := by
  have hle : (maximalIdeal O).map (algebraMap O S) ≤
      RingHom.ker ((PowerSeries.map (residue O)).comp e.toRingHom) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.commutes, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, PowerSeries.map_C]
    rw [(residue_eq_zero_iff r).mpr hr, map_zero]
  exact hle hy

variable [Algebra (MvPolynomial (Fin 1) O) S] [IsScalarTower O (MvPolynomial (Fin 1) O) S]

omit [IsLocalRing O] in
/-- On `O[t₀]`, an `O`-algebra map `e : S → O[[T]]` with `e(t₀) = c + T` is `t₀ ↦ c + T`. -/
theorem comp_algebraMap_eq_aeval (e : S →ₐ[O] PowerSeries O) (c : O)
    (he : e (algebraMap (MvPolynomial (Fin 1) O) S (MvPolynomial.X 0)) =
      PowerSeries.C c + PowerSeries.X) (q : MvPolynomial (Fin 1) O) :
    e (algebraMap _ S q) =
      MvPolynomial.aeval (fun _ : Fin 1 => PowerSeries.C c + PowerSeries.X) q := by
  have : e.comp (IsScalarTower.toAlgHom O (MvPolynomial (Fin 1) O) S) =
      MvPolynomial.aeval (fun _ : Fin 1 => PowerSeries.C c + PowerSeries.X) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [Subsingleton.elim i 0]
    simpa using he
  exact congrArg (fun φ => φ q) this

/-- Reducing `q(c + T)` modulo `𝔪` gives `q̄(c̄ + T)`. -/
theorem map_residue_aeval_C_add_X (c : O) (q : MvPolynomial (Fin 1) O) :
    PowerSeries.map (residue O)
        (MvPolynomial.aeval (fun _ : Fin 1 => PowerSeries.C c + PowerSeries.X) q) =
      MvPolynomial.aeval (fun _ : Fin 1 => PowerSeries.C (residue O c) + PowerSeries.X)
        (MvPolynomial.map (residue O) q) := by
  have : (PowerSeries.map (residue O)).comp
      (MvPolynomial.aeval (fun _ : Fin 1 => PowerSeries.C c + PowerSeries.X)).toRingHom =
      (MvPolynomial.aeval (fun _ : Fin 1 => PowerSeries.C (residue O c) +
        PowerSeries.X)).toRingHom.comp (MvPolynomial.map (residue O)) := by
    ext r i
    · simp
    · simp
  exact congrArg (fun φ => φ q) this

variable [Algebra.IsStandardEtale (MvPolynomial (Fin 1) O) S]

/-- **The reduction of the expansion is injective modulo `𝔪S`**, when `𝔪S` is prime: if
`e : S → O[[T]]` has `e(t₀) = c + T`, then `ē : S/𝔪S → κ[[T]]` is injective. It is
`t₀ ↦ c̄ + T` on `κ[t₀]`, so this follows from `injective_of_forall_isIntegral`. -/
theorem mem_of_map_residue_eq_zero (hJ : ((maximalIdeal O).map (algebraMap O S)).IsPrime)
    (e : S →ₐ[O] PowerSeries O) (c : O)
    (he : e (algebraMap (MvPolynomial (Fin 1) O) S (MvPolynomial.X 0)) =
      PowerSeries.C c + PowerSeries.X)
    {a : S} (ha : PowerSeries.map (residue O) (e a) = 0) :
    a ∈ (maximalIdeal O).map (algebraMap O S) := by
  set J := (maximalIdeal O).map (algebraMap O S)
  let ebar : S ⧸ J →+* PowerSeries (ResidueField O) :=
    Ideal.Quotient.lift J ((PowerSeries.map (residue O)).comp e.toRingHom)
      fun y hy => map_residue_eq_zero_of_mem e hy
  have hebar : ∀ y, ebar (Ideal.Quotient.mk J y) = PowerSeries.map (residue O) (e y) :=
    fun _ => rfl
  have hint : ∀ y : S ⧸ J, ∃ u, IsUnit u ∧ IsIntegral (MvPolynomial (Fin 1) O) (u * y) := by
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨u, hu, hi⟩ := exists_isUnit_mul_isIntegral (R := MvPolynomial (Fin 1) O) y
    refine ⟨Ideal.Quotient.mk J u, hu.map _, ?_⟩
    simpa using hi.map (Ideal.Quotient.mkₐ (MvPolynomial (Fin 1) O) J)
  have hinj : Function.Injective ebar := by
    refine injective_of_forall_isIntegral (R := MvPolynomial (Fin 1) O) hint ebar fun q hq => ?_
    rw [← Ideal.Quotient.mk_algebraMap, hebar, comp_algebraMap_eq_aeval e c he,
      map_residue_aeval_C_add_X] at hq
    have hq' := injective_aeval_C_add_X (residue O c) (hq.trans (map_zero _).symm)
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
    have hmem : q ∈ RingHom.ker (MvPolynomial.map (σ := Fin 1) (residue O)) := hq'
    rw [MvPolynomial.ker_map, ker_residue] at hmem
    have := Ideal.mem_map_of_mem (algebraMap (MvPolynomial (Fin 1) O) S) hmem
    rwa [Ideal.map_map, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_eq] at this
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact hinj (by rw [hebar, ha, map_zero])

/-- **The order of the reduced expansion.** Let `e : S → O[[T]]` have `e(t₀) = c + T` and
constant terms reducing to `ψ`. If `Tⁿ` divides the reduction of `e(a)`, then
`s a ≡ (t₀ − c)ⁿ b` modulo `𝔪S` for some `b` and some `s` with `ψ(s) ≠ 0`. Induction on `n`, using
`exists_mul_sub_mul_mem_of_isStandardEtale` and `ē(t₀ − c) = T`. -/
theorem exists_mul_sub_pow_mul_mem (ψ : S →ₐ[O] ResidueField O) (e : S →ₐ[O] PowerSeries O)
    (c : O) (hc : ψ (algebraMap (MvPolynomial (Fin 1) O) S (MvPolynomial.X 0)) = residue O c)
    (he : e (algebraMap (MvPolynomial (Fin 1) O) S (MvPolynomial.X 0)) =
      PowerSeries.C c + PowerSeries.X)
    (heψ : ∀ s, residue O (PowerSeries.constantCoeff (e s)) = ψ s) :
    ∀ (n : ℕ) (a : S), PowerSeries.X ^ n ∣ PowerSeries.map (residue O) (e a) →
      ∃ s b : S, ψ s ≠ 0 ∧ s * a - (algebraMap (MvPolynomial (Fin 1) O) S (MvPolynomial.X 0) -
        algebraMap O S c) ^ n * b ∈ (maximalIdeal O).map (algebraMap O S) := by
  set J := (maximalIdeal O).map (algebraMap O S)
  set t₁ := algebraMap (MvPolynomial (Fin 1) O) S (MvPolynomial.X 0) - algebraMap O S c
  have het : PowerSeries.map (residue O) (e t₁) = PowerSeries.X := by
    simp [t₁, he]
  intro n
  induction n with
  | zero => exact fun a _ => ⟨1, a, by simp, by simp⟩
  | succ n ih =>
    intro a ha
    have ha0 : ψ a = 0 := by
      rw [← heψ]
      have := PowerSeries.X_dvd_iff.mp ((dvd_pow_self _ n.succ_ne_zero).trans ha)
      rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    obtain ⟨s, b, hs, hmem⟩ := exists_mul_sub_mul_mem_of_isStandardEtale ψ c hc a ha0
    have hsb := map_residue_eq_zero_of_mem e hmem
    rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, het, sub_eq_zero] at hsb
    have hb : PowerSeries.X ^ n ∣ PowerSeries.map (residue O) (e b) := by
      have hX : (PowerSeries.X : PowerSeries (ResidueField O)) ≠ 0 := PowerSeries.X_ne_zero
      rw [← mul_dvd_mul_iff_left hX, ← pow_succ', ← hsb]
      exact Dvd.dvd.mul_left ha _
    obtain ⟨s', b', hs', hmem'⟩ := ih b hb
    refine ⟨s' * s, b', by rw [map_mul]; exact mul_ne_zero hs' hs, ?_⟩
    have : s' * s * a - t₁ ^ (n + 1) * b' =
        s' * (s * a - t₁ * b) + t₁ * (s' * b - t₁ ^ n * b') := by
      ring
    rw [this]
    exact J.add_mem (J.mul_mem_left _ hmem) (J.mul_mem_left _ hmem')

end Reduction


/-! ### The residue disk -/

variable {p : ℕ} [Fact p.Prime]

/-- The residue in `F_0` of a constant `a ∈ 𝒪_{ℂ_p}` is the image of its residue in `κ`. -/
theorem residue_algebraMap_eq {F : Type} [Field F] [Algebra ℂ_[p] F] (OY : OverInt p F)
    (a : PadicComplexInt p) (h : algebraMap ℂ_[p] F a ∈ OY.1) :
    residue OY.1 ⟨algebraMap ℂ_[p] F a, h⟩ =
      algebraMap (κ p) (ResidueField OY.1) (residue (PadicComplexInt p) a) :=
  rfl

/-- **The residue disk of a standard étale chart** (part (b) of `exists_modelDisks`; draft §3,
`metrodisks.tex` l.62–80 and l.95–102). Let `S` be an `𝒪_{ℂ_p}`-algebra, standard étale over
`B₀ = 𝒪_{ℂ_p}[t₀]`, with an injective map `ι : S → F` over `𝒪_{ℂ_p}` and a point
`ψ : S → κ`. Suppose that `R ⊂ F` is the localization of `S` at `ker ψ`, that `O_Y` is the
localization of `S` at `𝔪S` (`𝔪` the maximal ideal of `𝒪_{ℂ_p}`), and that the place `P` of the
residue field `F_0` of `O_Y` is `≥ 0` on the residues of `R`. Then there is a residue disk `D` of
`O_Y` (`ResidueDisk`) with ring `R`, whose coordinate `t` has residue `t̄` of order `1` at `P`,
and whose expansion reduces to the `t̄`-adic expansion at `P`: for `g ∈ R` with expansion
`Σ g_i T^i` and every `m`, `ḡ − Σ_{i<m} ḡ_i t̄^i` is `0` or has order at least `m` at `P`.

In `exists_modelDisks`, `S = 𝒪(U)` for an affine neighbourhood `U` of a closed point `x` of the
special fibre, `ψ` is the point `x`, `R = 𝒪_{𝒳,x}` and `𝔪S` is the generic point of the special
fibre.

Proof.
* Expansion. Let `c ∈ 𝒪_{ℂ_p}` lift `ψ(t₀)`, and `t = t₀ − c`. As `𝒪_{ℂ_p}` is Henselian, Hensel
  lifting (`exists_expansion_of_isStandardEtale`, `HenselLift.lean`) gives `e : S → 𝒪_{ℂ_p}[[T]]`
  over `𝒪_{ℂ_p}` with `e(t₀) = c + T`, whose constant terms reduce to `ψ`. So `e(s)` is a unit
  when `ψ(s) ≠ 0`, and `e` extends to `expand : R → 𝒪_{ℂ_p}[[T]]` (`ι` is injective), with
  `expand(t) = T`.
* Injectivity. Every element of `S`, times a power of a unit, is integral over `B₀`, as `S` is
  standard étale. `e` is injective on `B₀`, and a nonzero element of `ker e`, integral over `B₀`
  in the domain `S`, would give a nonzero element of `ker e ∩ B₀`
  (`Ideal.comap_ne_bot_of_integral_mem`). The same argument shows that
  `ē : S/𝔪S → κ[[T]]` is injective: `S/𝔪S` is a domain, by the hypothesis on `O_Y`, and `ē` is
  `t₀ ↦ c̄ + T` on `κ[t₀]`.
* `mem_nonunits_iff`. By the hypothesis on `O_Y`, `a/s ∈ R` is a nonunit of `O_Y` iff `a ∈ 𝔪S`,
  that is, iff `ē(ā) = 0`.
* Order. With `S = B₀[X, 1/g]/(f)`, `f` monic and `f'(X)` a unit, the Taylor expansion of `f` at
  a lift of `ψ(X)` gives `ker ψ ⊂ t S_{ker ψ} + 𝔪 S_{ker ψ}`. By induction on the order `n` of
  `ē(ā)`, every `a ∉ 𝔪S` then has `ā = ū t̄ⁿ` with `ū, ū⁻¹` residues of elements of `R`. As
  `F_0` is the fraction field of `S/𝔪S` and `P` is normalized and `≥ 0` on residues of `R`,
  `ord_P(t̄) = 1` and `ord_P(ā) = n`, which gives the expansion property. -/
theorem exists_residueDisk_of_standardEtale {F : Type} [Field F] [Algebra ℂ_[p] F]
    (OY : OverInt p F) (R : Subring F) {S : Type} [CommRing S] [Algebra (PadicComplexInt p) S]
    [Algebra (MvPolynomial (Fin 1) (PadicComplexInt p)) S]
    [IsScalarTower (PadicComplexInt p) (MvPolynomial (Fin 1) (PadicComplexInt p)) S]
    [Algebra.IsStandardEtale (MvPolynomial (Fin 1) (PadicComplexInt p)) S]
    (ι : S →+* F) (ψ : S →ₐ[PadicComplexInt p] κ p) (hι : Function.Injective ι)
    (hι𝒪 : ∀ a : PadicComplexInt p, ι (algebraMap _ S a) = algebraMap ℂ_[p] F a)
    (hR : (R : Set F) = {g | ∃ a s : S, ψ s ≠ 0 ∧ g * ι s = ι a})
    (hOY : (OY.1 : Set F) = {g | ∃ a s : S,
      s ∉ (maximalIdeal (PadicComplexInt p)).map (algebraMap _ S) ∧ g * ι s = ι a})
    (P : TauCeti.Place (κ p) (ResidueField OY.1))
    (hP : ∀ g : OY.1, (g : F) ∈ R → 0 ≤ P.ord (residue OY.1 g)) :
    ∃ D : ResidueDisk OY, D.R = R ∧
      P.ord (residue OY.1 ⟨D.t, D.le_OY D.t.2⟩) = 1 ∧
      ∀ (g : D.R) (m : ℕ),
        residue OY.1 ⟨g, D.le_OY g.2⟩ -
            ∑ i ∈ Finset.range m, algebraMap (κ p) (ResidueField OY.1)
              (residue (PadicComplexInt p) (PowerSeries.coeff i (D.expand g))) *
              residue OY.1 ⟨D.t, D.le_OY D.t.2⟩ ^ i = 0 ∨
          (m : ℤ) ≤ P.ord (residue OY.1 ⟨g, D.le_OY g.2⟩ -
            ∑ i ∈ Finset.range m, algebraMap (κ p) (ResidueField OY.1)
              (residue (PadicComplexInt p) (PowerSeries.coeff i (D.expand g))) *
              residue OY.1 ⟨D.t, D.le_OY D.t.2⟩ ^ i) := by
  classical
  set J := (maximalIdeal (PadicComplexInt p)).map (algebraMap (PadicComplexInt p) S) with hJdef
  set t₀ := algebraMap (MvPolynomial (Fin 1) (PadicComplexInt p)) S (MvPolynomial.X 0) with ht₀
  have hψO : ∀ r, ψ (algebraMap (PadicComplexInt p) S r) = residue _ r := fun r => by
    rw [AlgHom.commutes, IsLocalRing.ResidueField.algebraMap_eq]
  have hJψ : ∀ y ∈ J, ψ y = 0 := by
    have hle : J ≤ RingHom.ker ψ := by
      rw [hJdef, Ideal.map_le_iff_le_comap]
      intro r hr
      simpa [RingHom.mem_ker, hψO] using (residue_eq_zero_iff r).mpr hr
    exact fun y hy => hle hy
  have hmemY : ∀ g : F, g ∈ OY.1 ↔ ∃ a s : S, s ∉ J ∧ g * ι s = ι a := fun g => by
    rw [← SetLike.mem_coe, hOY]; rfl
  have hmemR : ∀ g : F, g ∈ R ↔ ∃ a s : S, ψ s ≠ 0 ∧ g * ι s = ι a := fun g => by
    rw [← SetLike.mem_coe, hR]; rfl
  have hJ1 : (1 : S) ∉ J := by
    intro h1
    obtain ⟨a, s, hs, -⟩ := (hmemY 1).mp OY.1.one_mem
    exact hs (by simpa using J.mul_mem_left s h1)
  have hιY : ∀ a, ι a ∈ OY.1 := fun a => (hmemY _).mpr ⟨a, 1, hJ1, by rw [map_one, mul_one]⟩
  have hιR : ∀ a, ι a ∈ R := fun a =>
    (hmemR _).mpr ⟨a, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one]⟩
  have hψJ : ∀ s, ψ s ≠ 0 → s ∉ J := fun s hs h => hs (hJψ s h)
  have hι0 : ∀ s, s ∉ J → ι s ≠ 0 := fun s hs h =>
    hs (by rw [(map_eq_zero_iff ι hι).mp h]; exact J.zero_mem)
  have hRY : R ≤ OY.1.toSubring := fun g hg => by
    obtain ⟨a, s, hs, h⟩ := (hmemR g).mp hg
    exact (hmemY g).mpr ⟨a, s, hψJ s hs, h⟩
  -- `S → O_Y` and the residue map `ρ : S → F_0`, with kernel `𝔪S`
  let ιY : S →+* OY.1 := ι.codRestrict OY.1.toSubring hιY
  have hJY : ∀ a, ιY a ∈ maximalIdeal OY.1 ↔ a ∈ J := by
    intro a
    constructor
    · intro h
      by_contra ha
      have hinv : (ι a)⁻¹ ∈ OY.1 :=
        (hmemY _).mpr ⟨1, a, ha, by rw [inv_mul_cancel₀ (hι0 a ha), map_one]⟩
      exact h (IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ (hι0 a ha))))
    · intro ha
      have hle : J ≤ (maximalIdeal OY.1).comap ιY := by
        rw [hJdef, Ideal.map_le_iff_le_comap, Ideal.comap_comap]
        intro r hr
        have := Standard.isLocalHom_integralMap OY.2
        have h := (map_mem_nonunits_iff (integralMap OY.2) r).mpr hr
        have heq : integralMap OY.2 r = ιY (algebraMap _ S r) := Subtype.ext (hι𝒪 r).symm
        rw [heq] at h
        exact h
      exact hle ha
  have hJprime : J.IsPrime := by
    have : J = (maximalIdeal OY.1).comap ιY := Ideal.ext fun a => (hJY a).symm
    rw [this]
    exact Ideal.comap_isPrime _ _
  have : IsDomain S := hι.isDomain ι
  let ρ : S →+* ResidueField OY.1 := (residue OY.1).comp ιY
  have hρ0 : ∀ a, ρ a = 0 ↔ a ∈ J := fun a => (residue_eq_zero_iff _).trans (hJY a)
  have hρne : ∀ s, ψ s ≠ 0 → ρ s ≠ 0 := fun s hs h => hψJ s hs ((hρ0 s).mp h)
  have hres_mul : ∀ (g : F) (hg : g ∈ OY.1) (a s : S), g * ι s = ι a →
      residue OY.1 ⟨g, hg⟩ * ρ s = ρ a := by
    intro g hg a s h
    show residue OY.1 ⟨g, hg⟩ * residue OY.1 (ιY s) = residue OY.1 (ιY a)
    rw [← map_mul]
    exact congrArg _ (Subtype.ext h)
  -- the orders at `P`
  have hord0 : ∀ a, 0 ≤ P.ord (ρ a) := fun a => hP (ιY a) (hιR a)
  have hordu : ∀ s, ψ s ≠ 0 → P.ord (ρ s) = 0 := by
    intro s hs
    have hy : ι s ≠ 0 := hι0 s (hψJ s hs)
    have hinv : (ι s)⁻¹ ∈ R := (hmemR _).mpr ⟨1, s, hs, by rw [inv_mul_cancel₀ hy, map_one]⟩
    have h1 := hres_mul _ (hRY hinv) 1 s (by rw [inv_mul_cancel₀ hy, map_one])
    have h2 := hP ⟨_, hRY hinv⟩ hinv
    rw [eq_inv_of_mul_eq_one_left (h1.trans (map_one ρ)), P.ord_inv] at h2
    linarith [hord0 s]
  -- the expansion
  obtain ⟨c, hc⟩ := residue_surjective (ψ t₀)
  obtain ⟨e, he, heψ⟩ := exists_expansion_of_isStandardEtale ψ c hc.symm
  have he_inj : Function.Injective e := by
    refine injective_of_forall_isIntegral (R := MvPolynomial (Fin 1) (PadicComplexInt p))
      (fun s => exists_isUnit_mul_isIntegral s) e.toRingHom fun q hq => ?_
    have hq' : MvPolynomial.aeval (fun _ : Fin 1 => PowerSeries.C c + PowerSeries.X) q = 0 := by
      rw [← comp_algebraMap_eq_aeval e c he]
      exact hq
    rw [injective_aeval_C_add_X c (hq'.trans (map_zero _).symm), map_zero]
  have heunit : ∀ s, ψ s ≠ 0 → IsUnit (e s) := fun s hs => by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← residue_ne_zero_iff_isUnit, heψ]
    exact hs
  have hcc : ∀ x, PowerSeries.constantCoeff (PowerSeries.map (residue _) (e x)) = ψ x := by
    intro x
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, heψ]
  have hord := exists_mul_sub_pow_mul_mem ψ e c hc.symm he heψ
  set t₁ := t₀ - algebraMap (PadicComplexInt p) S c with ht₁
  have het : PowerSeries.map (residue _) (e t₁) = PowerSeries.X := by
    simp [t₁, ht₀, he]
  have hρt : ∀ (n : ℕ) (a : S), PowerSeries.X ^ n ∣ PowerSeries.map (residue _) (e a) →
      ∃ s b, ψ s ≠ 0 ∧ ρ s * ρ a = ρ t₁ ^ n * ρ b ∧
        PowerSeries.map (residue _) (e s) * PowerSeries.map (residue _) (e a) =
          PowerSeries.X ^ n * PowerSeries.map (residue _) (e b) := by
    intro n a h
    obtain ⟨s, b, hs, hmem⟩ := hord n a h
    refine ⟨s, b, hs, ?_, ?_⟩
    · have := (hρ0 _).mpr hmem
      rwa [map_sub, map_mul, map_mul, map_pow, sub_eq_zero] at this
    · have := map_residue_eq_zero_of_mem e hmem
      simp only [map_sub, map_mul, map_pow, het] at this
      exact sub_eq_zero.mp this
  -- `R` is the localization of `S` at `ψ ≠ 0`, and `expand` extends `e`
  let M : Submonoid S :=
    { carrier := {s | ψ s ≠ 0}
      mul_mem' := fun {a b} ha hb => by
        show ψ (a * b) ≠ 0
        rw [map_mul]
        exact mul_ne_zero ha hb
      one_mem' := by simp }
  let ιR : S →+* R := ι.codRestrict R hιR
  let _ : Algebra S R := ιR.toAlgebra
  have hloc : IsLocalization M R := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
    · have hy : ι y ≠ 0 := hι0 y (hψJ y y.2)
      have hinv : (ι y)⁻¹ ∈ R := (hmemR _).mpr ⟨1, y, y.2, by rw [inv_mul_cancel₀ hy, map_one]⟩
      exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hy))
    · obtain ⟨a, s, hs, h⟩ := (hmemR z).mp z.2
      exact ⟨(a, ⟨s, hs⟩), Subtype.ext h⟩
    · exact ⟨1, by rw [hι (congrArg Subtype.val hxy)]⟩
  let expand : R →+* PowerSeries (PadicComplexInt p) :=
    IsLocalization.lift (M := M) (S := R) (g := e.toRingHom) fun y => heunit y y.2
  have hexp : ∀ a, expand (algebraMap S R a) = e a := fun a => IsLocalization.lift_eq _ a
  have hexp_inj : Function.Injective expand := by
    rw [IsLocalization.lift_injective_iff]
    intro x y
    constructor
    · intro h
      rw [hι (congrArg Subtype.val h)]
    · intro h
      rw [he_inj h]
  have hsurj : ∀ g : R, ∃ a s : S, ψ s ≠ 0 ∧ (g : F) * ι s = ι a ∧ expand g * e s = e a := by
    intro g
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj M g
    refine ⟨a, s, s.2, congrArg Subtype.val h, ?_⟩
    have := congrArg expand h
    rwa [map_mul, hexp, hexp] at this
  -- `t̄` has order `1`
  have hdvd : ∀ a, a ∉ J → P.ord (ρ t₁) ∣ P.ord (ρ a) := by
    intro a ha
    have hφ : PowerSeries.map (residue _) (e a) ≠ 0 := fun h =>
      ha (mem_of_map_residue_eq_zero hJprime e c he h)
    obtain ⟨n, hn⟩ :
        ∃ n, n = (PowerSeries.map (residue (PadicComplexInt p)) (e a)).order.toNat := ⟨_, rfl⟩
    obtain ⟨φ', hφ'⟩ : PowerSeries.X ^ n ∣ PowerSeries.map (residue _) (e a) := by
      rw [hn]
      exact PowerSeries.X_pow_order_dvd
    have hφ'0 : PowerSeries.constantCoeff φ' ≠ 0 := by
      have h1 : PowerSeries.coeff n (PowerSeries.map (residue _) (e a)) ≠ 0 := by
        rw [hn]
        exact PowerSeries.coeff_order hφ
      simpa [hφ', PowerSeries.coeff_X_pow_mul'] using h1
    obtain ⟨s, b, hs, hρeq, heeq⟩ := hρt _ a ⟨φ', hφ'⟩
    have hb : ψ b ≠ 0 := by
      rw [hφ', mul_left_comm] at heeq
      have := mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) heeq
      rw [← hcc, ← this, map_mul, hcc]
      exact mul_ne_zero hs hφ'0
    have hane : ρ a ≠ 0 := fun h => ha ((hρ0 a).mp h)
    have hlhs : ρ s * ρ a ≠ 0 := mul_ne_zero (hρne s hs) hane
    rw [hρeq] at hlhs
    have := congrArg P.ord hρeq
    rw [P.ord_mul (hρne s hs) hane, hordu s hs, zero_add, P.ord_mul (left_ne_zero_of_mul hlhs)
      (right_ne_zero_of_mul hlhs), P.ord_pow, hordu b hb, add_zero] at this
    exact Dvd.intro_left _ this.symm
  have hτ : P.ord (ρ t₁) = 1 := by
    obtain ⟨z, hz0, hz⟩ := P.exists_ne_zero_ord_eq 1
    obtain ⟨w, rfl⟩ := residue_surjective z
    obtain ⟨a, s, hs, h⟩ := (hmemY w).mp w.2
    have h' := hres_mul w w.2 a s h
    have hsne : ρ s ≠ 0 := fun h0 => hs ((hρ0 s).mp h0)
    have hane : ρ a ≠ 0 := by
      rw [← h']
      exact mul_ne_zero hz0 hsne
    have ha : a ∉ J := fun h0 => hane ((hρ0 a).mpr h0)
    have hord_eq : P.ord (ρ a) = 1 + P.ord (ρ s) := by
      rw [← h', P.ord_mul hz0 hsne, hz]
    have h1 : P.ord (ρ t₁) ∣ 1 := by
      have := dvd_sub (hdvd a ha) (hdvd s hs)
      rwa [hord_eq, add_sub_cancel_right] at this
    exact Int.eq_one_of_dvd_one (hord0 t₁) h1
  -- the residue disk
  let D : ResidueDisk OY :=
    { R := R
      le_OY := hRY
      algebraMap_mem := fun a => by
        rw [← hι𝒪 a]
        exact hιR _
      exists_mul_eq := fun g => by
        rcases OY.1.mem_or_inv_mem g with hg | hg
        · obtain ⟨a, s, hs, h⟩ := (hmemY g).mp hg
          exact ⟨algebraMap S R a, algebraMap S R s, hι0 s hs, h⟩
        · rcases eq_or_ne g 0 with rfl | hg0
          · exact ⟨0, 1, one_ne_zero, by simp⟩
          · obtain ⟨a, s, hs, h⟩ := (hmemY _).mp hg
            have ha : ι a ≠ 0 := by
              rw [← h]
              exact mul_ne_zero (inv_ne_zero hg0) (hι0 s hs)
            refine ⟨algebraMap S R s, algebraMap S R a, ha, ?_⟩
            show g * ι a = ι s
            rw [← h, ← mul_assoc, mul_inv_cancel₀ hg0, one_mul]
      t := algebraMap S R t₁
      expand := expand
      expand_injective := hexp_inj
      expand_algebraMap := fun a => by
        have : (⟨algebraMap ℂ_[p] F a, by rw [← hι𝒪 a]; exact hιR _⟩ : R) =
            algebraMap S R (algebraMap _ S a) := Subtype.ext (hι𝒪 a).symm
        rw [this, hexp, AlgHom.commutes, PowerSeries.algebraMap_apply]
        simp
      expand_t := by
        rw [hexp]
        simp [t₁, ht₀, he]
      mem_nonunits_iff := fun g => by
        obtain ⟨a, s, hs, h, hes⟩ := hsurj g
        have hgY : (g : F) ∈ OY.1 := hRY g.2
        have h1 := hres_mul g hgY a s h
        have hv : (g : F) ∈ OY.1.nonunits ↔ residue OY.1 ⟨g, hgY⟩ = 0 := by
          rw [ValuationSubring.mem_nonunits_iff, residue_eq_zero_iff]
          exact (ValuationSubring.valuation_lt_one_iff OY.1 ⟨g, hgY⟩).symm
        have hcoeff : (∀ m, PowerSeries.coeff m (expand g) ∈ maximalIdeal (PadicComplexInt p)) ↔
            PowerSeries.map (residue _) (expand g) = 0 := by
          rw [PowerSeries.ext_iff]
          simp [PowerSeries.coeff_map, residue_eq_zero_iff]
        rw [hv, hcoeff]
        constructor
        · intro h0
          have hmem := (hρ0 a).mp (by rw [← h1, h0, zero_mul])
          have h2 := map_residue_eq_zero_of_mem e hmem
          rw [← hes, map_mul] at h2
          exact (mul_eq_zero.mp h2).resolve_right ((heunit s hs).map _).ne_zero
        · intro h0
          have h2 : PowerSeries.map (residue _) (e a) = 0 := by rw [← hes, map_mul, h0, zero_mul]
          have hρa := (hρ0 a).mpr (mem_of_map_residue_eq_zero hJprime e c he h2)
          rw [← h1] at hρa
          exact (mul_eq_zero.mp hρa).resolve_right (hρne s hs) }
  refine ⟨D, rfl, hτ, fun g m => ?_⟩
  -- the expansion property
  set gi : ℕ → PadicComplexInt p := fun i => PowerSeries.coeff i (D.expand g)
  let hh : R := g - ∑ i ∈ Finset.range m,
    ⟨algebraMap ℂ_[p] F (gi i), D.algebraMap_mem (gi i)⟩ * D.t ^ i
  have hres_hh : residue OY.1 ⟨hh, hRY hh.2⟩ = residue OY.1 ⟨g, D.le_OY g.2⟩ -
      ∑ i ∈ Finset.range m, algebraMap (κ p) (ResidueField OY.1) (residue _ (gi i)) *
        residue OY.1 ⟨D.t, D.le_OY D.t.2⟩ ^ i := by
    have : (⟨hh, hRY hh.2⟩ : OY.1) = ⟨g, D.le_OY g.2⟩ - ∑ i ∈ Finset.range m,
        ⟨algebraMap ℂ_[p] F (gi i), hRY (D.algebraMap_mem _)⟩ * ⟨D.t, D.le_OY D.t.2⟩ ^ i := by
      apply Subtype.ext
      simp [hh]
    rw [this, map_sub, map_sum]
    rfl
  have hexp_hh : PowerSeries.X ^ m ∣ expand hh := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    have h1 : expand hh = expand g - ∑ i ∈ Finset.range m,
        PowerSeries.C (gi i) * PowerSeries.X ^ i := by
      simp only [hh, map_sub, map_sum, map_mul, map_pow]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D.expand_algebraMap, D.expand_t]
    rw [h1, map_sub, map_sum]
    simp [hk, gi]
    exact sub_eq_zero.mpr rfl
  obtain ⟨a, s, hs, h, hes⟩ := hsurj hh
  have h1 := hres_mul hh (hRY hh.2) a s h
  rw [← hres_hh]
  have hdiv : PowerSeries.X ^ m ∣ PowerSeries.map (residue _) (e a) := by
    have := map_dvd (PowerSeries.map (residue (PadicComplexInt p))) hexp_hh
    rw [map_pow, PowerSeries.map_X] at this
    rw [← hes, map_mul]
    exact this.mul_right _
  by_cases ha : a ∈ J
  · left
    have : ρ a = 0 := (hρ0 a).mpr ha
    rw [← h1] at this
    exact (mul_eq_zero.mp this).resolve_right (hρne s hs)
  · right
    obtain ⟨s', b, hs', heq, -⟩ := hρt m a hdiv
    have hane : ρ a ≠ 0 := fun h0 => ha ((hρ0 a).mp h0)
    have hlhs : ρ s' * ρ a ≠ 0 := mul_ne_zero (hρne s' hs') hane
    rw [heq] at hlhs
    have hoa : P.ord (ρ a) = m + P.ord (ρ b) := by
      have := congrArg P.ord heq
      rwa [P.ord_mul (hρne s' hs') hane, hordu s' hs', zero_add,
        P.ord_mul (left_ne_zero_of_mul hlhs) (right_ne_zero_of_mul hlhs), P.ord_pow, hτ,
        mul_one] at this
    have hhne : residue OY.1 ⟨hh, hRY hh.2⟩ ≠ 0 := fun h0 => hane (by rw [← h1, h0, zero_mul])
    have := congrArg P.ord h1
    rw [P.ord_mul hhne (hρne s hs), hordu s hs, add_zero, hoa] at this
    rw [this]
    linarith [hord0 b]

end SectionConjecture
