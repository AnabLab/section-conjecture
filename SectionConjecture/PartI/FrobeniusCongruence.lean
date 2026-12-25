import SectionConjecture.AbelianVarieties.FormalCoordinates
import SectionConjecture.Foundations.MvFormalGroupMap
import SectionConjecture.PartI.FrobeniusBound
import SectionConjecture.Standard.SplitPlace
import OAI.NumberTheory.Transcendence.Deep.Et.Integral

/-!
# The Frobenius congruence in formal coordinates

The Frobenius step of Lemma 2.2 (`intnorms.tex`, lines 113–147): if the special fibre of a good
model `𝒜` satisfies the Frobenius bound with exponent `D`, then the formal group law of formal
coordinates `χ` satisfies `MvFormalGroup.FrobeniusCongruence` for `D`.

The proof tests the bound on the algebra `T = k̄[[X, Y]]/(Y_i^q)`, `q = p^(rD)`, over the
geometric residue field `k̄`; `T` is a Henselian local ring of characteristic `p`. Let `x` and `y`
be the points of `𝒜` over `T` with coordinates `X` and `Y`. The Frobenius `F^(rD)` sends the
coordinates of `y` to `Y_i^q = 0`, so `FrobeniusBound.iterate` gives `[p^m] y = 0` for
`m = r(D - 1)`. Hence `[p^m](x + y) = [p^m] x`. In coordinates (`FormalCoordinates.coord_nsmul`)
this says that `[p^m]_F(F(X, Y)) ≡ [p^m]_F(X)` modulo `(𝔪, Y_i^q)`, and
`MvFormalGroup.coeff_eq_zero_of_subst_law_sub` over `k̄` turns this into the congruence.

* `FormalCoordinates.coord_nsmul`: the coordinates of `n • x` are `[n]_F` of those of `x`.
* `FormalCoordinates.frobeniusCongruence_of_frobeniusBound`: the Frobenius congruence, for any
  valuation subring with residue characteristic `p`.
* `charP_residueField_placeSubring`: the residue field of `O_E` has characteristic `p`.
-/

noncomputable section

open IsLocalRing MvPowerSeries

namespace SectionConjecture

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} {𝒜 : A.GoodModel O}

/-- **The coordinates of a multiple** (Lemma 2.2, `intnorms.tex`, lines 104–111): if a map
`φ : O[[X]] → R` sends `X` to the coordinates of `x`, it sends `[n]_F(X)` to the coordinates
of `n • x`. By induction from `FormalCoordinates.coord_add`, as `[n + 1]_F = F(X, [n]_F)`. -/
theorem _root_.SAV.AbVar.GoodModel.FormalCoordinates.coord_nsmul (χ : 𝒜.FormalCoordinates)
    {R : Type} [CommRing R] [HenselianLocalRing R] (f : O →+* R) [IsLocalHom f]
    (x : 𝒜.formalKernel f) (φ : MvPowerSeries (Fin χ.dim) O →+* R) (hC : φ.comp C = f)
    (hX : ∀ i, φ (X i) = χ.coord f x i) (n : ℕ) (j : Fin χ.dim) :
    (χ.coord f (n • x) j : R) = φ (χ.law.nsmul n j) := by
  induction n generalizing j with
  | zero =>
    rw [zero_nsmul, χ.coord_zero]
    exact (map_zero φ).symm
  | succ n ih =>
    have ha : ∀ s : Fin 2 × Fin χ.dim,
        constantCoeff (![fun i => X (R := O) i, χ.law.nsmul n] s.1 s.2) = 0 := by
      rintro ⟨s, i⟩
      fin_cases s
      · exact constantCoeff_X i
      · exact χ.law.constantCoeff_nsmul n i
    have hs := hasSubst_of_constantCoeff_zero ha
    rw [succ_nsmul', χ.coord_add f x (n • x) (φ.comp (substAlgHom hs).toRingHom) ?_ ?_ ?_ j]
    · change φ (substAlgHom hs (χ.law.law j)) = φ (MvFormalGroup.subst₂
        ((χ.law.law j).map (RingHom.id O)) (fun i => X i) (χ.law.nsmul n))
      rw [coe_substAlgHom, MvPowerSeries.map_id, RingHom.id_apply]
      rfl
    · refine RingHom.ext fun r => ?_
      rw [← hC]
      exact congrArg φ ((substAlgHom hs).commutes r)
    · intro i
      change φ (substAlgHom hs (X (0, i))) = _
      rw [coe_substAlgHom, subst_X hs]
      exact hX i
    · intro i
      change φ (substAlgHom hs (X (1, i))) = _
      rw [coe_substAlgHom, subst_X hs]
      exact (ih i).symm

/-! ### The test algebra `k[[X, Y]]/(Y_i^q)` -/

/-- The ideal `(Y_1^q, …, Y_g^q)` of `K[[X, Y]]`, for the variables `Y_i = (1, i)`. -/
def yPowIdeal (K : Type*) [CommRing K] (g q : ℕ) : Ideal (MvPowerSeries (Fin 2 × Fin g) K) :=
  Ideal.span (Set.range fun i : Fin g => X ((1 : Fin 2), i) ^ q)

/-- An element of `(Y_i^q)` has no monomial with all exponents of the `Y_i` below `q`. -/
theorem coeff_eq_zero_of_mem_yPowIdeal {K : Type*} [CommRing K] {g q : ℕ}
    {x : MvPowerSeries (Fin 2 × Fin g) K} (hx : x ∈ yPowIdeal K g q)
    (J : Fin 2 × Fin g →₀ ℕ) (hJ : ∀ i, J ((1 : Fin 2), i) < q) : coeff J x = 0 := by
  induction hx using Submodule.span_induction generalizing J with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    change coeff J (X ((1 : Fin 2), i) ^ q) = 0
    rw [X_pow_eq, coeff_monomial, ite_eq_right_iff]
    intro h
    have := hJ i
    rw [h, Finsupp.single_eq_same] at this
    exact absurd this (lt_irrefl q)
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy J hJ, hz J hJ, add_zero]
  | smul a y _ hy =>
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [hy d.2 (fun i => lt_of_le_of_lt ?_ (hJ i)), mul_zero]
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hd, Finsupp.add_apply]
    exact Nat.le_add_left _ _

theorem yPowIdeal_le_maximalIdeal {K : Type*} [Field K] {g q : ℕ} (hq : 0 < q) :
    yPowIdeal K g q ≤ maximalIdeal (MvPowerSeries (Fin 2 × Fin g) K) := by
  rw [yPowIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, map_pow,
    constantCoeff_X, zero_pow hq.ne']
  exact not_isUnit_zero

/-- A ring map from a field to a nontrivial ring is local. -/
private theorem isLocalHom_of_field {K R : Type*} [Field K] [CommRing R] [Nontrivial R]
    (f : K →+* R) : IsLocalHom f :=
  ⟨fun a ha => by
    by_contra h
    rw [isUnit_iff_ne_zero, not_not] at h
    rw [h, map_zero] at ha
    exact not_isUnit_zero ha⟩

/-- The residue field of `O_E` at a place over `p` has characteristic `p`. -/
theorem charP_residueField_placeSubring (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    (σ : K →+* ℂ_[p]) : CharP (ResidueField (placeSubring p σ)) p := by
  have hp := (Fact.out : p.Prime)
  refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
  rw [← map_natCast (residue (placeSubring p σ)), residue_eq_zero_iff, mem_maximalIdeal,
    mem_nonunits_iff]
  intro hu
  have h := Standard.norm_eq_one_of_isUnit hu
  rw [show (((p : placeSubring p σ)) : K) = (p : K) by simp, Standard.norm_natCast_prime] at h
  have : (p : ℝ) = 1 := by simpa using h
  exact hp.one_lt.ne' (by exact_mod_cast this)

/-! ### The Frobenius congruence -/

/-- **The Frobenius congruence of formal coordinates** (Lemma 2.2, `intnorms.tex`,
lines 113–147), for a valuation subring `O` with residue characteristic `p`. If the special
fibre of `𝒜` satisfies the Frobenius bound with exponent `D`, then the law of `χ` satisfies
`MvFormalGroup.FrobeniusCongruence` for `D`.

Over `T = k̄[[X, Y]]/(Y_i^q)`, `q = p^(rD)`, the point `y` with coordinates `Y` is killed by
`F^(rD)`, so `[p^m] y = 0` for `m = r(D - 1)` (`FrobeniusBound.iterate`). With the point `x`
with coordinates `X`, this gives `[p^m](x + y) = [p^m] x`, that is
`[p^m]_F(F(X, Y)) ≡ [p^m]_F(X)` modulo `(𝔪, Y_i^q)`. Then
`MvFormalGroup.coeff_eq_zero_of_subst_law_sub`, over `k̄`, gives the congruence. -/
theorem _root_.SAV.AbVar.GoodModel.FormalCoordinates.frobeniusCongruence_of_frobeniusBound
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p] (χ : 𝒜.FormalCoordinates) {D : ℕ}
    (h𝒜 : 𝒜.FrobeniusBound p D) : χ.law.FrobeniusCongruence p D := by
  intro r _ j I hI
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ (r * D) := pow_pos hp.pos _
  -- The test algebra `T` and its structure maps.
  let 𝔞 := yPowIdeal (AlgebraicClosure (ResidueField O)) χ.dim (p ^ (r * D))
  have hle : 𝔞 ≤ maximalIdeal _ := yPowIdeal_le_maximalIdeal hq
  have : Nontrivial (MvPowerSeries (Fin 2 × Fin χ.dim) (AlgebraicClosure (ResidueField O)) ⧸ 𝔞) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hle)
  have : IsLocalRing
      (MvPowerSeries (Fin 2 × Fin χ.dim) (AlgebraicClosure (ResidueField O)) ⧸ 𝔞) :=
    .of_surjective' _ Ideal.Quotient.mk_surjective
  have : Algebra.IsIntegral
      (MvPowerSeries (Fin 2 × Fin χ.dim) (AlgebraicClosure (ResidueField O)))
      (MvPowerSeries (Fin 2 × Fin χ.dim) (AlgebraicClosure (ResidueField O)) ⧸ 𝔞) :=
    Algebra.isIntegral_of_surjective Ideal.Quotient.mk_surjective
  have : HenselianLocalRing
      (MvPowerSeries (Fin 2 × Fin χ.dim) (AlgebraicClosure (ResidueField O)) ⧸ 𝔞) :=
    OAI.NumberTheory.Transcendence.Hensel.henselian_of_integral
      (MvPowerSeries (Fin 2 × Fin χ.dim) (AlgebraicClosure (ResidueField O)))
  have : CharP (MvPowerSeries (Fin 2 × Fin χ.dim) (AlgebraicClosure (ResidueField O)) ⧸ 𝔞) p :=
    charP_of_injective_algebraMap (algebraMap (AlgebraicClosure (ResidueField O)) _).injective p
  let π := Ideal.Quotient.mk 𝔞
  have : IsLocalHom π := .of_surjective π Ideal.Quotient.mk_surjective
  let f₀ := π.comp (C (σ := Fin 2 × Fin χ.dim) (R := AlgebraicClosure (ResidueField O)))
  have : IsLocalHom f₀ := isLocalHom_of_field f₀
  have : IsLocalHom (algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))) :=
    isLocalHom_of_field _
  have hmem : ∀ c i, π (X (c, i)) ∈ maximalIdeal _ := fun c i =>
    (mem_maximalIdeal _).mpr fun hu =>
      (mem_maximalIdeal _).mp (OAI.NumberTheory.Transcendence.Modularity.CNL.X_mem (c, i))
        (IsUnit.of_map π _ hu)
  -- The points with coordinates `X` and `Y`.
  let x := (χ.coord (f₀.comp (specialGeometric O))).symm fun i => ⟨π (X (0, i)), hmem 0 i⟩
  let y := (χ.coord (f₀.comp (specialGeometric O))).symm fun i => ⟨π (X (1, i)), hmem 1 i⟩
  have hx : ∀ i, (χ.coord (f₀.comp (specialGeometric O)) x i : _) = π (X (0, i)) := fun i => by
    simp [x]
  have hy : ∀ i, (χ.coord (f₀.comp (specialGeometric O)) y i : _) = π (X (1, i)) := fun i => by
    simp [y]
  -- `F^(rD)` kills `y`, so `[p^m] y = 0`.
  let Φ := iterateFrobenius
    (MvPowerSeries (Fin 2 × Fin χ.dim) (AlgebraicClosure (ResidueField O)) ⧸ 𝔞) p (D * r)
  have : IsLocalHom Φ := ⟨fun a ha => by
    rw [iterateFrobenius_def] at ha
    exact (isUnit_pow_iff (pow_ne_zero _ hp.ne_zero)).mp ha⟩
  have hΦ : 𝒜.formalKernelMap Φ rfl y = 0 := by
    apply (χ.coord ((Φ.comp f₀).comp (specialGeometric O))).injective
    rw [χ.coord_zero]
    funext i
    apply Subtype.ext
    rw [χ.coord_map (f₀.comp (specialGeometric O)) ((Φ.comp f₀).comp (specialGeometric O)) Φ rfl,
      hy, iterateFrobenius_def, ← map_pow, ← mul_comm r D]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  have hny : p ^ (r * (D - 1)) • y = 0 := by
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul, mul_comm r]
    exact h𝒜.iterate r f₀ (y : 𝒜.PointOf (f₀.comp (specialGeometric O)))
      (congrArg Subtype.val hΦ)
  -- Coordinates of `x + y`, of `[p^m](x + y)` and of `[p^m] x`.
  let φ₀ := π.comp (MvPowerSeries.map (σ := Fin 2 × Fin χ.dim) (specialGeometric O))
  have hφ₀ : φ₀.comp C = f₀.comp (specialGeometric O) := RingHom.ext fun a => by
    simp [φ₀, f₀]
  have hxy : ∀ i, (χ.coord (f₀.comp (specialGeometric O)) (x + y) i : _) = φ₀ (χ.law.law i) :=
    χ.coord_add _ x y φ₀ hφ₀ (fun i => by simp [φ₀, hx]) (fun i => by simp [φ₀, hy])
  have hlaw := hasSubst_of_constantCoeff_zero χ.law.constantCoeff_law
  have hX₀ : HasSubst fun i : Fin χ.dim =>
      (X ((0 : Fin 2), i) : MvPowerSeries (Fin 2 × Fin χ.dim) O) :=
    hasSubst_of_constantCoeff_zero fun i => constantCoeff_X _
  have hC₁ : (φ₀.comp (substAlgHom hlaw).toRingHom).comp C = f₀.comp (specialGeometric O) :=
    RingHom.ext fun a => by
      rw [← hφ₀]
      exact congrArg φ₀ ((substAlgHom hlaw).commutes a)
  have hC₂ : (φ₀.comp (substAlgHom hX₀).toRingHom).comp C = f₀.comp (specialGeometric O) :=
    RingHom.ext fun a => by
      rw [← hφ₀]
      exact congrArg φ₀ ((substAlgHom hX₀).commutes a)
  have h₁ := χ.coord_nsmul _ (x + y) _ hC₁ (fun i => by
    change φ₀ (substAlgHom hlaw (X i)) = _
    rw [coe_substAlgHom, subst_X hlaw, hxy]) (p ^ (r * (D - 1))) j
  have h₂ := χ.coord_nsmul _ x _ hC₂ (fun i => by
    change φ₀ (substAlgHom hX₀ (X i)) = _
    rw [coe_substAlgHom, subst_X hX₀, hx]
    simp [φ₀]) (p ^ (r * (D - 1))) j
  rw [nsmul_add, hny, add_zero, h₂] at h₁
  -- Read the equality in `T` as a congruence modulo `(Y_i^q)` over `k̄`.
  change π (MvPowerSeries.map (specialGeometric O) (substAlgHom hX₀ _)) =
    π (MvPowerSeries.map (specialGeometric O) (substAlgHom hlaw _)) at h₁
  rw [coe_substAlgHom, coe_substAlgHom, ← sub_eq_zero, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem, map_subst hX₀, map_subst hlaw] at h₁
  simp only [map_X] at h₁
  have hc := MvFormalGroup.coeff_eq_zero_of_subst_law_sub p
    (χ.law.map (specialGeometric O)) (r * D)
    ((χ.law.nsmul (p ^ (r * (D - 1))) j).map (specialGeometric O))
    (fun J hJ => by
      have h := coeff_eq_zero_of_mem_yPowIdeal (neg_mem h₁) J hJ
      rw [neg_sub] at h
      exact h) I hI
  rw [coeff_map, RingHom.comp_apply,
    map_eq_zero_iff _ (algebraMap (ResidueField O) _).injective, residue_eq_zero_iff] at hc
  exact hc

end SectionConjecture
