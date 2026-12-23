import SectionConjecture.PartI.ConstantSpaces
import SectionConjecture.PartI.IntrinsicDivisor
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# The diagonal place of a constant extension

For the Abel maps in §6 (`sec:solv`), Lemma 9.3 (`lem:fibre`).
Extend the constants of a curve function field `E / K` along `K → k`. An embedding
`j : E → k` over `K` is a `k`-point of the extended curve, with residue map
`a ⊗ x ↦ a · j x` on `k ⊗[K] E`. Exactly one place of `L = Frac (k ⊗[K] E)` over `k`
is congruent to this map. An automorphism of `k` fixing the image of `j` extends to `L`
and fixes that place.
-/

namespace SectionConjecture.ConstantExtension

open scoped TensorProduct IntermediateField IntermediateField.algebraAdjoinAdjoin

noncomputable section

section Diagonal

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k]

/-- The evaluation `a ⊗ x ↦ a · j x` of the base change at the `k`-point `j`. -/
def diagEval (j : E →ₐ[K] k) : k ⊗[K] E →ₐ[k] k :=
  Algebra.TensorProduct.lift (AlgHom.id k k) j fun _ _ ↦ mul_comm _ _

/-- A pure tensor specializes to the product of the two images. -/
@[simp]
theorem diagEval_tmul (j : E →ₐ[K] k) (a : k) (x : E) : diagEval j (a ⊗ₜ[K] x) = a * j x :=
  Algebra.TensorProduct.lift_tmul _ _ _ a x

/-- Diagonal evaluation fixes the constants. -/
theorem diagEval_algebraMap (j : E →ₐ[K] k) (a : k) :
    diagEval j (algebraMap k (k ⊗[K] E) a) = a :=
  (diagEval j).commutes a

variable [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
  [IsFractionRing (k ⊗[K] E) L]

/-- A place of `L / k` is **diagonal at `j`** if every element of `k ⊗[K] E` is congruent at it
to its value under `diagEval j` (Lemma 9.3, `lem:fibre`). -/
def IsDiagonal (j : E →ₐ[K] k) (P : TauCeti.Place k L) : Prop :=
  ∀ z : k ⊗[K] E, P.valuation (algebraMap (k ⊗[K] E) L z - algebraMap k L (diagEval j z)) < 1

namespace IsDiagonal

variable {j : E →ₐ[K] k} {P : TauCeti.Place k L}

omit [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L] in
/-- The diagonal valuation ring contains the tensor product. -/
theorem mem_integers (hP : IsDiagonal j P) (z : k ⊗[K] E) :
    algebraMap (k ⊗[K] E) L z ∈ P.integers := by
  rw [TauCeti.Place.mem_integers_iff]
  have h := P.valuation.map_add (algebraMap (k ⊗[K] E) L z - algebraMap k L (diagEval j z))
    (algebraMap k L (diagEval j z))
  rw [sub_add_cancel] at h
  exact h.trans (max_le (hP z).le (P.mem_integers_iff.mp (P.algebraMap_mem_integers _)))

omit [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L] in
/-- **The valuation formula**: an element of `k ⊗[K] E` vanishes at the diagonal place exactly
when its diagonal value is zero. -/
theorem valuation_lt_one_iff (hP : IsDiagonal j P) (z : k ⊗[K] E) :
    P.valuation (algebraMap (k ⊗[K] E) L z) < 1 ↔ diagEval j z = 0 := by
  constructor
  · intro hz
    by_contra hc
    have h := P.valuation.map_sub (algebraMap (k ⊗[K] E) L z)
      (algebraMap (k ⊗[K] E) L z - algebraMap k L (diagEval j z))
    rw [sub_sub_cancel, P.isTrivialOn.eq_one _ hc] at h
    exact lt_irrefl _ (h.trans_lt (max_lt hz (hP z)))
  · intro hz
    have h := hP z
    rwa [hz, map_zero, sub_zero] at h

omit [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L] in
/-- The residue of an element of `k ⊗[K] E` at the diagonal place is its diagonal value. -/
theorem residue_eq (hP : IsDiagonal j P) (z : k ⊗[K] E) :
    IsLocalRing.residue P.integers ⟨_, hP.mem_integers z⟩ =
      algebraMap k P.ResidueField (diagEval j z) := by
  have hsub : ((⟨_, hP.mem_integers z⟩ - algebraMap k P.integers (diagEval j z) :
      P.integers) : L) = algebraMap (k ⊗[K] E) L z - algebraMap k L (diagEval j z) := by
    rw [← ValuationSubring.algebraMap_apply P.integers
        (⟨_, hP.mem_integers z⟩ - algebraMap k P.integers (diagEval j z)),
      _root_.map_sub, ← IsScalarTower.algebraMap_apply k P.integers L,
      ValuationSubring.algebraMap_apply]
  have h := hP z
  rw [← hsub, ← P.residue_eq_zero_iff_valuation_lt_one, _root_.map_sub, sub_eq_zero] at h
  rw [h, IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq]

end IsDiagonal

/-- Two places at which `y` is regular coincide if they have the same zeros on the Dedekind
model `R_y`, the integral closure of `k[y]` (Stichtenoth, Section III.2). -/
theorem eq_of_forall_valuation_lt_one_iff [CharZero k] (hL : TauCeti.IsFunctionField k L) {y : L}
    (hy : Transcendental k y) {P Q : TauCeti.Place k L} (hyP : y ∈ P.integers)
    (hyQ : y ∈ Q.integers)
    (h : ∀ r ∈ integralClosure (Algebra.adjoin k {y}) L,
      P.valuation r < 1 ↔ Q.valuation r < 1) : P = Q := by
  have : FiniteDimensional k⟮y⟯ L := hL.finiteDimensional_adjoin hy
  have : IsPrincipalIdealRing (Algebra.adjoin k {y}) :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental k y hy).surjective
  have : IsDedekindDomain (integralClosure (Algebra.adjoin k {y}) L) :=
    integralClosure.isDedekindDomain (Algebra.adjoin k {y}) k⟮y⟯ L
  have : IsFractionRing (integralClosure (Algebra.adjoin k {y}) L) L :=
    integralClosure.isFractionRing_of_finite_extension k⟮y⟯ L
  have hRP (r : integralClosure (Algebra.adjoin k {y}) L) :
      algebraMap (integralClosure (Algebra.adjoin k {y}) L) L r ∈ P.integers :=
    P.mem_integers_of_isIntegral_adjoin hyP r.2
  have hRQ (r : integralClosure (Algebra.adjoin k {y}) L) :
      algebraMap (integralClosure (Algebra.adjoin k {y}) L) L r ∈ Q.integers :=
    Q.mem_integers_of_isIntegral_adjoin hyQ r.2
  refine P.center_injective hRP hRQ
    (IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun r ↦ ?_))
  rw [TauCeti.Place.mem_center_asIdeal, TauCeti.Place.mem_center_asIdeal]
  exact h r r.2

section CharZero

variable [CharZero K] [CharZero k]

private theorem function_fields (hE : IsCurveFunctionField K E) :
    TauCeti.IsFunctionField K E ∧ TauCeti.IsFunctionField k L ∧ IsCurveFunctionField k L := by
  have hL : IsCurveFunctionField k L := curve hE L
  have : Algebra.EssFiniteType K E := IntermediateField.fg_top_iff.mp hE.fg
  have : Algebra.EssFiniteType k L := IntermediateField.fg_top_iff.mp hL.fg
  exact ⟨TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hE.trdeg_eq_one,
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hL.trdeg_eq_one, hL⟩

/-- **The diagonal place exists** (Lemma 9.3, `lem:fibre`): Stichtenoth's Theorem 1.1.19
for the image of `k ⊗[K] E` in `L` and the kernel of the diagonal evaluation. -/
theorem exists_isDiagonal (hE : IsCurveFunctionField K E) (j : E →ₐ[K] k) :
    ∃ P : TauCeti.Place k L, IsDiagonal j P := by
  obtain ⟨hE', hL', hL⟩ := function_fields (k := k) (L := L) hE
  obtain ⟨x, hx⟩ := hE'.exists_transcendental
  have hy := inc_transcendental (L := L) hL hx
  let I : Ideal (algebraMap (k ⊗[K] E) L).range :=
    (RingHom.ker (diagEval j)).map (algebraMap (k ⊗[K] E) L).rangeRestrict
  have hmem (z : k ⊗[K] E) (hz : diagEval j z = 0) :
      (algebraMap (k ⊗[K] E) L).rangeRestrict z ∈ I :=
    Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hz)
  have hkR (c : k) : algebraMap k L c ∈ (algebraMap (k ⊗[K] E) L).range :=
    RingHom.mem_range.mpr
      ⟨algebraMap k (k ⊗[K] E) c, (IsScalarTower.algebraMap_apply k (k ⊗[K] E) L c).symm⟩
  have hItop : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one]
    intro h1
    obtain ⟨z, hz, hz1⟩ := (Ideal.mem_map_iff_of_surjective _
      (algebraMap (k ⊗[K] E) L).rangeRestrict_surjective).mp h1
    have hz' : z = 1 := by
      apply IsFractionRing.injective (k ⊗[K] E) L
      rw [map_one]
      exact congrArg Subtype.val hz1
    rw [RingHom.mem_ker, hz', map_one] at hz
    exact one_ne_zero hz
  have hIbot : I ≠ ⊥ := by
    have h1 : algebraMap (k ⊗[K] E) L (j x ⊗ₜ[K] (1 : E)) = algebraMap k L (j x) :=
      (IsScalarTower.algebraMap_apply k (k ⊗[K] E) L (j x)).symm
    have h2 : algebraMap (k ⊗[K] E) L ((1 : k) ⊗ₜ[K] x) = inc (K := K) k L x := rfl
    intro hbot
    have hw := hmem (j x ⊗ₜ[K] (1 : E) - (1 : k) ⊗ₜ[K] x)
      (by rw [map_sub, diagEval_tmul, diagEval_tmul, map_one, mul_one, one_mul, sub_self])
    rw [hbot, Ideal.mem_bot] at hw
    have h0 : algebraMap (k ⊗[K] E) L (j x ⊗ₜ[K] (1 : E) - (1 : k) ⊗ₜ[K] x) = 0 :=
      congrArg Subtype.val hw
    rw [map_sub, h1, h2, sub_eq_zero] at h0
    exact hy (by rw [← h0]; exact isAlgebraic_algebraMap (j x))
  obtain ⟨P, -, hP⟩ :=
    TauCeti.Place.exists_forall_mem_integers_and_valuation_lt_one hL' hkR hItop hIbot
  refine ⟨P, ?_⟩
  intro z
  have h := hP _ (hmem (z - algebraMap k (k ⊗[K] E) (diagEval j z))
    (by rw [map_sub, diagEval_algebraMap, sub_self]))
  rwa [RingHom.coe_rangeRestrict, map_sub, ← IsScalarTower.algebraMap_apply k (k ⊗[K] E) L] at h

/-- **The diagonal place is unique** (Lemma 9.3, `lem:fibre`). By the smoothness of the
chart (`lift_regular`), the elements of `R_y` with `y = 1 ⊗ x` come from `k ⊗[K] E`, and the
valuation formula fixes their zeros. -/
theorem IsDiagonal.eq (hE : IsCurveFunctionField K E) {j : E →ₐ[K] k}
    {P Q : TauCeti.Place k L} (hP : IsDiagonal j P) (hQ : IsDiagonal j Q) : P = Q := by
  obtain ⟨hE', hL', hL⟩ := function_fields (k := k) (L := L) hE
  obtain ⟨x, hx⟩ := hE'.exists_transcendental
  refine eq_of_forall_valuation_lt_one_iff hL' (inc_transcendental (L := L) hL hx)
    (hP.mem_integers ((1 : k) ⊗ₜ[K] x)) (hQ.mem_integers ((1 : k) ⊗ₜ[K] x)) fun r hr ↦ ?_
  obtain ⟨w, rfl⟩ := lift_regular (k := k) (L := L) hE hx hr
  rw [hP.valuation_lt_one_iff, hQ.valuation_lt_one_iff]

end CharZero

/-! ### Extending an automorphism of the constants -/

section Transport

variable (σ : k ≃ₐ[K] k)

/-- The extension of `σ ⊗ id` to the function field `L` of the base change. -/
def extendConstants : L ≃+* L :=
  IsFractionRing.ringEquivOfRingEquiv
    (Algebra.TensorProduct.congr σ (AlgEquiv.refl : E ≃ₐ[K] E)).toRingEquiv

/-- Extending an automorphism acts only on the coefficient of a pure tensor. -/
theorem congr_refl_tmul (a : k) (x : E) :
    Algebra.TensorProduct.congr σ (AlgEquiv.refl : E ≃ₐ[K] E) (a ⊗ₜ[K] x) = σ a ⊗ₜ[K] x := by
  simp

omit [Algebra k L] [IsScalarTower k (k ⊗[K] E) L] in
/-- The action on the fraction field extends the action on the tensor product. -/
theorem extendConstants_algebraMap (z : k ⊗[K] E) :
    extendConstants (E := E) (L := L) σ (algebraMap (k ⊗[K] E) L z) =
      algebraMap (k ⊗[K] E) L (Algebra.TensorProduct.congr σ (AlgEquiv.refl : E ≃ₐ[K] E) z) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (Algebra.TensorProduct.congr σ (AlgEquiv.refl : E ≃ₐ[K] E)).toRingEquiv z

/-- `τ` is semilinear over `σ`. -/
theorem extendConstants_algebraMap_const (c : k) :
    extendConstants (E := E) (L := L) σ (algebraMap k L c) = algebraMap k L (σ c) := by
  have h (a : k) : algebraMap k L a = algebraMap (k ⊗[K] E) L (a ⊗ₜ[K] (1 : E)) :=
    IsScalarTower.algebraMap_apply k (k ⊗[K] E) L a
  rw [h, h, extendConstants_algebraMap, congr_refl_tmul]

omit [Algebra k L] [IsScalarTower k (k ⊗[K] E) L] in
/-- `τ` fixes the original function field. -/
theorem extendConstants_inc (x : E) :
    extendConstants (E := E) (L := L) σ (inc (K := K) k L x) = inc (K := K) k L x := by
  change extendConstants (E := E) (L := L) σ (algebraMap (k ⊗[K] E) L ((1 : k) ⊗ₜ[K] x)) =
    algebraMap (k ⊗[K] E) L ((1 : k) ⊗ₜ[K] x)
  rw [extendConstants_algebraMap, congr_refl_tmul, map_one]

/-- Specialization commutes with automorphisms fixing the diagonal embedding. -/
theorem diagEval_congr (j : E →ₐ[K] k) (hσ : ∀ x, σ (j x) = j x) (z : k ⊗[K] E) :
    diagEval j (Algebra.TensorProduct.congr σ (AlgEquiv.refl : E ≃ₐ[K] E) z) =
      σ (diagEval j z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => rw [congr_refl_tmul, diagEval_tmul, diagEval_tmul, map_mul, hσ]
  | add z w hz hw => simp only [map_add, hz, hw]

theorem IsDiagonal.transport {j : E →ₐ[K] k} (hσ : ∀ x, σ (j x) = j x)
    {P : TauCeti.Place k L} (hP : IsDiagonal j P) :
    IsDiagonal j (TauCeti.Place.equivOfRingEquiv σ.toRingEquiv
      (extendConstants (E := E) (L := L) σ) (extendConstants_algebraMap_const σ) P) := by
  intro z
  obtain ⟨z, rfl⟩ := (Algebra.TensorProduct.congr σ (AlgEquiv.refl : E ≃ₐ[K] E)).surjective z
  rw [TauCeti.Place.valuation_equivOfRingEquiv, diagEval_congr σ j hσ,
    ← extendConstants_algebraMap (L := L) σ z,
    ← extendConstants_algebraMap_const (E := E) (L := L) σ (diagEval j z),
    ← map_sub (extendConstants (E := E) (L := L) σ), RingEquiv.symm_apply_apply]
  exact hP z

/-- **The diagonal place is fixed** by every automorphism of the constants fixing `j(E)`
(Lemma 9.3, `lem:fibre`). -/
theorem IsDiagonal.equivOfRingEquiv_eq [CharZero K] [CharZero k]
    (hE : IsCurveFunctionField K E) {j : E →ₐ[K] k} (hσ : ∀ x, σ (j x) = j x)
    {P : TauCeti.Place k L} (hP : IsDiagonal j P) :
    TauCeti.Place.equivOfRingEquiv σ.toRingEquiv (extendConstants (E := E) (L := L) σ)
      (extendConstants_algebraMap_const σ) P = P :=
  (hP.transport σ hσ).eq hE hP

end Transport

end Diagonal

/-! ### The geometric cover `B = K̄(E)` -/

section Geometric

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- An automorphism fixing `E` and `K̄` fixes `B = K̄(E)` pointwise (Lemma 9.3,
`lem:fibre`). -/
theorem fixes_geometric_cover {E : IntermediateField F (Ω F)} {σ : Ω F ≃ₐ[F] Ω F}
    (hσ : σ ∈ (E ⊔ IntermediateField.adjoin F (Kbar K F : Set (Ω F))).fixingSubgroup)
    (b : IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))) : σ b = b := by
  have hb := b.2
  change (b : Ω F) ∈ (IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))).toSubfield at hb
  rw [geometric_cover_adjoin_toSubfield_eq E] at hb
  exact (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ _ hb

end Geometric

end

end SectionConjecture.ConstantExtension
