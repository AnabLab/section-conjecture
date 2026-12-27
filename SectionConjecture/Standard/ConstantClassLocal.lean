import SectionConjecture.Standard.ConstantClassCup
import SectionConjecture.Standard.InvariantDivisorDegree

/-!
# Two-cocycles of functions that are trivial at every point

Let `X` be a smooth projective curve over `k` with function field `F`, let `L` be the function field
of `X_{K̄}` and `G = Gal(K̄/k)`. We say that `f : G × G → Lˣ` is trivial at a point `P` of `X_{K̄}`
(`IsTrivialAt`) if for some locally constant `y : G → Lˣ` the values of `f · ∂y` are units with
residue `1` at all conjugates of `P`. If `f` is trivial at every point, then

* there are divisors `D_σ` of degree zero on `X_{K̄}`, locally constant in `σ`, such that
  `σ D_τ - D_{στ} + D_σ = div f(σ, τ)` (`exists_divisor_cochain`);
* the value of `f` at a Galois invariant divisor along which `f` has no zeros and poles is the
  coboundary of a cochain `G → K̄ˣ` (`isUnitCoboundary_eval_of_invariant`).

For the second statement, `y` has to be replaced by a cochain of units at the orbit of `P`. Its
orders there are a one-cocycle with values in the permutation module `⨁_{Q ∈ G P} ℤ`, which has
trivial `H¹` (`IsTrivialAt.exists_unit`).
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti.AlgebraicGeometry AbelKummer ConstantExtension
open TauCeti.Divisor (principal degree eval IsUnitAtSupport)
open scoped TensorProduct

variable {k F Kb L : Type} [Field k] [Field F] [Algebra k F] [Field Kb] [Algebra k Kb]
  [Field L] [Algebra Kb L] [Algebra (Kb ⊗[k] F) L] [IsScalarTower Kb (Kb ⊗[k] F) L]
  [IsFractionRing (Kb ⊗[k] F) L]

/-- The action of a product of constant-field automorphisms is the composite action on places. -/
theorem placeAct_mul (σ τ : Gal(Kb/k)) (P : TauCeti.Place Kb L) :
    placeAct F (σ * τ) P = placeAct F σ (placeAct F τ P) :=
  equivOfRingEquiv_extendConstants_mul σ τ P

/-- The identity automorphism fixes every geometric place. -/
theorem placeAct_one (P : TauCeti.Place Kb L) : placeAct F (1 : Gal(Kb/k)) P = P :=
  (placeAct F (1 : Gal(Kb/k))).injective (by rw [← placeAct_mul, mul_one])

/-- Transporting both a place and a function by the same automorphism preserves the order. -/
theorem ord_placeAct_funAct (σ : Gal(Kb/k)) (P : TauCeti.Place Kb L) (f : Lˣ) :
    (placeAct F σ P).ord (funAct F σ f : L) = P.ord (f : L) := by
  refine (TauCeti.Place.ord_equivOfRingEquiv _ _ _ P _).trans ?_
  exact congrArg P.ord ((extendConstants (E := F) (L := L) σ).symm_apply_apply (f : L))

/-- The order of a conjugate function is the order of the original function at the inverse
conjugate place. -/
theorem ord_funAct (σ ρ : Gal(Kb/k)) (P : TauCeti.Place Kb L) (f : Lˣ) :
    (placeAct F ρ P).ord (funAct F σ f : L) = (placeAct F (σ⁻¹ * ρ) P).ord (f : L) := by
  rw [← ord_placeAct_funAct (F := F) σ (placeAct F (σ⁻¹ * ρ) P),
    ← placeAct_mul, mul_inv_cancel_left]

/-- The points of `X_{K̄}` have finitely many conjugates. -/
theorem finite_range_placeAct [IsAlgClosure k Kb] [CharZero k] (hF : IsCurveFunctionField k F)
    (hL : TauCeti.IsFunctionField Kb L) (P : TauCeti.Place Kb L) :
    (Set.range fun σ : Gal(Kb/k) ↦ placeAct F σ P).Finite := by
  have h := (isLocallyConstant_divAct F hF hL (Finsupp.single P 1)).range_finite
  refine Set.Finite.of_finite_image (f := fun Q ↦ (Finsupp.single Q 1 : TauCeti.Divisor Kb L))
    (h.subset ?_) fun Q _ R _ hQR ↦ Finsupp.single_left_injective one_ne_zero hQR
  rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
  exact ⟨σ, transport_single _ _ _ P 1⟩

variable (F) in
/-- `f : G × G → Lˣ` is trivial at the point `P`: up to the coboundary of a cochain `G → Lˣ`, its
values are units with residue `1` at all conjugates of `P`. -/
def IsTrivialAt (f : Gal(Kb/k) × Gal(Kb/k) → Lˣ) (P : TauCeti.Place Kb L) : Prop :=
  ∃ y : Gal(Kb/k) → Lˣ, IsLocallyConstant y ∧ ∀ σ τ ρ : Gal(Kb/k),
    (placeAct F ρ P).ord (f (σ, τ) * funCob F y (σ, τ) : Lˣ) = 0 ∧
      (placeAct F ρ P).normResidueOrOne (f (σ, τ) * funCob F y (σ, τ)) = 1

variable {f : Gal(Kb/k) × Gal(Kb/k) → Lˣ} {P : TauCeti.Place Kb L}

/-- Triviality at `P` does not change under coboundaries. -/
theorem IsTrivialAt.mul_funCob (h : IsTrivialAt F f P) {u : Gal(Kb/k) → Lˣ}
    (hu : IsLocallyConstant u) : IsTrivialAt F (f * funCob F u) P := by
  obtain ⟨y, hy, h⟩ := h
  refine ⟨y * u⁻¹, hy.mul hu.inv, fun σ τ ρ ↦ ?_⟩
  rw [funCob_mul, funCob_inv, Pi.mul_apply, mul_mul_mul_comm, mul_inv_cancel, mul_one]
  exact h σ τ ρ

/-- The order of a function coboundary is the additive coboundary of its orders on the orbit. -/
theorem ord_funCob (y : Gal(Kb/k) → Lˣ) (σ τ ρ : Gal(Kb/k)) (P : TauCeti.Place Kb L) :
    (placeAct F ρ P).ord (funCob F y (σ, τ) : L) = (placeAct F (σ⁻¹ * ρ) P).ord (y τ : L) -
      (placeAct F ρ P).ord (y (σ * τ) : L) + (placeAct F ρ P).ord (y σ : L) := by
  rw [funCob, Units.val_mul, TauCeti.Place.ord_mul _ (Units.ne_zero _) (Units.ne_zero _),
    Units.val_div_eq_div_val, TauCeti.Place.ord_div _ (Units.ne_zero _) (Units.ne_zero _),
    ord_funAct]

/-- If `f` is trivial at `P`, and has no zeros and poles at the conjugates of `P`, then it is
trivialized there by a cochain of units. -/
theorem IsTrivialAt.exists_unit [IsAlgClosure k Kb] [CharZero k] (hF : IsCurveFunctionField k F)
    (hL : TauCeti.IsFunctionField Kb L) (h : IsTrivialAt F f P)
    (hf : ∀ σ τ ρ : Gal(Kb/k), (placeAct F ρ P).ord (f (σ, τ) : L) = 0) :
    ∃ y : Gal(Kb/k) → Lˣ, IsLocallyConstant y ∧ (∀ σ τ ρ : Gal(Kb/k),
      (placeAct F ρ P).ord (f (σ, τ) * funCob F y (σ, τ) : Lˣ) = 0 ∧
        (placeAct F ρ P).normResidueOrOne (f (σ, τ) * funCob F y (σ, τ)) = 1) ∧
      ∀ σ ρ : Gal(Kb/k), (placeAct F ρ P).ord (y σ : L) = 0 := by
  classical
  obtain ⟨y, hy, h⟩ := h
  let n (σ ρ : Gal(Kb/k)) : ℤ := (placeAct F ρ P).ord (y σ : L)
  have hn (σ τ ρ : Gal(Kb/k)) : n (σ * τ) ρ = n σ ρ + n τ (σ⁻¹ * ρ) := by
    have h1 := (h σ τ ρ).1
    rw [Units.val_mul, TauCeti.Place.ord_mul _ (Units.ne_zero _) (Units.ne_zero _), hf,
      ord_funCob] at h1
    simp only [n]
    omega
  have hn' (σ : Gal(Kb/k)) {ρ ρ' : Gal(Kb/k)} (hρ : placeAct F ρ P = placeAct F ρ' P) :
      n σ ρ = n σ ρ' := by simp only [n, hρ]
  -- the cocycle vanishes on the stabilizer of `P`
  have hstab (τ : Gal(Kb/k)) (hτ : placeAct F τ P = P) : n τ 1 = 0 := by
    have hpow (m : ℕ) : placeAct F (τ⁻¹ ^ m) P = P := by
      have h1 : placeAct F τ⁻¹ P = P := by
        conv_lhs => rw [← hτ]
        rw [← placeAct_mul, inv_mul_cancel, placeAct_one]
      induction m with
      | zero => rw [pow_zero, placeAct_one]
      | succ m ih => rw [pow_succ, placeAct_mul, h1, ih]
    have h1 (m : ℕ) : n (τ ^ m) 1 = m * n τ 1 := by
      induction m with
      | zero =>
        have := hn 1 1 1
        rw [mul_one, inv_one, one_mul] at this
        rw [pow_zero, Nat.cast_zero, zero_mul]
        omega
      | succ m ih =>
        rw [pow_succ, hn, ih, hn' τ (ρ := (τ ^ m)⁻¹ * 1) (ρ' := 1) (by
          rw [mul_one, ← inv_pow, hpow, placeAct_one])]
        push_cast
        ring
    by_contra h0
    have h2 : (Set.range fun σ ↦ n σ 1).Finite :=
      (hy.comp fun u : Lˣ ↦ (placeAct F (1 : Gal(Kb/k)) P).ord (u : L)).range_finite
    refine Set.infinite_range_of_injective (f := fun m : ℕ ↦ n (τ ^ m) 1) ?_
      (h2.subset (by rintro _ ⟨m, rfl⟩; exact ⟨_, rfl⟩))
    intro a b hab
    simp only [h1] at hab
    exact_mod_cast mul_right_cancel₀ h0 hab
  -- so it is the coboundary of a function `Z` on the orbit
  have hZ {ρ ρ' : Gal(Kb/k)} (hρ : placeAct F ρ P = placeAct F ρ' P) : n ρ ρ = n ρ' ρ' := by
    have h1 : placeAct F (ρ⁻¹ * ρ') P = P := by
      rw [placeAct_mul, ← hρ,
        ← placeAct_mul, inv_mul_cancel, placeAct_one]
    have h2 := hn ρ (ρ⁻¹ * ρ') ρ'
    rw [mul_inv_cancel_left, hn' (ρ⁻¹ * ρ') (h1.trans (placeAct_one P).symm), hstab _ h1,
      add_zero] at h2
    rw [h2, hn' ρ hρ]
  have hfin := (finite_range_placeAct hF hL P).to_subtype
  let O := Set.range fun σ : Gal(Kb/k) ↦ placeAct F σ P
  obtain ⟨z, hz0, hz⟩ := TauCeti.Place.exists_ne_zero_forall_ord_eq
    (P := (Subtype.val : O → TauCeti.Place Kb L)) Subtype.val_injective
    fun Q ↦ n Q.2.choose Q.2.choose
  have hz' (ρ : Gal(Kb/k)) : (placeAct F ρ P).ord z = n ρ ρ := by
    let Q : O := ⟨placeAct F ρ P, ρ, rfl⟩
    exact (hz Q).trans (hZ Q.2.choose_spec)
  let ζ : Lˣ := Units.mk0 z hz0
  let u (σ : Gal(Kb/k)) : Lˣ := funAct F σ ζ / ζ
  have hu : funCob F u = 1 := by
    funext p
    simp only [funCob, u, map_div, funAct_mul, Pi.one_apply]
    rw [div_div_div_eq, div_mul_div_comm, div_eq_one]
    ac_rfl
  refine ⟨y * u, hy.mul ((isLocallyConstant_funAct F ζ).div (IsLocallyConstant.const ζ)),
    fun σ τ ρ ↦ ?_, fun σ ρ ↦ ?_⟩
  · rw [funCob_mul, hu, Pi.one_apply, mul_one]
    exact h σ τ ρ
  · rw [Pi.mul_apply, Units.val_mul, TauCeti.Place.ord_mul _ (Units.ne_zero _) (Units.ne_zero _),
      Units.val_div_eq_div_val, TauCeti.Place.ord_div _ (Units.ne_zero _) (Units.ne_zero _),
      ord_funAct]
    change n σ ρ + ((placeAct F (σ⁻¹ * ρ) P).ord z - (placeAct F ρ P).ord z) = 0
    rw [hz', hz']
    have h1 := hn σ (σ⁻¹ * ρ) ρ
    rw [mul_inv_cancel_left] at h1
    omega

/-- If `f` is trivial at every point, the trivializations can be chosen to depend only on the orbit
of the point, and to be units wherever `f` is. -/
theorem exists_trivializations [IsAlgClosure k Kb] [CharZero k] (hF : IsCurveFunctionField k F)
    (hL : TauCeti.IsFunctionField Kb L) (hf : ∀ P, IsTrivialAt F f P) :
    ∃ Y : TauCeti.Place Kb L → Gal(Kb/k) → Lˣ, (∀ P, IsLocallyConstant (Y P)) ∧
      (∀ (ρ : Gal(Kb/k)) P, Y (placeAct F ρ P) = Y P) ∧
      (∀ (P : TauCeti.Place Kb L) σ τ, P.ord (f (σ, τ) * funCob F (Y P) (σ, τ) : Lˣ) = 0 ∧
        P.normResidueOrOne (f (σ, τ) * funCob F (Y P) (σ, τ)) = 1) ∧
      ∀ P : TauCeti.Place Kb L,
        (∀ σ τ ρ : Gal(Kb/k), (placeAct F ρ P).ord (f (σ, τ) : L) = 0) →
          ∀ σ, P.ord (Y P σ : L) = 0 := by
  classical
  let := geomPlaceAction (k := k) (Kb := Kb) (L := L) F
  have key (P : TauCeti.Place Kb L) : ∃ y : Gal(Kb/k) → Lˣ, IsLocallyConstant y ∧
      (∀ σ τ ρ : Gal(Kb/k), (placeAct F ρ P).ord (f (σ, τ) * funCob F y (σ, τ) : Lˣ) = 0 ∧
        (placeAct F ρ P).normResidueOrOne (f (σ, τ) * funCob F y (σ, τ)) = 1) ∧
      ((∀ σ τ ρ : Gal(Kb/k), (placeAct F ρ P).ord (f (σ, τ) : L) = 0) →
        ∀ σ ρ : Gal(Kb/k), (placeAct F ρ P).ord (y σ : L) = 0) := by
    by_cases h : ∀ σ τ ρ : Gal(Kb/k), (placeAct F ρ P).ord (f (σ, τ) : L) = 0
    · obtain ⟨y, hy, h1, h2⟩ := (hf P).exists_unit hF hL h
      exact ⟨y, hy, h1, fun _ ↦ h2⟩
    · obtain ⟨y, hy, h1⟩ := hf P
      exact ⟨y, hy, h1, fun h' ↦ (h h').elim⟩
  choose y hy h1 h2 using key
  let o (P : TauCeti.Place Kb L) : TauCeti.Place Kb L :=
    (Quotient.mk (MulAction.orbitRel Gal(Kb/k) (TauCeti.Place Kb L)) P).out
  have ho (P) : ∃ ρ : Gal(Kb/k), placeAct F ρ (o P) = P :=
    MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel
      Gal(Kb/k) (TauCeti.Place Kb L)) P)).symm)
  refine ⟨fun P ↦ y (o P), fun P ↦ hy _, fun ρ P ↦ ?_, fun P σ τ ↦ ?_, fun P hP σ ↦ ?_⟩
  · have : o (placeAct F ρ P) = o P :=
      congrArg Quotient.out (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨ρ, rfl⟩))
    simp only [this]
  · obtain ⟨ρ, hρ⟩ := ho P
    have := h1 (o P) σ τ ρ
    rwa [hρ] at this
  · obtain ⟨ρ, hρ⟩ := ho P
    have := h2 (o P) (fun σ τ ρ' ↦ by
      have h3 := hP σ τ (ρ' * ρ⁻¹)
      rwa [← hρ, ← placeAct_mul, inv_mul_cancel_right] at h3) σ ρ
    rwa [hρ] at this

/-- A sum of locally constant functions is locally constant. -/
theorem isLocallyConstant_finsetSum {X ι A : Type*} [TopologicalSpace X] [AddCommMonoid A]
    (s : Finset ι) {g : ι → X → A} (h : ∀ i ∈ s, IsLocallyConstant (g i)) :
    IsLocallyConstant fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The divisor of a cochain trivial at every point is the coboundary of a locally constant
cochain of degree-zero divisors. This constructs the divisor-class cocycle in Lichtenbaum's
*Duality theorems for curves over p-adic fields*. -/
theorem exists_divisor_cochain [IsAlgClosure k Kb] [CharZero k] (hF : IsCurveFunctionField k F)
    (hL : TauCeti.IsFunctionField Kb L) (hfloc : IsLocallyConstant f)
    (hf : ∀ P, IsTrivialAt F f P) :
    ∃ D : Gal(Kb/k) → TauCeti.Divisor Kb L, IsLocallyConstant D ∧ (∀ σ, degree (D σ) = 0) ∧
      ∀ σ τ, divAct F σ (D τ) - D (σ * τ) + D σ = principal hL (f (σ, τ)) := by
  classical
  obtain ⟨Y, hYloc, hYact, hY, -⟩ := exists_trivializations hF hL hf
  -- the finitely many points where `f` has a zero or a pole, and their conjugates
  let B : Set (TauCeti.Place Kb L) := {P | ∃ σ τ ρ : Gal(Kb/k), (placeAct F ρ P).ord (f (σ, τ)) ≠ 0}
  have hBfin : B.Finite := by
    have h1 : (⋃ g ∈ Set.range f, ⋃ P ∈ ((principal hL g).support : Set (TauCeti.Place Kb L)),
        Set.range fun σ : Gal(Kb/k) ↦ placeAct F σ P).Finite :=
      hfloc.range_finite.biUnion fun g _ ↦ (Finset.finite_toSet _).biUnion fun P _ ↦
        finite_range_placeAct hF hL P
    refine h1.subset ?_
    rintro P ⟨σ, τ, ρ, h⟩
    refine Set.mem_biUnion ⟨(σ, τ), rfl⟩ (Set.mem_biUnion (x := placeAct F ρ P) ?_
      ⟨ρ⁻¹, by simp only [← placeAct_mul, inv_mul_cancel, placeAct_one]⟩)
    rw [Finset.mem_coe, WeilDivisor.mem_support_iff, TauCeti.Divisor.coeff_principal]
    exact h
  have hBact (ρ : Gal(Kb/k)) (P) : placeAct F ρ P ∈ B ↔ P ∈ B := by
    constructor
    · rintro ⟨σ, τ, ρ', h⟩
      exact ⟨σ, τ, ρ' * ρ, by rwa [placeAct_mul]⟩
    · rintro ⟨σ, τ, ρ', h⟩
      exact ⟨σ, τ, ρ' * ρ⁻¹, by rwa [← placeAct_mul, inv_mul_cancel_right]⟩
  let D (σ : Gal(Kb/k)) : TauCeti.Divisor Kb L :=
    ∑ P ∈ hBfin.toFinset, Finsupp.single P (-P.ord (Y P σ : L))
  have hDcoeff (σ P) : (D σ).coeff P = if P ∈ B then -P.ord (Y P σ : L) else 0 := by
    change (D σ) P = _
    simp only [D, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp only [Set.Finite.mem_toFinset]
  have hDloc : IsLocallyConstant D := isLocallyConstant_finsetSum _ fun P _ ↦
    (hYloc P).comp fun u : Lˣ ↦ (Finsupp.single P (-P.ord (u : L)) : TauCeti.Divisor Kb L)
  have hD (σ τ) : divAct F σ (D τ) - D (σ * τ) + D σ = principal hL (f (σ, τ)) := by
    refine Finsupp.ext fun P ↦ ?_
    have h0 : (divAct F σ (D τ)).coeff P = (D τ).coeff (placeAct F σ⁻¹ P) := by
      have h1 := coeff_transport_equiv σ.toRingEquiv (extendConstants (E := F) (L := L) σ)
        (extendConstants_algebraMap_const σ) (D τ) (placeAct F σ⁻¹ P)
      rw [← h1]
      change _ = (divAct F σ (D τ)).coeff (placeAct F σ (placeAct F σ⁻¹ P))
      rw [← placeAct_mul, mul_inv_cancel, placeAct_one]
    change (divAct F σ (D τ)).coeff P - (D (σ * τ)).coeff P + (D σ).coeff P =
      (principal hL (f (σ, τ))).coeff P
    rw [h0, hDcoeff, hDcoeff, hDcoeff, TauCeti.Divisor.coeff_principal, hYact]
    simp only [hBact]
    by_cases hP : P ∈ B
    · simp only [hP, ite_true]
      have h1 := (hY P σ τ).1
      have h2 := ord_funCob (F := F) (Y P) σ τ 1 P
      rw [mul_one, placeAct_one] at h2
      rw [Units.val_mul, TauCeti.Place.ord_mul _ (Units.ne_zero _) (Units.ne_zero _), h2] at h1
      omega
    · simp only [hP, ite_false]
      by_contra h
      exact hP ⟨σ, τ, 1, by rw [placeAct_one]; omega⟩
  refine ⟨D, hDloc, fun σ ↦ ?_, hD⟩
  -- the degree is a homomorphism with finite image
  have hdeg (σ τ) : degree (D (σ * τ)) = degree (D σ) + degree (D τ) := by
    have h1 := congrArg (degree (k := Kb) (F := L)) (hD σ τ)
    rw [map_add, map_sub, degree_divAct, TauCeti.Divisor.degree_principal] at h1
    omega
  have hpow (m : ℕ) : degree (D (σ ^ m)) = m * degree (D σ) := by
    induction m with
    | zero =>
      have := hdeg 1 1
      rw [mul_one] at this
      rw [pow_zero, Nat.cast_zero, zero_mul]
      omega
    | succ m ih =>
      rw [pow_succ, hdeg, ih]
      push_cast
      ring
  by_contra h0
  refine Set.infinite_range_of_injective (f := fun m : ℕ ↦ degree (D (σ ^ m))) ?_
    ((hDloc.comp degree).range_finite.subset (by rintro _ ⟨m, rfl⟩; exact ⟨_, rfl⟩))
  intro a b hab
  simp only [hpow] at hab
  exact_mod_cast mul_right_cancel₀ h0 hab

/-- **The value of a cocycle that is trivial at every point.** If `f` is trivial at every point, its
value at a Galois invariant divisor, along which it has no zeros and poles, is a coboundary. -/
theorem isUnitCoboundary_eval_of_invariant [IsAlgClosure k Kb] [CharZero k]
    (hF : IsCurveFunctionField k F) (hL : TauCeti.IsFunctionField Kb L)
    (hf : ∀ P, IsTrivialAt F f P) {E : TauCeti.Divisor Kb L}
    (hE : ∀ σ : Gal(Kb/k), divAct F σ E = E) (hfE : ∀ p, IsUnitAtSupport E (f p)) :
    IsUnitCoboundary fun p ↦ eval E (f p) := by
  classical
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  obtain ⟨Y, hYloc, hYact, hY, hYu⟩ := exists_trivializations hF hL hf
  have hcoeff (σ : Gal(Kb/k)) (P) : E.coeff (placeAct F σ P) = E.coeff P := by
    conv_lhs => rw [← hE σ]
    exact coeff_transport_equiv _ _ _ E P
  have hsupp (σ : Gal(Kb/k)) (P) : placeAct F σ P ∈ E.support ↔ P ∈ E.support := by
    rw [WeilDivisor.mem_support_iff, WeilDivisor.mem_support_iff, hcoeff]
  have hu (P) (hP : P ∈ E.support) (σ) : P.ord (Y P σ : L) = 0 :=
    hYu P (fun σ τ ρ ↦ TauCeti.Divisor.isUnitAtSupport_iff.mp (hfE (σ, τ)) _ ((hsupp ρ P).mpr hP)) σ
  let v (P : TauCeti.Place Kb L) (σ : Gal(Kb/k)) : Kbˣ :=
    P.normResidueOrOne (Y P σ) ^ (-E.coeff P)
  let b (σ : Gal(Kb/k)) : Kbˣ := ∏ P ∈ E.support, v P σ
  have hb : IsLocallyConstant b := by
    have h1 := isLocallyConstant_finsetSum (A := Additive Kbˣ) E.support
      (g := fun P σ ↦ Additive.ofMul (v P σ)) fun P _ ↦ (hYloc P).comp
        fun u : Lˣ ↦ Additive.ofMul (P.normResidueOrOne u ^ (-E.coeff P))
    exact h1.comp Additive.toMul
  refine ⟨b, hb, fun σ τ ↦ ?_⟩
  -- reindex the product by `σ`
  have hσ : unitsAct σ (b τ) =
      ∏ P ∈ E.support, P.normResidueOrOne (funAct F σ (Y P τ)) ^ (-E.coeff P) := by
    simp only [b, map_prod]
    refine Finset.prod_bijective (placeAct F σ) (placeAct F σ).bijective
      (fun P ↦ (hsupp σ P).symm) fun P _ ↦ ?_
    rw [hcoeff, hYact, map_zpow]
    congr 1
    exact (normResidueOrOne_transport _ _ _ (WeilPairing.degree_place hL P) _).symm
  change eval E (f (σ, τ)) * b (σ * τ) = unitsAct σ (b τ) * b σ
  rw [hσ, TauCeti.Divisor.eval_eq_finsuppProd, Finsupp.prod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  have h0 : P.ord (f (σ, τ) : L) = 0 := TauCeti.Divisor.isUnitAtSupport_iff.mp (hfE (σ, τ)) P hP
  have h1 : P.ord (funAct F σ (Y P τ) : L) = 0 := by
    have h2 := ord_funAct (F := F) σ 1 P (Y P τ)
    rw [placeAct_one, mul_one] at h2
    rw [h2, ← hYact σ⁻¹ P]
    exact hu _ ((hsupp _ P).mpr hP) τ
  have h2 := (hY P σ τ).2
  have h3 : P.ord ((funAct F σ (Y P τ) / Y P (σ * τ) : Lˣ) : L) = 0 := by
    rw [Units.val_div_eq_div_val, TauCeti.Place.ord_div _ (Units.ne_zero _) (Units.ne_zero _), h1,
      hu P hP, sub_zero]
  have h4 : P.ord (funCob F (Y P) (σ, τ) : L) = 0 := by
    rw [funCob, Units.val_mul, TauCeti.Place.ord_mul _ (Units.ne_zero _) (Units.ne_zero _), h3,
      hu P hP, add_zero]
  rw [TauCeti.Place.normResidueOrOne_mul h0 h4, funCob,
    TauCeti.Place.normResidueOrOne_mul h3 (hu P hP σ),
    TauCeti.Place.normResidueOrOne_div h1 (hu P hP _)] at h2
  change P.normResidueOrOne (f (σ, τ)) ^ E.coeff P * P.normResidueOrOne (Y P (σ * τ)) ^
    (-E.coeff P) = _ * P.normResidueOrOne (Y P σ) ^ (-E.coeff P)
  generalize P.normResidueOrOne (f (σ, τ)) = a at *
  generalize P.normResidueOrOne (funAct F σ (Y P τ)) = b at *
  generalize P.normResidueOrOne (Y P (σ * τ)) = c at *
  generalize P.normResidueOrOne (Y P σ) = d at *
  have h5 : a = c * (b * d)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_eq_one] at h2
    exact h2
  rw [h5, ← mul_zpow b, zpow_neg, zpow_neg, mul_zpow, inv_zpow]
  exact mul_inv_cancel_comm _ _

end SectionConjecture.Standard
