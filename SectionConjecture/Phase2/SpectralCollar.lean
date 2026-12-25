import SectionConjecture.Phase2.RationalCollar
import SectionConjecture.Phase2.StableNodes
import SectionConjecture.Standard.GaussValuation

/-!
# Points of the full preimage of a closed collar

The patching in §3 of *The p-adic section conjecture* (`prop:patching`) splits the local
factors over the algebra of analytic functions on the full preimage of a closed annulus.
Its supremum norm runs over all points of that affinoid, including those where evaluation
of the regular functions has a kernel. `SplitsOnRationalCollar` only bounds the norm by
rank-one valuations of `Ω F`. A monic equation over the Laurent polynomials in the
parameter compares the two bounds: Galois conjugation bounds the coefficients of the minimal
polynomial at the rank-one points, and the Gauss points of the two boundary circles bound
them at every point of the preimage.
-/

namespace SectionConjecture.Phase2

open Polynomial
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin Pointwise

section General

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A Laurent polynomial in `t` is `t^(-N) P(t)` for a polynomial `P`. -/
theorem exists_eq_inv_pow_mul_aeval {t : L} (ht : t ≠ 0) {y : L}
    (hy : y ∈ Algebra.adjoin K {t, t⁻¹}) :
    ∃ (N : ℕ) (P : K[X]), y = t⁻¹ ^ N * aeval t P := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact ⟨0, X, by simp⟩
    · exact ⟨1, 1, by simp⟩
  | algebraMap c => exact ⟨0, C c, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨N₁, P₁, rfl⟩ := hy
    obtain ⟨N₂, P₂, rfl⟩ := hz
    refine ⟨N₁ + N₂, X ^ N₂ * P₁ + X ^ N₁ * P₂, ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_X, inv_pow, pow_add]
    field_simp
  | mul y z _ _ hy hz =>
    obtain ⟨N₁, P₁, rfl⟩ := hy
    obtain ⟨N₂, P₂, rfl⟩ := hz
    exact ⟨N₁ + N₂, P₁ * P₂, by rw [map_mul, pow_add]; ring⟩

/-- `t^(-N) P(t)` is a Laurent polynomial in `t`. -/
theorem inv_pow_mul_aeval_mem {t : L} (N : ℕ) (P : K[X]) :
    t⁻¹ ^ N * aeval t P ∈ Algebra.adjoin K {t, t⁻¹} := by
  refine mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) N) ?_
  exact Algebra.adjoin_mono (by simp) (Polynomial.aeval_mem_adjoin_singleton K t)

/-- For `t` transcendental over `K`, the Laurent polynomials `K[t, t⁻¹]` are integrally closed:
they are a localization of the polynomial ring `K[X]`. -/
theorem isIntegrallyClosed_adjoin_inv {t : L} (ht : Transcendental K t) :
    IsIntegrallyClosed (Algebra.adjoin K {t, t⁻¹}) := by
  have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  let u : Lˣ := Units.mk0 t ht0
  let e : LaurentPolynomial K →+* L := LaurentPolynomial.eval₂ (algebraMap K L) u
  have he (N : ℕ) (P : K[X]) :
      e (LaurentPolynomial.T (-N) * Polynomial.toLaurent P) = t⁻¹ ^ N * aeval t P := by
    rw [map_mul, LaurentPolynomial.eval₂_T_neg_n, LaurentPolynomial.eval₂_toLaurent]
    rfl
  have hmem (f : LaurentPolynomial K) : e f ∈ Algebra.adjoin K {t, t⁻¹} := by
    obtain ⟨n, P, hP⟩ := LaurentPolynomial.exists_T_pow f
    have hf : f = LaurentPolynomial.T (-n) * Polynomial.toLaurent P := by
      rw [hP, mul_comm, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
        LaurentPolynomial.T_zero, mul_one]
    rw [hf, he]
    exact inv_pow_mul_aeval_mem n P
  let φ : LaurentPolynomial K →+* Algebra.adjoin K {t, t⁻¹} :=
    e.codRestrict (Algebra.adjoin K {t, t⁻¹}).toSubring hmem
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun f hf ↦ ?_
    have hf' : e f = 0 := congrArg Subtype.val hf
    obtain ⟨n, P, hP⟩ := LaurentPolynomial.exists_T_pow f
    have h0 : aeval t P = 0 := by
      have := congrArg e hP
      rw [LaurentPolynomial.eval₂_toLaurent, map_mul, hf', zero_mul] at this
      exact this
    have hP0 : P = 0 := by
      by_contra hne
      exact ht ⟨P, hne, h0⟩
    rw [hP0, map_zero] at hP
    exact (LaurentPolynomial.isUnit_T n).mul_left_eq_zero.mp hP.symm
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨N, P, rfl⟩ := exists_eq_inv_pow_mul_aeval ht0 hy
    exact ⟨_, Subtype.ext (he N P)⟩
  have : IsIntegrallyClosed (LaurentPolynomial K) :=
    isIntegrallyClosed_of_isLocalization _ (Submonoid.powers (X : K[X]))
      (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)
  exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective φ ⟨hinj, hsurj⟩)

end General

section Valuations

variable {L : Type*} [Field L]

/-- `|y| ≤ |z|` at `V` once `y / z ∈ V`. -/
theorem valuation_le_of_mul_inv_mem {V : ValuationSubring L} {y z : L} (hz : z ≠ 0)
    (h : y * z⁻¹ ∈ V) : V.valuation y ≤ V.valuation z := by
  have h1 := (V.valuation_le_one_iff _).mpr h
  calc V.valuation y = V.valuation (y * z⁻¹) * V.valuation z := by
        rw [← map_mul, inv_mul_cancel_right₀ hz]
    _ ≤ 1 * V.valuation z := mul_le_mul_left h1 _
    _ = V.valuation z := one_mul _

/-- `y / z ∈ V` once `|y| ≤ |z|` at `V`. -/
theorem mul_inv_mem_of_valuation_le {V : ValuationSubring L} {y z : L}
    (h : V.valuation y ≤ V.valuation z) : y * z⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
  exact mul_inv_le_one_of_le₀ h zero_le

/-- The coefficients of a monic polynomial over an algebraically closed field are bounded by
the bound on its roots, at every valuation. -/
theorem valuation_coeff_le_of_roots [IsAlgClosed L] (V : ValuationSubring L) {P : L[X]}
    (hP : P.Monic) {c : L} (hc : c ≠ 0) (hroots : ∀ y, P.IsRoot y → V.valuation y ≤ V.valuation c)
    (j : ℕ) : V.valuation (P.coeff j) ≤ V.valuation c ^ (P.natDegree - j) := by
  have hint := Polynomial.isIntegral_coeff_of_factors (R := V.toSubring) (P.scaleRoots c⁻¹)
    (by rw [(monic_scaleRoots_iff _).mpr hP |>.leadingCoeff]; exact isIntegral_one)
    (IsAlgClosed.splits _) (fun y hy ↦ ?_) j
  · have hmem := LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring hint
    rw [coeff_scaleRoots, inv_pow] at hmem
    rw [← map_pow]
    exact valuation_le_of_mul_inv_mem (pow_ne_zero _ hc) hmem
  · have h0 : P.IsRoot (y * c) := by
      have := scaleRoots_eval_mul P (y * c) c⁻¹
      rw [show c⁻¹ * (y * c) = y by field_simp, hy.eq_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hc))
    have h1 := mul_inv_mem_of_valuation_le (hroots _ h0)
    rw [mul_inv_cancel_right₀ hc] at h1
    exact isIntegral_algebraMap (x := (⟨y, h1⟩ : V.toSubring))

end Valuations

section Pointwise

variable {L G : Type*} [Field L] [Group G] [MulSemiringAction G L]

/-- A group acting on `L` fixes the trivial valuation subring. -/
theorem valuationSubring_smul_top (g : G) : g • (⊤ : ValuationSubring L) = ⊤ := by
  ext x
  simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_top]

/-- A group acting on `L` permutes the rank-one valuation subrings. -/
theorem isCoatom_smul {V : ValuationSubring L} (hV : IsCoatom V) (g : G) : IsCoatom (g • V) := by
  refine ⟨fun h ↦ hV.1 ?_, fun U hU ↦ ?_⟩
  · rw [← inv_smul_smul g V, h, valuationSubring_smul_top]
  · have hlt : V < g⁻¹ • U := by
      rw [← smul_inv_smul g U] at hU
      refine lt_of_le_not_ge ((ValuationSubring.pointwise_smul_le_pointwise_smul_iff).mp hU.le)
        fun h ↦ hU.not_ge ?_
      simpa using (ValuationSubring.pointwise_smul_le_pointwise_smul_iff (g := g)).mpr h
    rw [← smul_inv_smul g U, hV.2 _ hlt, valuationSubring_smul_top]

/-- Comparing values at a translate `g • V` is comparing values at `V` after `g⁻¹`. -/
theorem smul_valuation_le_iff (g : G) (V : ValuationSubring L) (y z : L) :
    (g • V).valuation y ≤ (g • V).valuation z ↔
      V.valuation (g⁻¹ • y) ≤ V.valuation (g⁻¹ • z) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨⟨g⁻¹ • (a : L), ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.mp a.2⟩, ?_⟩
    rw [← ha, smul_mul']
  · rintro ⟨a, ha⟩
    refine ⟨⟨g • (a : L), ValuationSubring.smul_mem_pointwise_smul g _ V a.2⟩, ?_⟩
    rw [show (g • (a : L)) * z = g • ((a : L) * g⁻¹ • z) by rw [smul_mul', smul_inv_smul], ha,
      smul_inv_smul]

end Pointwise

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- A point of the full preimage of the closed collar `|p|^b ≤ |t|^r ≤ |p|^a` in the
patching of §3 (`prop:patching`) of *The p-adic section conjecture*: a nonarchimedean
multiplicative seminorm on the functions regular over the punctured line. It restricts to
the absolute value of `W` on the algebraic constants, normalized by `|p| = 1/p`. Its kernel
need not be trivial. -/
def IsCollarPoint (p : ℕ) (W : ValuationSubring (Ω F)) (D : IntermediateField K₀ (Ω F))
    (t : K₀) (ht : t ≠ 0) (r a b : ℕ) (φ : MulRingSeminorm (collarRing D t)) : Prop :=
  IsNonarchimedean φ ∧
    (∀ (z : collarRing D t) (c : Kbar k F), (z : Ω F) = c → ∀ n : ℤ,
      (φ z ≤ (p : ℝ) ^ n ↔ W.valuation (c : Ω F) ≤ W.valuation (p : Ω F) ^ (-n))) ∧
    (1 / (p : ℝ)) ^ b ≤ φ (collarUnit D t ht : collarRing D t) ^ r ∧
    φ (collarUnit D t ht : collarRing D t) ^ r ≤ (1 / (p : ℝ)) ^ a

/-- Splitting on the closed collar of rational depths `[a/r, b/r]` used in §3
(`prop:patching`) of *The p-adic section conjecture*, tested against every point of its
full preimage. This is the bound satisfied by the supremum norm of the affinoid algebra
on that preimage. -/
def SplitsOnSpectralCollar (p : ℕ) (W : ValuationSubring (Ω F)) (D : IntermediateField K₀ (Ω F))
    (t : K₀) (N : ℕ) {s : ℕ} (e : Fin s → ℕ) : Prop :=
  ∃ ht : t ≠ 0, ∃ r : ℕ, 0 < r ∧
    ∃ a b : ℕ, r * N ≤ a ∧ a < b ∧
      ∀ (C A : Type) [Field C] [CharZero C] [IsAlgClosed C]
        [NormedCommRing A] [CompleteSpace A] [Algebra C A] (f : collarRing D t →+* A),
        (∀ (x : collarRing D t) (n : ℕ),
          (∀ φ : MulRingSeminorm (collarRing D t), IsCollarPoint p W D t ht r a b φ →
            φ x ≤ (1 / (p : ℝ)) ^ n) →
          ‖f x‖ ≤ (1 / (p : ℝ)) ^ n) →
        Nonempty ((∀ i, AdjoinRoot ((X : A[X]) ^ e i -
            Polynomial.C (f (collarUnit D t ht : collarRing D t)))) ≃ₐ[A]
              ((Σ i, rootsOfUnity (e i) C) → A))

/-- An element of `Ω` outside `k̄` is transcendental over `k̄`. -/
theorem transcendental_of_notMem_Kbar {t : Ω F} (ht : t ∉ Kbar k F) :
    Transcendental (Kbar k F) t := fun h ↦
  ht (mem_algebraicClosure_iff.mpr (h.restrictScalars k))

/-- `Ω` has transcendence degree one over `k̄`. -/
theorem trdeg_Kbar_eq_one (hF : IsCurveFunctionField k F) :
    Algebra.trdeg (Kbar k F) (Ω F) = 1 := by
  have h1 := trdeg_add_eq (A := Ω F) k (Kbar k F)
  have h2 := trdeg_add_eq (A := Ω F) k F
  rw [trdeg_eq_zero (R := k) (A := Kbar k F), zero_add] at h1
  rw [trdeg_eq_zero (R := F) (A := Ω F), add_zero, hF.trdeg_eq_one] at h2
  rw [h1, ← h2]

/-- `Ω` is algebraic over `k̄(t)` for every `t ∉ k̄`. -/
theorem isAlgebraic_adjoin_of_notMem_Kbar (hF : IsCurveFunctionField k F) {t : Ω F}
    (ht : t ∉ Kbar k F) : Algebra.IsAlgebraic (Kbar k F)⟮t⟯ (Ω F) := by
  have hb : IsTranscendenceBasis (Kbar k F) (fun _ : Unit ↦ t) :=
    (algebraicIndependent_unique_type_iff.mpr (transcendental_of_notMem_Kbar ht)
      ).isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [trdeg_Kbar_eq_one hF]; simp)
  have := hb.isAlgebraic_field
  rwa [Set.range_const] at this

/-- A function regular over the punctured line is integral over the Laurent polynomials
`k̄[t, t⁻¹]`: every valuation ring of `Ω` containing them is trivial on `F`, or lies over a
place of `F` at which `t` is a unit. -/
theorem isIntegral_adjoin_of_mem_collarRing [CharZero k] (hF : IsCurveFunctionField k F)
    (D : IntermediateField K₀ (Ω F)) {t : K₀} (ht : t ≠ 0) (x : collarRing D t) :
    IsIntegral (Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}) (x : Ω F) := by
  by_contra hni
  obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure (Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹})
      (Ω F)).toSubring) (x := (x : Ω F)) hni
  have hV : ∀ y ∈ Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}, y ∈ V :=
    fun y hy ↦ hRV (Subalgebra.algebraMap_mem _ (⟨y, hy⟩ :
      Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}))
  refine hxV ?_
  by_cases hproper : ∃ a : F, algebraMap F (Ω F) a ∉ V
  · have : WeilCurves.FunctionField.IsFunctionField k F := hF.isFunctionField
    let Q : WeilCurves.FunctionField.Place k F :=
      ⟨V.comap (algebraMap F (Ω F)), by
        obtain ⟨a, ha⟩ := hproper
        exact fun he ↦ ha (show a ∈ V.comap (algebraMap F (Ω F)) from he ▸ trivial),
        fun z ↦ by
          change algebraMap F (Ω F) (algebraMap k F z) ∈ V
          rw [← IsScalarTower.algebraMap_apply,
            IsScalarTower.algebraMap_apply k (Kbar k F) (Ω F)]
          exact hV _ (Subalgebra.algebraMap_mem _ _)⟩
    have htV : (t : Ω F) ∈ V := hV _ (Algebra.subset_adjoin (Set.mem_insert _ _))
    have htiV : (t : Ω F)⁻¹ ∈ V :=
      hV _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))
    have ht0 : (t : Ω F) ≠ 0 := fun h ↦ ht (Subtype.ext h)
    have htval : V.valuation (t : Ω F) = 1 := by
      refine le_antisymm ((V.valuation_le_one_iff _).mpr htV) ?_
      have hi := (V.valuation_le_one_iff _).mpr htiV
      rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).mpr ht0)] at hi
      exact hi
    exact x.property.2 (Place.ofWC Q) V (fun _ ↦ Q.mem_iff_ord_nonneg) htval
  · push Not at hproper
    let j := (algebraMap F (Ω F)).codRestrict V.toSubring hproper
    exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring
      (IsIntegral.map_of_comp_eq j (RingHom.id _) (RingHom.ext fun _ ↦ rfl)
        (Algebra.IsIntegral.isIntegral (R := F) (x : Ω F)))


/-- An automorphism of `Ω` over `k̄(t)` moves a rank-one point of the closed collar
`|p|^b ≤ |t|^r ≤ |p|^a` to another one. -/
theorem collar_smul {p : ℕ} {W : ValuationSubring (Ω F)} {t : K₀} {r a b : ℕ}
    (g : Ω F ≃ₐ[IntermediateField.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}] Ω F)
    {V : ValuationSubring (Ω F)} (hV : IsCoatom V)
    (hc : ∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W)
    (h₁ : V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r)
    (h₂ : V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a) :
    IsCoatom (g • V) ∧ (∀ c : Kbar k F, (c : Ω F) ∈ g • V ↔ (c : Ω F) ∈ W) ∧
      (g • V).valuation (p : Ω F) ^ b ≤ (g • V).valuation (t : Ω F) ^ r ∧
      (g • V).valuation (t : Ω F) ^ r ≤ (g • V).valuation (p : Ω F) ^ a := by
  have hfix (y : Ω F) (hy : y ∈ IntermediateField.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}) :
      g⁻¹ • y = y := (g⁻¹).commutes ⟨y, hy⟩
  have htK : (t : Ω F) ∈ IntermediateField.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹} :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hpK (m : ℕ) :
      (p : Ω F) ^ m ∈ IntermediateField.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹} :=
    pow_mem (natCast_mem _ p) m
  refine ⟨isCoatom_smul hV g, fun c ↦ ?_, ?_, ?_⟩
  · rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
      hfix (c : Ω F) (IntermediateField.algebraMap_mem _ c)]
    exact hc c
  · rw [← map_pow, ← map_pow, smul_valuation_le_iff, hfix _ (hpK b), hfix _ (pow_mem htK r),
      map_pow, map_pow]
    exact h₁
  · rw [← map_pow, ← map_pow, smul_valuation_le_iff, hfix _ (hpK a), hfix _ (pow_mem htK r),
      map_pow, map_pow]
    exact h₂

/-- **The coefficients of the minimal polynomial at a rank-one point of the collar.** For `x`
regular over the punctured line with `|x| ≤ |p|^n` at the rank-one points of the closed collar,
the coefficient of `X^j` in its minimal polynomial over the Laurent polynomials `k̄[t, t⁻¹]` has
absolute value at most `|p|^(n (d - j))` there, `d` the degree: its roots are the conjugates of
`x` over `k̄(t)`, which satisfy the same bound since the collar is stable under `Gal(Ω/k̄(t))`. -/
theorem valuation_coeff_minpoly_le [CharZero k] {p : ℕ} [Fact p.Prime]
    (hF : IsCurveFunctionField k F) {W : ValuationSubring (Ω F)}
    {D : IntermediateField K₀ (Ω F)} {t : K₀} (ht : t ≠ 0)
    (htK : (t : Ω F) ∉ Kbar k F) {r a b : ℕ} (x : collarRing D t) (n : ℕ)
    (hx : ∀ V : ValuationSubring (Ω F), IsCoatom V →
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
      V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r →
      V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a →
      V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ n)
    {V : ValuationSubring (Ω F)} (hV : IsCoatom V)
    (hc : ∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W)
    (h₁ : V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r)
    (h₂ : V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a) (j : ℕ) :
    V.valuation ((minpoly (Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹})
        (x : Ω F)).coeff j : Ω F) ≤
      V.valuation (p : Ω F) ^ (n * ((minpoly (Algebra.adjoin (Kbar k F)
        {(t : Ω F), (t : Ω F)⁻¹}) (x : Ω F)).natDegree - j)) := by
  classical
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  set S := Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}
  set K₁ := IntermediateField.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}
  have hT := transcendental_of_notMem_Kbar htK
  have hK : (Kbar k F)⟮(t : Ω F)⟯ = K₁ := by
    refine le_antisymm (IntermediateField.adjoin.mono _ _ _ (by simp)) ?_
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro y (rfl | rfl)
    · exact IntermediateField.mem_adjoin_simple_self _ _
    · exact inv_mem (IntermediateField.mem_adjoin_simple_self _ _)
  have : Algebra.IsAlgebraic K₁ (Ω F) := by
    have h := isAlgebraic_adjoin_of_notMem_Kbar hF htK
    rw [hK] at h
    exact h
  have : Normal K₁ (Ω F) := { splits' := fun _ ↦ IsAlgClosed.splits _ }
  have : IsIntegrallyClosed S := isIntegrallyClosed_adjoin_inv hT
  have hxi : IsIntegral S (x : Ω F) := isIntegral_adjoin_of_mem_collarRing hF D ht x
  have hgauss : minpoly K₁ (x : Ω F) = (minpoly S (x : Ω F)).map (algebraMap S K₁) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K₁ hxi
  have hmon := (minpoly.monic hxi).map (algebraMap S (Ω F))
  have hcoeff : ((minpoly S (x : Ω F)).map (algebraMap S (Ω F))).coeff j =
      ((minpoly S (x : Ω F)).coeff j : Ω F) := coeff_map _ _
  have hdeg : ((minpoly S (x : Ω F)).map (algebraMap S (Ω F))).natDegree =
      (minpoly S (x : Ω F)).natDegree := (minpoly.monic hxi).natDegree_map _
  have hp0 : (p : Ω F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h := valuation_coeff_le_of_roots V hmon (pow_ne_zero n hp0) (fun y hy ↦ ?_) j
  · rwa [hcoeff, hdeg, map_pow, ← pow_mul] at h
  · have hy' : aeval y (minpoly K₁ (x : Ω F)) = 0 := by
      rw [hgauss, aeval_map_algebraMap]
      rwa [IsRoot, eval_map, ← aeval_def] at hy
    have hmin : minpoly K₁ (x : Ω F) = minpoly K₁ y :=
      minpoly.eq_of_irreducible_of_monic
        (minpoly.irreducible (Algebra.IsIntegral.isIntegral (x : Ω F))) hy'
        (minpoly.monic (Algebra.IsIntegral.isIntegral (x : Ω F)))
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      ((Normal.minpoly_eq_iff_mem_orbit (F := K₁) (Ω F)).mp hmin)
    obtain ⟨hV', hc', h₁', h₂'⟩ := collar_smul g hV hc h₁ h₂
    have hb := hx _ hV' hc' h₁' h₂'
    rw [← map_pow, smul_valuation_le_iff, ← hg, inv_smul_smul,
      show g⁻¹ • (p : Ω F) ^ n = (p : Ω F) ^ n from
        (g⁻¹).commutes ⟨_, pow_mem (natCast_mem K₁ p) n⟩] at hb
    exact hb


/-- Real bookkeeping for `collarPoint_le_of_mem_adjoin`: `c ≤ p^(δ - μ)` and `w ≤ p^(-δ)`
give `c w ≤ p^(-μ)`. -/
theorem mul_le_zpow_of_le {p c w : ℝ} (hp : 0 < p) (hw : 0 ≤ w) {δ μ : ℤ}
    (hc : c ≤ p ^ (δ - μ)) (hw' : w ≤ p ^ (-δ)) : c * w ≤ p ^ (-μ) :=
  calc c * w ≤ p ^ (δ - μ) * p ^ (-δ) := mul_le_mul hc hw' hw (zpow_nonneg hp.le _)
    _ = p ^ (-μ) := by rw [← zpow_add₀ hp.ne']; ring_nf

/-- **A Laurent polynomial at the points of the full preimage of a closed collar.** If a
Laurent polynomial `q` in `t` has `|q| ≤ |p|^m` at the rank-one points of the closed collar
`|p|^b ≤ |t|^r ≤ |p|^a`, then also at every point of its full preimage. Write
`q = t^(-N) ∑ cᵢ tⁱ`. At the Gauss points of the two boundary circles each monomial is bounded
by `q`, so `|cᵢ| |t|^(i - N) ≤ |p|^m` with `|t|^r = |p|^a` or `|p|^b`; at a collar point the
monomial is bounded by its value on the boundary circle on the side of the sign of `i - N`. -/
theorem collarPoint_le_of_mem_adjoin [CharZero k] {p : ℕ} [Fact p.Prime]
    (hF : IsCurveFunctionField k F) {W : ValuationSubring (Ω F)} (hp : (p : Ω F)⁻¹ ∉ W)
    (hr : IsCoatom W) {D : IntermediateField K₀ (Ω F)} {t : K₀} (ht : t ≠ 0)
    (htK : (t : Ω F) ∉ Kbar k F) {r a b : ℕ} (hr0 : 0 < r) (q : collarRing D t)
    (hq : (q : Ω F) ∈ Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}) (m : ℕ)
    (hqV : ∀ V : ValuationSubring (Ω F), IsCoatom V →
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
      V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r →
      V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a →
      V.valuation (q : Ω F) ≤ V.valuation (p : Ω F) ^ m)
    (φ : MulRingSeminorm (collarRing D t)) (hφ : IsCollarPoint p W D t ht r a b φ) :
    φ q ≤ (1 / (p : ℝ)) ^ m := by
  classical
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpR : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hp0 : (p : Ω F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht0 : (t : Ω F) ≠ 0 := fun h ↦ ht (Subtype.ext h)
  obtain ⟨hna, hconst, hlow, hupp⟩ := hφ
  set U : collarRing D t := (collarUnit D t ht : collarRing D t)
  set Ui : collarRing D t := (((collarUnit D t ht)⁻¹ : (collarRing D t)ˣ) : collarRing D t)
  have hρ0 : 0 < φ U := by
    have h : 0 < φ U ^ r := lt_of_lt_of_le (by positivity) hlow
    rcases (apply_nonneg φ U).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow hr0.ne'] at h
      exact absurd h (lt_irrefl 0)
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    have : (1 / (p : ℝ)) ^ a < (1 / (p : ℝ)) ^ b :=
      pow_lt_pow_right_of_lt_one₀ (by positivity) ((div_lt_one hpR).mpr hp1) h
    linarith [hlow.trans hupp]
  have hT := transcendental_of_notMem_Kbar htK
  have : Algebra.IsAlgebraic (Kbar k F)⟮(t : Ω F)⟯ (Ω F) :=
    isAlgebraic_adjoin_of_notMem_Kbar hF htK
  have hu : (algebraMap (Kbar k F) (Ω F) (p : Kbar k F))⁻¹ ∉ W := by rwa [map_natCast]
  obtain ⟨N, P, hqP⟩ := exists_eq_inv_pow_mul_aeval ht0 hq
  have hWp : W.valuation (p : Ω F) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp0
  have key (A : ℕ) (hA₁ : a ≤ A) (hA₂ : A ≤ b) (i : ℕ) :
      W.valuation ((P.coeff i ^ r : Kbar k F) : Ω F) * W.valuation (p : Ω F) ^ (A * i) ≤
        W.valuation (p : Ω F) ^ (A * N + m * r) := by
    obtain ⟨V, hV, hc, hVt, hG⟩ :=
      Standard.exists_isCoatom_gauss_valuationSubring hT W hr hu hr0 (A : ℤ)
    rw [map_natCast, zpow_natCast] at hVt
    have hpV : V.valuation (p : Ω F) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (natCast_mem V.toSubring p)
    have hqv := hqV V hV hc (by rw [hVt]; exact pow_le_pow_right_of_le_one' hpV hA₂)
      (by rw [hVt]; exact pow_le_pow_right_of_le_one' hpV hA₁)
    have haev : aeval (t : Ω F) P = (t : Ω F) ^ N * q := by
      rw [hqP, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, one_mul]
    have hg := hG P i
    rw [haev, map_mul, map_mul, map_pow, map_pow] at hg
    have h1 : V.valuation ((P.coeff i : Kbar k F) : Ω F) * V.valuation (t : Ω F) ^ i ≤
        V.valuation (t : Ω F) ^ N * V.valuation (p : Ω F) ^ m :=
      hg.trans (by gcongr)
    have h2 := pow_le_pow_left' h1 r
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm i r, mul_comm N r, pow_mul, pow_mul,
      hVt, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← map_pow, ← map_pow, ← map_mul,
      ← map_pow] at h2
    have hmem := mul_inv_mem_of_valuation_le h2
    have hK : ((P.coeff i : Kbar k F) : Ω F) ^ r * (p : Ω F) ^ (A * i) *
        ((p : Ω F) ^ (A * N + m * r))⁻¹ =
          ((P.coeff i ^ r * (p : Kbar k F) ^ (A * i) * ((p : Kbar k F) ^ (A * N + m * r))⁻¹ :
            Kbar k F) : Ω F) := by
      push_cast
      ring
    rw [hK] at hmem
    have hmemW : ((P.coeff i : Kbar k F) : Ω F) ^ r * (p : Ω F) ^ (A * i) *
        ((p : Ω F) ^ (A * N + m * r))⁻¹ ∈ W := by
      rw [hK]
      exact (hc (P.coeff i ^ r * (p : Kbar k F) ^ (A * i) *
        ((p : Kbar k F) ^ (A * N + m * r))⁻¹)).mp hmem
    have h3 := valuation_le_of_mul_inv_mem (pow_ne_zero _ hp0) hmemW
    rw [map_mul, map_pow, map_pow, map_pow] at h3
    push_cast
    rw [map_pow]
    exact h3
  let ι : Kbar k F →+* collarRing D t := (algebraMap (Kbar k F) (Ω F)).codRestrict
    (collarRing D t) fun c ↦ laurent_mem_collarRing D ht (Subalgebra.algebraMap_mem _ c)
  have cbound (A : ℕ) (hA₁ : a ≤ A) (hA₂ : A ≤ b) (i : ℕ) :
      φ (ι (P.coeff i)) ^ r ≤ (p : ℝ) ^ (((A * i : ℕ) : ℤ) - ((A * N + m * r : ℕ) : ℤ)) := by
    have hW : W.valuation ((P.coeff i ^ r : Kbar k F) : Ω F) ≤
        W.valuation (p : Ω F) ^ (((A * N + m * r : ℕ) : ℤ) - ((A * i : ℕ) : ℤ)) := by
      rw [zpow_sub₀ hWp, zpow_natCast, zpow_natCast,
        le_div_iff₀ (pow_pos (pos_iff_ne_zero.mpr hWp) _)]
      exact key A hA₁ hA₂ i
    rw [← map_pow, ← map_pow]
    exact (hconst (ι (P.coeff i ^ r)) (P.coeff i ^ r) rfl _).mpr (by rwa [neg_sub])
  have hrep : q = Ui ^ N * ∑ i ∈ P.support, ι (P.coeff i) * U ^ i := by
    apply Subtype.ext
    rw [hqP, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    push_cast
    rfl
  have hUi : φ Ui = (φ U)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, show U * Ui = 1 from (collarUnit D t ht).mul_inv, map_one]
  rw [hrep, map_mul, map_pow, hUi]
  rcases P.support.eq_empty_or_nonempty with hs | hs
  · rw [hs, Finset.sum_empty, map_zero, mul_zero]
    positivity
  obtain ⟨i, -, hle⟩ := IsNonarchimedean.finset_image_add_of_nonempty (hna := hna)
    (g := fun i ↦ ι (P.coeff i) * U ^ i) (hs := hs)
  rw [map_mul, map_pow] at hle
  have hc0 : 0 ≤ φ (ι (P.coeff i)) := apply_nonneg _ _
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
  refine le_of_pow_le_pow_left₀ hr0.ne' (by positivity) ?_
  have hs0 : 0 < φ U ^ r := pow_pos hρ0 r
  have hX : ((φ U)⁻¹ ^ N * (φ (ι (P.coeff i)) * φ U ^ i)) ^ r =
      φ (ι (P.coeff i)) ^ r * ((φ U ^ r) ^ i * ((φ U ^ r)⁻¹) ^ N) := by
    ring
  have hgoal : ((1 / (p : ℝ)) ^ m) ^ r = (p : ℝ) ^ (-((m * r : ℕ) : ℤ)) := by
    rw [one_div, inv_pow, inv_pow, ← pow_mul, zpow_neg, zpow_natCast]
  rw [hX, hgoal]
  rcases le_or_gt N i with hNi | hiN
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hNi
    have hw : (φ U ^ r) ^ (N + e) * ((φ U ^ r)⁻¹) ^ N = (φ U ^ r) ^ e := by
      rw [pow_add, inv_pow, mul_comm ((φ U ^ r) ^ N), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hs0.ne'), mul_one]
    rw [hw]
    refine mul_le_zpow_of_le (δ := ((a * e : ℕ) : ℤ)) hpR (by positivity)
      ((cbound a le_rfl hab (N + e)).trans_eq (by push_cast; ring_nf)) ?_
    refine (pow_le_pow_left₀ hs0.le hupp e).trans_eq ?_
    rw [one_div, inv_pow, inv_pow, ← pow_mul, zpow_neg, zpow_natCast]
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hiN.le
    have hw : (φ U ^ r) ^ i * ((φ U ^ r)⁻¹) ^ (i + e) = ((φ U ^ r)⁻¹) ^ e := by
      rw [pow_add, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hs0.ne'), one_mul]
    rw [hw]
    refine mul_le_zpow_of_le (δ := -((b * e : ℕ) : ℤ)) hpR (by positivity)
      ((cbound b hab le_rfl i).trans_eq (by push_cast; ring_nf)) ?_
    have hinv : (φ U ^ r)⁻¹ ≤ (p : ℝ) ^ b := by
      have := inv_anti₀ (by positivity) hlow
      rwa [one_div, inv_pow, inv_inv] at this
    refine (pow_le_pow_left₀ (by positivity) hinv e).trans_eq ?_
    rw [neg_neg, ← pow_mul, zpow_natCast]

/-- **A monic equation with collar bounds on its coefficients**, for the norm test in
the patching of §3 (`prop:patching`) of *The p-adic section conjecture*; see
`blueprint/Phase2.md`, "Remaining gluing step". Let `x` be regular over the punctured line
for `t`, with `|x| ≤ |p|^n` at every rank-one point of the closed collar. Take the minimal
polynomial `Q` of `x` over `k̄(t)`. Its coefficients are Laurent polynomials in `t`, since
`x` is integral over `k̄[t, t⁻¹]`. Prolong the Gauss norms of the two boundary circles to
`Ω F`; they lie in the collar. All conjugates of `x` there have absolute value at most
`|p|^n`, so the coefficient of `X^j` has Gauss norm at most `|p|^(n (deg Q - j))` on both
circles. A Laurent polynomial is bounded at every point of the closed annulus by the larger
of its two boundary Gauss norms, which gives the bound at every collar point.
This needs further decomposition. -/
theorem exists_monic_of_collar_bounds [CharZero k] {p : ℕ} [Fact p.Prime]
    (hF : IsCurveFunctionField k F) {W : ValuationSubring (Ω F)} (hp : (p : Ω F)⁻¹ ∉ W)
    (hr : IsCoatom W) {D : IntermediateField K₀ (Ω F)} {t : K₀} (ht : t ≠ 0)
    (htK : (t : Ω F) ∉ Kbar k F) {r a b : ℕ} (hr0 : 0 < r) (x : collarRing D t) (n : ℕ)
    (hx : ∀ V : ValuationSubring (Ω F), IsCoatom V →
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
      V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r →
      V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a →
      V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ n) :
    ∃ Q : (collarRing D t)[X], Q.Monic ∧ 0 < Q.natDegree ∧ Q.eval x = 0 ∧
      ∀ j < Q.natDegree, ∀ φ : MulRingSeminorm (collarRing D t),
        IsCollarPoint p W D t ht r a b φ →
          φ (Q.coeff j) ≤ (1 / (p : ℝ)) ^ (n * (Q.natDegree - j)) := by
  have hxi := isIntegral_adjoin_of_mem_collarRing hF D ht x
  let ι : Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹} →+* collarRing D t :=
    (algebraMap _ (Ω F)).codRestrict (collarRing D t) fun s ↦ laurent_mem_collarRing D ht s.2
  have hι : (collarRing D t).subtype.comp ι = algebraMap _ (Ω F) := rfl
  have hdeg : ((minpoly _ (x : Ω F)).map ι).natDegree = (minpoly _ (x : Ω F)).natDegree :=
    (minpoly.monic hxi).natDegree_map ι
  refine ⟨(minpoly _ (x : Ω F)).map ι, (minpoly.monic hxi).map ι, ?_, ?_, fun j hj φ hφ ↦ ?_⟩
  · rw [hdeg]
    exact minpoly.natDegree_pos hxi
  · apply Subtype.val_injective
    change (collarRing D t).subtype _ = 0
    rw [eval_map, hom_eval₂, hι, ← aeval_def]
    exact minpoly.aeval _ _
  · rw [hdeg, coeff_map]
    exact collarPoint_le_of_mem_adjoin hF hp hr ht htK hr0 _
      ((minpoly (Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}) (x : Ω F)).coeff j).2 _
      (fun V hV hc h₁ h₂ ↦ valuation_coeff_minpoly_le hF ht htK x n hx hV hc h₁ h₂ j) φ hφ

/-- A root of a monic polynomial is bounded by `c` at a nonarchimedean multiplicative
seminorm once each coefficient of `X^j` is bounded by `c ^ (deg - j)`. -/
theorem le_of_monic_eval_eq_zero {R : Type*} [CommRing R] {φ : MulRingSeminorm R}
    (hφ : IsNonarchimedean φ) {Q : R[X]} (hQ : Q.Monic) (hd : 0 < Q.natDegree) {x : R}
    (hx : Q.eval x = 0) {c : ℝ} (hc : 0 ≤ c)
    (hcoeff : ∀ j < Q.natDegree, φ (Q.coeff j) ≤ c ^ (Q.natDegree - j)) : φ x ≤ c := by
  by_contra hlt
  rw [not_le] at hlt
  set d := Q.natDegree
  have hsum : x ^ d = -∑ j ∈ Finset.range d, Q.coeff j * x ^ j := by
    have h := hx
    rw [hQ.as_sum, eval_add, eval_finsetSum] at h
    simp only [eval_pow, eval_X, eval_mul, eval_C] at h
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨j, hj, hle⟩ := IsNonarchimedean.finset_image_add_of_nonempty (hna := hφ)
    (g := fun j ↦ Q.coeff j * x ^ j) (hs := Finset.nonempty_range_iff.mpr hd.ne')
  have hjd : j < d := Finset.mem_range.mp hj
  have hx0 : 0 < φ x := hc.trans_lt hlt
  have hlt' : φ (Q.coeff j * x ^ j) < φ x ^ d := by
    rw [map_mul, map_pow]
    calc φ (Q.coeff j) * φ x ^ j ≤ c ^ (d - j) * φ x ^ j :=
          mul_le_mul_of_nonneg_right (hcoeff j hjd) (pow_nonneg hx0.le _)
      _ < φ x ^ (d - j) * φ x ^ j :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hc (by omega)) (pow_pos hx0 _)
      _ = φ x ^ d := by rw [← pow_add, Nat.sub_add_cancel hjd.le]
  have h := congrArg φ hsum
  rw [map_pow, map_neg_eq_map] at h
  exact not_lt_of_ge (h.le.trans hle) hlt'

/-- **The norm test at points with a kernel**, for the patching in §3 (`prop:patching`) of
*The p-adic section conjecture*. A bound `|x| ≤ |p|^n` at all rank-one points of the closed
collar holds at every point of its full preimage. The monic equation of
`exists_monic_of_collar_bounds` rules out a larger value. -/
theorem collarPoint_le_of_valuation_bounds [CharZero k] {p : ℕ} [Fact p.Prime]
    (hF : IsCurveFunctionField k F) {W : ValuationSubring (Ω F)} (hp : (p : Ω F)⁻¹ ∉ W)
    (hr : IsCoatom W) {D : IntermediateField K₀ (Ω F)} {t : K₀} (ht : t ≠ 0)
    (htK : (t : Ω F) ∉ Kbar k F) {r a b : ℕ} (hr0 : 0 < r) (x : collarRing D t) (n : ℕ)
    (hx : ∀ V : ValuationSubring (Ω F), IsCoatom V →
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
      V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r →
      V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a →
      V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ n)
    (φ : MulRingSeminorm (collarRing D t)) (hφ : IsCollarPoint p W D t ht r a b φ) :
    φ x ≤ (1 / (p : ℝ)) ^ n := by
  obtain ⟨Q, hQ, hd, hQx, hcoeff⟩ := exists_monic_of_collar_bounds hF hp hr ht htK hr0 x n hx
  refine le_of_monic_eval_eq_zero hφ.1 hQ hd hQx (by positivity) fun j hj ↦ ?_
  rw [← pow_mul]
  exact hcoeff j hj φ hφ

/-- The rank-one norm test of `SplitsOnRationalCollar` implies the test at all points
of the full preimage of the collar, as used in §3 (`prop:patching`). -/
theorem SplitsOnRationalCollar.toSpectral [CharZero k] {p N s : ℕ} [Fact p.Prime]
    {W : ValuationSubring (Ω F)} {D : IntermediateField K₀ (Ω F)} {t : K₀} {e : Fin s → ℕ}
    (h : SplitsOnRationalCollar p W D t N e) (hF : IsCurveFunctionField k F)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (htK : (t : Ω F) ∉ Kbar k F) :
    SplitsOnSpectralCollar p W D t N e := by
  obtain ⟨ht, r, hr0, a, b, ha, hab, hs⟩ := h
  refine ⟨ht, r, hr0, a, b, ha, hab, fun C A _ _ _ _ _ _ f hnorm ↦ hs C A f ?_⟩
  exact fun x n hx ↦ hnorm x n fun φ hφ ↦
    collarPoint_le_of_valuation_bounds hF hp hr ht htK hr0 x n hx φ hφ

end SectionConjecture.Phase2

