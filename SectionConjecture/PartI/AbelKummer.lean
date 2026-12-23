import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.RingTheory.Valuation.Discrete.Normalize

import SectionConjecture.PartI.WeilReciprocity
import TauCeti.FieldTheory.FunctionField.Divisor.DisjointSupport
import TauCeti.FieldTheory.FunctionField.Divisor.Eval
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Equiv

/-!
# The Kummer calculation for division points of the Abel map

For draft Lemma 9.3 (`lem:fibre`) and Corollary 9.4 (`cor:full`). Let `div f = n D` and
`div g = n B - P + Q` on a curve over an algebraically closed field. Weil reciprocity shows
that `f(B) / g(D)` is an `n`th root of `f(P) / f(Q)`, fixed by every semilinear automorphism
fixing `f`, `P`, `Q` and the class of `B`.
-/

namespace SectionConjecture.AbelKummer

open TauCeti TauCeti.AlgebraicGeometry
open WeilReciprocity (valuation_sub_normResidueOrOne_lt_one)

noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-! ### Values at rational places -/

/-- At a rational place the local factor of `f` is the constant congruent to `f`. -/
theorem normResidueOrOne_eq {P : TauCeti.Place k F} (hP : P.degree = 1) {f : Fˣ}
    (hf : P.ord (f : F) = 0) {c : k} (hc : P.valuation ((f : F) - algebraMap k F c) < 1) :
    (P.normResidueOrOne f : k) = c := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, P.valuation_lt_one_iff_ord_pos f.ne_zero, hf] at hc
    exact hc.false
  have e := (WeilReciprocity.normResidueOrOne_eq_of_valuation_sub_lt_one hP
    (f := f) (c := Units.mk0 c hc0) hc).2
  exact congrArg Units.val e

/-- A function congruent to a nonzero constant is a unit at the place. -/
theorem ord_eq_zero_of_valuation_sub_lt_one {P : TauCeti.Place k F} {f : F} {a : k} (ha : a ≠ 0)
    (h : P.valuation (f - algebraMap k F a) < 1) : P.ord f = 0 := by
  have hv : P.valuation (algebraMap k F a) = 1 := P.isTrivialOn.eq_one a ha
  have h1 : P.valuation f = 1 := by
    have h' := P.valuation.map_add_eq_of_lt_right (x := f - algebraMap k F a)
      (y := algebraMap k F a) (by rwa [hv])
    rwa [sub_add_cancel, hv] at h'
  simp [TauCeti.Place.ord_def, h1]

/-! ### Admissible divisors -/

theorem isUnitAtSupport_single {P : TauCeti.Place k F} {f : Fˣ} (hP : P.ord (f : F) = 0) (m : ℤ) :
    TauCeti.Divisor.IsUnitAtSupport (Finsupp.single P m : TauCeti.Divisor k F) f :=
  TauCeti.Divisor.isUnitAtSupport_iff.2 fun R hR ↦ by
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hR)]
    exact hP

/-- A nonzero multiple has the same support as the original divisor. -/
theorem isUnitAtSupport_of_zsmul {n : ℤ} (hn : n ≠ 0) {D : TauCeti.Divisor k F} {g : Fˣ}
    (h : TauCeti.Divisor.IsUnitAtSupport (n • D) g) : TauCeti.Divisor.IsUnitAtSupport D g :=
  TauCeti.Divisor.isUnitAtSupport_iff.2 fun P hP ↦ TauCeti.Divisor.isUnitAtSupport_iff.1 h P (by
    rw [WeilDivisor.mem_support_iff] at hP ⊢
    rw [WeilDivisor.coeff_zsmul]
    exact mul_ne_zero hn hP)

/-- A principal divisor with all orders divisible by `n` is `n` times a divisor. -/
theorem exists_principal_eq_zsmul (hF : TauCeti.IsFunctionField k F) {n : ℤ} {f : Fˣ}
    (hdiv : ∀ R : TauCeti.Place k F, n ∣ R.ord (f : F)) :
    ∃ D : TauCeti.Divisor k F, TauCeti.Divisor.principal hF f = n • D := by
  refine ⟨Finsupp.mapRange (· / n) (Int.zero_ediv n) (TauCeti.Divisor.principal hF f),
    WeilDivisor.ext fun R ↦ ?_⟩
  rw [WeilDivisor.coeff_zsmul, TauCeti.Divisor.coeff_principal]
  change R.ord (f : F) = n * ((TauCeti.Divisor.principal hF f).coeff R / n)
  rw [TauCeti.Divisor.coeff_principal, Int.mul_ediv_cancel' (hdiv R)]

/-- Divide by an `n`th power to make a function a unit at a given place. -/
theorem exists_ord_div_zpow_eq_zero {k F : Type*} [Field k] [Field F] [Algebra k F]
    (Q : TauCeti.Place k F) {f : Fˣ} {n : ℤ}
    (hdiv : n ∣ Q.ord (f : F)) : ∃ u : Fˣ, Q.ord ((f / u ^ n : Fˣ) : F) = 0 := by
  obtain ⟨m, hm⟩ := hdiv
  obtain ⟨u, hu0, hu⟩ := Q.exists_ne_zero_ord_eq m
  refine ⟨Units.mk0 u hu0, ?_⟩
  rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    Q.ord_div_zpow f.ne_zero hu0, hu, hm, sub_self]

/-- The value of a constant on a divisor (all places rational). -/
theorem eval_algebraMap (hr : ∀ P : TauCeti.Place k F, P.degree = 1) (D : TauCeti.Divisor k F) (c : kˣ) :
    TauCeti.Divisor.eval D (Units.map (algebraMap k F : k →* F) c) = c ^ TauCeti.Divisor.degree D := by
  have hc (P : TauCeti.Place k F) :
      P.normResidueOrOne (Units.map (algebraMap k F : k →* F) c) = c := by
    refine Units.ext (normResidueOrOne_eq (hr P) (P.ord_algebraMap (c : k)) ?_)
    change P.valuation (algebraMap k F c - algebraMap k F c) < 1
    rw [sub_self, map_zero]
    exact zero_lt_one
  induction D using Finsupp.induction_linear with
  | zero => rw [TauCeti.Divisor.eval_zero, TauCeti.Divisor.degree_zero, zpow_zero]
  | add D E hD hE => rw [TauCeti.Divisor.eval_add, hD, hE, TauCeti.Divisor.degree_add, zpow_add]
  | single P n =>
    rw [TauCeti.Divisor.eval_single, hc, TauCeti.Divisor.degree_single, hr, Nat.cast_one, mul_one]

/-! ### Semilinear transport -/

section Transport

variable (σ : k ≃+* k) (τ : F ≃+* F) (h : ∀ c, τ (algebraMap k F c) = algebraMap k F (σ c))

/-- Transport of divisors along a semilinear automorphism. -/
def transport : TauCeti.Divisor k F ≃+ TauCeti.Divisor k F :=
  Finsupp.domCongr (TauCeti.Place.equivOfRingEquiv σ τ h)

/-- The coefficient of a transported divisor is read at the inverse image place. -/
theorem coeff_transport (D : TauCeti.Divisor k F) (R : TauCeti.Place k F) :
    (transport σ τ h D).coeff R = D.coeff ((TauCeti.Place.equivOfRingEquiv σ τ h).symm R) := rfl

/-- Transport preserves the coefficient at the corresponding place. -/
theorem coeff_transport_equiv (D : TauCeti.Divisor k F) (P : TauCeti.Place k F) :
    (transport σ τ h D).coeff (TauCeti.Place.equivOfRingEquiv σ τ h P) = D.coeff P := by
  rw [coeff_transport, Equiv.symm_apply_apply]

/-- Transport sends a single place to its image with unchanged multiplicity. -/
theorem transport_single (P : TauCeti.Place k F) (n : ℤ) :
    transport σ τ h (Finsupp.single P n) =
      Finsupp.single (TauCeti.Place.equivOfRingEquiv σ τ h P) n :=
  Finsupp.equivMapDomain_single (TauCeti.Place.equivOfRingEquiv σ τ h) P n

/-- Semilinear transport preserves the degree of a divisor. -/
theorem degree_transport (D : TauCeti.Divisor k F) :
    TauCeti.Divisor.degree (transport σ τ h D) = TauCeti.Divisor.degree D := by
  induction D using Finsupp.induction_linear with
  | zero => rw [map_zero]
  | add D E hD hE => rw [map_add, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_add, hD, hE]
  | single P n =>
    rw [transport_single, TauCeti.Divisor.degree_single, TauCeti.Divisor.degree_single,
      TauCeti.Place.degree_equivOfRingEquiv]

/-- The divisor of a transformed function is the transform of its divisor. -/
theorem transport_principal (hF : TauCeti.IsFunctionField k F) (z : Fˣ) :
    transport σ τ h (TauCeti.Divisor.principal hF z) =
      TauCeti.Divisor.principal hF (Units.map (τ : F →* F) z) := by
  refine WeilDivisor.ext fun Q ↦ ?_
  obtain ⟨P, rfl⟩ := (TauCeti.Place.equivOfRingEquiv σ τ h).surjective Q
  have hz : ((Units.map (τ : F →* F) z : Fˣ) : F) = τ z := rfl
  rw [coeff_transport_equiv, TauCeti.Divisor.coeff_principal, TauCeti.Divisor.coeff_principal, hz,
    TauCeti.Place.ord_equivOfRingEquiv, τ.symm_apply_apply]

/-- At a rational place the residue factor transforms with the constants. -/
theorem normResidueOrOne_transport {P : TauCeti.Place k F} (hP : P.degree = 1) (f : Fˣ) :
    (TauCeti.Place.equivOfRingEquiv σ τ h P).normResidueOrOne (Units.map (τ : F →* F) f) =
      Units.map (σ : k →* k) (P.normResidueOrOne f) := by
  have hv : ((Units.map (τ : F →* F) f : Fˣ) : F) = τ f := rfl
  have hord : (TauCeti.Place.equivOfRingEquiv σ τ h P).ord ((Units.map (τ : F →* F) f : Fˣ) : F) =
      P.ord (f : F) := by
    rw [hv, TauCeti.Place.ord_equivOfRingEquiv, τ.symm_apply_apply]
  by_cases hf : P.ord (f : F) = 0
  · refine Units.ext (normResidueOrOne_eq
      ((TauCeti.Place.degree_equivOfRingEquiv σ τ h P).trans hP) (hord.trans hf) ?_)
    change (TauCeti.Place.equivOfRingEquiv σ τ h P).valuation
      (τ f - algebraMap k F (σ (P.normResidueOrOne f : k))) < 1
    rw [← h, ← map_sub, TauCeti.Place.valuation_equivOfRingEquiv, τ.symm_apply_apply]
    exact valuation_sub_normResidueOrOne_lt_one hP hf
  · rw [TauCeti.Place.normResidueOrOne_of_ord_ne_zero (hord.trans_ne hf),
      TauCeti.Place.normResidueOrOne_of_ord_ne_zero hf, map_one]

/-- `(τ f)(τ D) = σ (f(D))`. -/
theorem eval_transport (hr : ∀ P : TauCeti.Place k F, P.degree = 1) (D : TauCeti.Divisor k F) (f : Fˣ) :
    TauCeti.Divisor.eval (transport σ τ h D) (Units.map (τ : F →* F) f) =
      Units.map (σ : k →* k) (TauCeti.Divisor.eval D f) := by
  induction D using Finsupp.induction_linear with
  | zero => rw [map_zero, TauCeti.Divisor.eval_zero, TauCeti.Divisor.eval_zero, map_one]
  | add D E hD hE => rw [map_add, TauCeti.Divisor.eval_add, TauCeti.Divisor.eval_add, map_mul, hD, hE]
  | single P n =>
    rw [transport_single, TauCeti.Divisor.eval_single, TauCeti.Divisor.eval_single, map_zpow,
      normResidueOrOne_transport σ τ h (hr P)]

/-- Being a unit along a divisor is invariant under transport. -/
theorem isUnitAtSupport_transport {D : TauCeti.Divisor k F} {f : Fˣ}
    (hD : TauCeti.Divisor.IsUnitAtSupport D f) :
    TauCeti.Divisor.IsUnitAtSupport (transport σ τ h D) (Units.map (τ : F →* F) f) := by
  refine TauCeti.Divisor.isUnitAtSupport_iff.2 fun R hR ↦ ?_
  obtain ⟨P, rfl⟩ := (TauCeti.Place.equivOfRingEquiv σ τ h).surjective R
  rw [WeilDivisor.mem_support_iff, coeff_transport_equiv] at hR
  change (TauCeti.Place.equivOfRingEquiv σ τ h P).ord (τ f) = 0
  rw [TauCeti.Place.ord_equivOfRingEquiv, τ.symm_apply_apply]
  exact TauCeti.Divisor.isUnitAtSupport_iff.1 hD P (WeilDivisor.mem_support_iff.2 hR)

/-- A divisor whose multiple is the divisor of a fixed function is fixed. -/
theorem transport_eq_of_principal_eq_zsmul (hF : TauCeti.IsFunctionField k F) {n : ℤ} (hn : n ≠ 0)
    {f : Fˣ} {D : TauCeti.Divisor k F} (hf : TauCeti.Divisor.principal hF f = n • D) (hτf : τ f = f) :
    transport σ τ h D = D := by
  have hu : Units.map (τ : F →* F) f = f := Units.ext hτf
  have he : n • transport σ τ h D = n • D := by
    rw [← map_zsmul (transport σ τ h) n D, ← hf, transport_principal, hu]
  refine WeilDivisor.ext fun R ↦ ?_
  have hR := congrArg (fun E : TauCeti.Divisor k F ↦ E.coeff R) he
  simp only [WeilDivisor.coeff_zsmul] at hR
  exact mul_left_cancel₀ hn hR

end Transport

/-! ### The Kummer calculation -/

private theorem div_div_mul_aux {G : Type*} [CommGroup G] (a p q : G) :
    a / (a / p * q) = p / q := by
  rw [div_mul_eq_div_div, div_div_cancel]

private theorem admissible (hF : TauCeti.IsFunctionField k F) {n : ℤ} {f g : Fˣ} {B : TauCeti.Divisor k F}
    {P Q : TauCeti.Place k F}
    (hg : TauCeti.Divisor.principal hF g =
      n • B - (Finsupp.single P 1 : TauCeti.Divisor k F) + (Finsupp.single Q 1 : TauCeti.Divisor k F))
    (hB : TauCeti.Divisor.IsUnitAtSupport B f) (hP : P.ord (f : F) = 0) (hQ : Q.ord (f : F) = 0) :
    TauCeti.Divisor.IsUnitAtSupport (TauCeti.Divisor.principal hF g) f := by
  rw [hg]
  exact ((hB.zsmul n).sub (isUnitAtSupport_single hP 1)).add (isUnitAtSupport_single hQ 1)

/-- `f(B) / g(D)` is an `n`th root of `f(P) / f(Q)`. -/
theorem eval_div_eval_zpow [IsAlgClosed k] (hF : TauCeti.IsFunctionField k F)
    {n : ℤ} {f g : Fˣ} {D B : TauCeti.Divisor k F} {P Q : TauCeti.Place k F}
    (hf : TauCeti.Divisor.principal hF f = n • D)
    (hg : TauCeti.Divisor.principal hF g =
      n • B - (Finsupp.single P 1 : TauCeti.Divisor k F) + (Finsupp.single Q 1 : TauCeti.Divisor k F))
    (hB : TauCeti.Divisor.IsUnitAtSupport B f) (hP : P.ord (f : F) = 0) (hQ : Q.ord (f : F) = 0) :
    (TauCeti.Divisor.eval B f / TauCeti.Divisor.eval D g) ^ n = P.normResidueOrOne f / Q.normResidueOrOne f := by
  have hrec := WeilReciprocity.eval_principal_comm hF (f := g) (g := f)
    ((TauCeti.Divisor.isUnitAtSupport_iff_disjoint hF _ f).1 (admissible hF hg hB hP hQ))
  rw [hf, hg, TauCeti.Divisor.eval_add, TauCeti.Divisor.eval_sub, TauCeti.Divisor.eval_zsmul, TauCeti.Divisor.eval_zsmul,
    TauCeti.Divisor.eval_single, TauCeti.Divisor.eval_single, zpow_one, zpow_one] at hrec
  rw [div_zpow, ← hrec, div_div_mul_aux]

section Fixed

variable (σ : k ≃+* k) (τ : F ≃+* F) (h : ∀ c, τ (algebraMap k F c) = algebraMap k F (σ c))

/-- The root `f(B) / g(D)` is fixed if `f`, `P`, `Q` and the class of `B` are. -/
theorem eval_div_eval_fixed [IsAlgClosed k] (hF : TauCeti.IsFunctionField k F)
    {n : ℤ} (hn : n ≠ 0) {f g w : Fˣ} {D B : TauCeti.Divisor k F} {P Q : TauCeti.Place k F}
    (hf : TauCeti.Divisor.principal hF f = n • D)
    (hg : TauCeti.Divisor.principal hF g =
      n • B - (Finsupp.single P 1 : TauCeti.Divisor k F) + (Finsupp.single Q 1 : TauCeti.Divisor k F))
    (hB : TauCeti.Divisor.IsUnitAtSupport B f) (hP : P.ord (f : F) = 0) (hQ : Q.ord (f : F) = 0)
    (hτf : τ f = f) (hτP : TauCeti.Place.equivOfRingEquiv σ τ h P = P)
    (hτQ : TauCeti.Place.equivOfRingEquiv σ τ h Q = Q)
    (hw : TauCeti.Divisor.principal hF w = transport σ τ h B - B) :
    Units.map (σ : k →* k) (TauCeti.Divisor.eval B f / TauCeti.Divisor.eval D g) =
      TauCeti.Divisor.eval B f / TauCeti.Divisor.eval D g := by
  have hr (R : TauCeti.Place k F) : R.degree = 1 := R.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  have huf : Units.map (τ : F →* F) f = f := Units.ext hτf
  have htD := transport_eq_of_principal_eq_zsmul σ τ h hF hn hf hτf
  have htB : transport σ τ h B = B + TauCeti.Divisor.principal hF w := by rw [hw]; abel
  have hBf : TauCeti.Divisor.IsUnitAtSupport (transport σ τ h B) f := by
    have := isUnitAtSupport_transport σ τ h hB
    rwa [huf] at this
  have hwf : TauCeti.Divisor.IsUnitAtSupport (TauCeti.Divisor.principal hF w) f := by
    rw [hw]; exact hBf.sub hB
  have hdw := (TauCeti.Divisor.isUnitAtSupport_iff_disjoint hF _ f).1 hwf
  have hdg := (TauCeti.Divisor.isUnitAtSupport_iff_disjoint hF _ f).1 (admissible hF hg hB hP hQ)
  have hDw : TauCeti.Divisor.IsUnitAtSupport D w := isUnitAtSupport_of_zsmul hn (by
    rw [← hf]; exact (TauCeti.Divisor.isUnitAtSupport_iff_disjoint hF _ w).2 hdw.symm)
  have hDg : TauCeti.Divisor.IsUnitAtSupport D g := isUnitAtSupport_of_zsmul hn (by
    rw [← hf]; exact (TauCeti.Divisor.isUnitAtSupport_iff_disjoint hF _ g).2 hdg.symm)
  have hrw : TauCeti.Divisor.eval (TauCeti.Divisor.principal hF w) f = TauCeti.Divisor.eval D w ^ n := by
    rw [WeilReciprocity.eval_principal_comm hF (f := w) (g := f) hdw, hf, TauCeti.Divisor.eval_zsmul]
  have hτg : TauCeti.Divisor.principal hF (Units.map (τ : F →* F) g) =
      TauCeti.Divisor.principal hF (g * w ^ n) := by
    rw [← transport_principal σ τ h hF g, TauCeti.Divisor.principal_mul, TauCeti.Divisor.principal_zpow, hg, hw,
      map_add, map_sub, map_zsmul, transport_single, transport_single, hτP, hτQ, smul_sub]
    abel
  obtain ⟨c, hc⟩ := TauCeti.Divisor.exists_units_algebraMap_mul_of_principal_eq_of_isAlgClosed hF hτg
  have hcg : Units.map (τ : F →* F) g =
      Units.map (algebraMap k F : k →* F) c * (g * w ^ n) := Units.ext hc
  have hdeg : TauCeti.Divisor.degree D = 0 := by
    have hd := TauCeti.Divisor.degree_principal hF f
    rw [hf, TauCeti.Divisor.degree_zsmul] at hd
    exact (mul_eq_zero.1 hd).resolve_left hn
  have hcD : TauCeti.Divisor.IsUnitAtSupport D (Units.map (algebraMap k F : k →* F) c) :=
    TauCeti.Divisor.isUnitAtSupport_iff.2 fun R _ ↦ R.ord_algebraMap (c : k)
  have hEg : TauCeti.Divisor.eval D (Units.map (τ : F →* F) g) =
      TauCeti.Divisor.eval D g * TauCeti.Divisor.eval D w ^ n := by
    rw [hcg, TauCeti.Divisor.eval_mul hcD (hDg.mul (hDw.zpow n)), eval_algebraMap hr, hdeg, zpow_zero,
      one_mul, TauCeti.Divisor.eval_mul hDg (hDw.zpow n), TauCeti.Divisor.eval_zpow]
  have h1 : Units.map (σ : k →* k) (TauCeti.Divisor.eval B f) =
      TauCeti.Divisor.eval B f * TauCeti.Divisor.eval D w ^ n := by
    rw [← eval_transport σ τ h hr, huf, htB, TauCeti.Divisor.eval_add, hrw]
  have h2 : Units.map (σ : k →* k) (TauCeti.Divisor.eval D g) =
      TauCeti.Divisor.eval D g * TauCeti.Divisor.eval D w ^ n := by
    rw [← eval_transport σ τ h hr, htD, hEg]
  rw [map_div, h1, h2, mul_div_mul_right_eq_div]

/-- **A fixed `n`th root of `f(P) / f(Q)`**; no condition on the support of `B`. -/
theorem exists_fixed_zpow_root [IsAlgClosed k] (hF : TauCeti.IsFunctionField k F)
    {n : ℤ} (hn : n ≠ 0) {f g w : Fˣ} {D B : TauCeti.Divisor k F} {P Q : TauCeti.Place k F}
    (hf : TauCeti.Divisor.principal hF f = n • D)
    (hg : TauCeti.Divisor.principal hF g =
      n • B - (Finsupp.single P 1 : TauCeti.Divisor k F) + (Finsupp.single Q 1 : TauCeti.Divisor k F))
    (hP : P.ord (f : F) = 0) (hQ : Q.ord (f : F) = 0)
    (hτf : τ f = f) (hτP : TauCeti.Place.equivOfRingEquiv σ τ h P = P)
    (hτQ : TauCeti.Place.equivOfRingEquiv σ τ h Q = Q)
    (hw : TauCeti.Divisor.principal hF w = transport σ τ h B - B) :
    ∃ x : kˣ, x ^ n = P.normResidueOrOne f / Q.normResidueOrOne f ∧ σ x = x := by
  obtain ⟨B', hBB, hdis⟩ := TauCeti.Divisor.exists_linearlyEquivalent_disjoint_support hF B
    (TauCeti.Divisor.principal hF f).support
  obtain ⟨v, hv⟩ := (TauCeti.Divisor.linearlyEquivalent_iff hF).1 hBB
  have hB' : TauCeti.Divisor.IsUnitAtSupport B' f := (TauCeti.Divisor.isUnitAtSupport_iff_disjoint hF _ f).2 hdis
  have hBv : B' = B - TauCeti.Divisor.principal hF v := by rw [hv]; abel
  have hg' : TauCeti.Divisor.principal hF (g / v ^ n) =
      n • B' - (Finsupp.single P 1 : TauCeti.Divisor k F) + (Finsupp.single Q 1 : TauCeti.Divisor k F) := by
    rw [TauCeti.Divisor.principal_div, TauCeti.Divisor.principal_zpow, hg, hBv, smul_sub]
    abel
  have hw' : TauCeti.Divisor.principal hF (w * v / Units.map (τ : F →* F) v) =
      transport σ τ h B' - B' := by
    rw [TauCeti.Divisor.principal_div, TauCeti.Divisor.principal_mul, ← transport_principal σ τ h hF v, hw, hBv,
      map_sub]
    abel
  exact ⟨_, eval_div_eval_zpow hF hf hg' hB' hP hQ,
    congrArg Units.val (eval_div_eval_fixed σ τ h hF hn hf hg' hB' hP hQ hτf hτP hτQ hw')⟩

/-- **Every `n`th root of `f(P)` is fixed**, if `σ` fixes the `n`th roots of `f(Q)`. Here
`a = f(P)` and `d = f(Q)`; for the generic point `P`, `a` is `f` itself inside `k`. -/
theorem fixes_root_of_values [IsAlgClosed k] (hF : TauCeti.IsFunctionField k F)
    {n : ℕ} (hn : 0 < n) {f g w : Fˣ} {B : TauCeti.Divisor k F} {P Q : TauCeti.Place k F}
    (hdiv : ∀ R : TauCeti.Place k F, (n : ℤ) ∣ R.ord (f : F))
    (hg : TauCeti.Divisor.principal hF g =
      (n : ℤ) • B - (Finsupp.single P 1 : TauCeti.Divisor k F) + (Finsupp.single Q 1 : TauCeti.Divisor k F))
    {a d : k} (ha : a ≠ 0) (hd : d ≠ 0)
    (hPa : P.valuation ((f : F) - algebraMap k F a) < 1)
    (hQd : Q.valuation ((f : F) - algebraMap k F d) < 1)
    (hτf : τ f = f) (hτP : TauCeti.Place.equivOfRingEquiv σ τ h P = P)
    (hτQ : TauCeti.Place.equivOfRingEquiv σ τ h Q = Q)
    (hw : TauCeti.Divisor.principal hF w = transport σ τ h B - B)
    (hfix : ∀ y : k, y ^ n = d → σ y = y) (z : k) (hz : z ^ n = a) : σ z = z := by
  have hr (R : TauCeti.Place k F) : R.degree = 1 := R.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  have hP := ord_eq_zero_of_valuation_sub_lt_one ha hPa
  have hQ := ord_eq_zero_of_valuation_sub_lt_one hd hQd
  obtain ⟨D, hf⟩ := exists_principal_eq_zsmul hF hdiv
  obtain ⟨x, hx, hxσ⟩ := exists_fixed_zpow_root σ τ h hF (n := (n : ℤ))
    (by exact_mod_cast hn.ne') hf hg hP hQ hτf hτP hτQ hw
  have hx' := congrArg Units.val hx
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val,
    normResidueOrOne_eq (hr P) hP hPa, normResidueOrOne_eq (hr Q) hQ hQd] at hx'
  have hx0 : (x : k) ≠ 0 := x.ne_zero
  have hy : σ (z / x) = z / x := hfix _ (by
    rw [div_pow, hz, div_eq_iff (pow_ne_zero n hx0), hx', mul_comm, div_mul_cancel₀ a hd])
  rw [map_div₀, hxσ] at hy
  exact (div_left_inj' hx0).1 hy

end Fixed

/-- Removing an `n`th power of a fixed element does not change whether `n`th roots are fixed. -/
theorem fixes_root_of_div_pow (σ : k ≃+* k) {n : ℕ} {c u : k} (hu : u ≠ 0) (hσu : σ u = u)
    (H : ∀ y : k, y ^ n = c / u ^ n → σ y = y) (z : k) (hz : z ^ n = c) : σ z = z := by
  have hy := H (z / u) (by rw [div_pow, hz])
  rw [map_div₀, hσu] at hy
  exact (div_left_inj' hu).1 hy

/-! ### From the Abel map to the functions `g` and `w` -/

/-- Extend a map on places additively to divisors. -/
def abelSum {A : Type*} [AddCommGroup A] (α : TauCeti.Place k F → A) : TauCeti.Divisor k F →+ A :=
  Finsupp.liftAddHom fun R : TauCeti.Place k F ↦ zmultiplesHom A (α R)

/-- A divisor supported at one place gives that multiple of its Abel value. -/
theorem abelSum_single {A : Type*} [AddCommGroup A] (α : TauCeti.Place k F → A) (R : TauCeti.Place k F) (m : ℤ) :
    abelSum α (Finsupp.single R m) = m • α R :=
  (Finsupp.liftAddHom_apply_single _ _ _).trans (zmultiplesHom_apply _ _ _)

section Abel

variable (σ : k ≃+* k) (τ : F ≃+* F) (h : ∀ c, τ (algebraMap k F c) = algebraMap k F (σ c))

/-- An equivariant Abel map gives equivariant sums over divisors. -/
theorem abelSum_transport {A : Type*} [AddCommGroup A] (α : TauCeti.Place k F → A) (s : A →+ A)
    (hs : ∀ R, α (TauCeti.Place.equivOfRingEquiv σ τ h R) = s (α R)) (D : TauCeti.Divisor k F) :
    abelSum α (transport σ τ h D) = s (abelSum α D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => simp only [map_add, hD, hE]
  | single P n => rw [transport_single, abelSum_single, abelSum_single, hs, map_zsmul]

/-- **Abel test for a radical with divisible divisor.** `α` is an Abel map with
the divisor-class description `hker`, `hsurj`. If `n b = α P - α Q` and `s b = b`, then `σ` fixes
every `n`th root of `f(P)`. -/
theorem fixes_root_of_fixes_abel_division [IsAlgClosed k] (hF : TauCeti.IsFunctionField k F)
    {A : Type*} [AddCommGroup A] (α : TauCeti.Place k F → A) {P Q : TauCeti.Place k F}
    (hker : ∀ D : TauCeti.Divisor k F, TauCeti.Divisor.degree D = 0 → abelSum α D = 0 →
      ∃ z : Fˣ, TauCeti.Divisor.principal hF z = D)
    (hsurj : ∀ a : A, ∃ D : TauCeti.Divisor k F, TauCeti.Divisor.degree D = 0 ∧ abelSum α D = a)
    (s : A →+ A) (hs : ∀ R, α (TauCeti.Place.equivOfRingEquiv σ τ h R) = s (α R))
    {n : ℕ} (hn : 0 < n) {b : A} (hb : n • b = α P - α Q) (hsb : s b = b)
    {f : Fˣ} (hdiv : ∀ R : TauCeti.Place k F, (n : ℤ) ∣ R.ord (f : F))
    {a d : k} (ha : a ≠ 0) (hd : d ≠ 0)
    (hPa : P.valuation ((f : F) - algebraMap k F a) < 1)
    (hQd : Q.valuation ((f : F) - algebraMap k F d) < 1)
    (hτf : τ f = f) (hτP : TauCeti.Place.equivOfRingEquiv σ τ h P = P)
    (hτQ : TauCeti.Place.equivOfRingEquiv σ τ h Q = Q)
    (hfix : ∀ y : k, y ^ n = d → σ y = y) (z : k) (hz : z ^ n = a) : σ z = z := by
  have hr (R : TauCeti.Place k F) : R.degree = 1 := R.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  obtain ⟨B, hBdeg, hBb⟩ := hsurj b
  obtain ⟨g, hg⟩ := hker
    ((n : ℤ) • B - (Finsupp.single P 1 : TauCeti.Divisor k F) + (Finsupp.single Q 1 : TauCeti.Divisor k F))
    (by rw [TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_sub, TauCeti.Divisor.degree_zsmul, hBdeg,
          TauCeti.Divisor.degree_single, TauCeti.Divisor.degree_single, hr, hr]; norm_num)
    (by simp only [map_add, map_sub, map_nsmul, hBb, abelSum_single, one_zsmul,
          natCast_zsmul, hb]
        abel)
  obtain ⟨w, hw⟩ := hker (transport σ τ h B - B)
    (by rw [TauCeti.Divisor.degree_sub, degree_transport, sub_self])
    (by rw [map_sub, abelSum_transport σ τ h α s hs, hBb, hsb, sub_self])
  exact fixes_root_of_values σ τ h hF hn hdiv hg ha hd hPa hQd hτf hτP hτQ hw hfix z hz

end Abel

end

end SectionConjecture.AbelKummer

namespace SectionConjecture.AbelKummer

open TauCeti

variable {k0 k B L : Type*} [Field k0] [Field k] [Field B] [Field L]
  [Algebra k0 k] [Algebra k0 B] [Algebra k0 L] [Algebra k L] [IsScalarTower k0 k L]

/-- A nontrivial restriction of a place to a field embedding defines a place on the source.
Its normalized orders scale by the index of the restricted value group. -/
theorem exists_place_of_nontrivial_comap (i : B →ₐ[k0] L) (Q : TauCeti.Place k L)
    (hne : ∃ b : B, Q.ord (i b) ≠ 0) :
    ∃ (P : TauCeti.Place k0 B) (e : ℕ), 0 < e ∧ (∀ b : B, Q.ord (i b) = (e : ℤ) * P.ord b) ∧
      P.valuation.IsEquiv (Q.valuation.comap i.toRingHom) := by
  let v := Q.valuation.comap i.toRingHom
  obtain ⟨b, hb⟩ := hne
  have he : 0 < Valuation.ordIndex v := Valuation.ordIndex_pos v hb
  have : v.IsTrivialOn k0 := ⟨fun c hc ↦ by
    change Q.valuation (i (algebraMap k0 B c)) = 1
    rw [i.commutes, IsScalarTower.algebraMap_apply k0 k L]
    exact Q.isTrivialOn.eq_one _ ((map_ne_zero (algebraMap k0 k)).2 hc)⟩
  let P : TauCeti.Place k0 B :=
    ⟨v.normalization, Valuation.normalization_surjective v he.ne',
      Valuation.IsTrivialOn.normalization v⟩
  refine ⟨P, Valuation.ordIndex v, he, fun x ↦ ?_, Valuation.isEquiv_normalization v⟩
  change Valuation.ord v x = (Valuation.ordIndex v : ℤ) * Valuation.ord v.normalization x
  rw [mul_comm, Valuation.ord_normalization_mul_ordIndex]

/-- Divisibility of the order at every place of the source persists along a field embedding. -/
theorem dvd_ord_algHom_apply (i : B →ₐ[k0] L) (Q : TauCeti.Place k L) {c : Bˣ} {n : ℤ}
    (hc : ∀ P : TauCeti.Place k0 B, n ∣ P.ord (c : B)) : n ∣ Q.ord (i (c : B)) := by
  rcases eq_or_ne (Q.ord (i (c : B))) 0 with h | h
  · rw [h]
    exact dvd_zero n
  obtain ⟨P, e, -, hP, -⟩ := exists_place_of_nontrivial_comap i Q ⟨c, h⟩
  rw [hP]
  exact dvd_mul_of_dvd_right (hc P) (e : ℤ)

/-- At a place with nontrivial restriction, a function of divisible order becomes congruent to a
nonzero base constant after division by a power of a function from the source field. -/
theorem exists_valuation_sub_const_div_zpow_lt_one [IsAlgClosed k0]
    (hB : TauCeti.IsFunctionField k0 B) (i : B →ₐ[k0] L) (Q : TauCeti.Place k L)
    (hne : ∃ b : B, Q.ord (i b) ≠ 0) {c : Bˣ} {n : ℤ}
    (hc : ∀ P : TauCeti.Place k0 B, n ∣ P.ord (c : B)) :
    ∃ (u : Bˣ) (d : k0ˣ),
      Q.valuation (i ((c / u ^ n : Bˣ) : B) - algebraMap k0 L (d : k0)) < 1 := by
  obtain ⟨P, _, -, -, hP⟩ := exists_place_of_nontrivial_comap i Q hne
  obtain ⟨u, hf⟩ := exists_ord_div_zpow_eq_zero P (f := c) (hc P)
  let f := c / u ^ n
  change P.ord (f : B) = 0 at hf
  have hdeg := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hB
  obtain ⟨d, hd⟩ := P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hdeg (f : B)
    (P.mem_integers_iff_ord_nonneg.2 hf.ge)
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, map_zero, sub_zero, P.valuation_lt_one_iff_ord_pos f.ne_zero, hf] at hd
    exact lt_irrefl 0 hd
  refine ⟨u, Units.mk0 d hd0, ?_⟩
  change Q.valuation (i (f : B) - algebraMap k0 L d) < 1
  rw [← i.commutes, ← map_sub]
  exact hP.lt_one_iff_lt_one.mp hd

end SectionConjecture.AbelKummer

namespace SectionConjecture.AbelKummer

open TauCeti

/-- On extending the algebraically closed constants of a curve, let `P` be the
diagonal place and `Q` a point from the original curve. If an automorphism fixes a
division point of their Abel difference, it fixes the radical of every function
whose divisor is divisible by the same integer. This is the reciprocity step of
the division-cover argument of Lemma 9.3 (`lem:fibre`). -/
theorem fixes_root_of_generic_abel_division {k0 k B L : Type}
    [Field k0] [IsAlgClosed k0] [Field k] [IsAlgClosed k] [Field B] [Field L]
    [Algebra k0 k] [Algebra k0 B] [Algebra k0 L] [Algebra k L] [IsScalarTower k0 k L]
    (hB : TauCeti.IsFunctionField k0 B) (hL : TauCeti.IsFunctionField k L)
    (i : B →ₐ[k0] L) (j : B →ₐ[k0] k)
    (σ : k ≃+* k) (τ : L ≃+* L)
    (h : ∀ a, τ (algebraMap k L a) = algebraMap k L (σ a))
    (hτ : ∀ x, τ (i x) = i x) (hσ : ∀ x, σ (j x) = j x)
    {P Q : TauCeti.Place k L}
    (hP : ∀ x, P.valuation (i x - algebraMap k L (j x)) < 1)
    (hQ : ∃ x, Q.ord (i x) ≠ 0)
    (hτP : TauCeti.Place.equivOfRingEquiv σ τ h P = P)
    (hτQ : TauCeti.Place.equivOfRingEquiv σ τ h Q = Q)
    {A : Type*} [AddCommGroup A] (α : TauCeti.Place k L → A)
    (hker : ∀ D : TauCeti.Divisor k L, TauCeti.Divisor.degree D = 0 → abelSum α D = 0 →
      ∃ z : Lˣ, TauCeti.Divisor.principal hL z = D)
    (hsurj : ∀ a : A, ∃ D : TauCeti.Divisor k L, TauCeti.Divisor.degree D = 0 ∧ abelSum α D = a)
    (s : A →+ A) (hs : ∀ R, α (TauCeti.Place.equivOfRingEquiv σ τ h R) = s (α R))
    {n : ℕ} (hn : 0 < n) {b : A} (hb : n • b = α P - α Q) (hsb : s b = b)
    {c : Bˣ} (hc : ∀ R : TauCeti.Place k0 B, (n : ℤ) ∣ R.ord (c : B))
    (z : k) (hz : z ^ n = j c) : σ z = z := by
  obtain ⟨u, d, hd⟩ := exists_valuation_sub_const_div_zpow_lt_one hB i Q hQ hc
  let v : Bˣ := c / u ^ (n : ℤ)
  let f : Lˣ := Units.map (i : B →* L) v
  have hv (R : TauCeti.Place k0 B) : (n : ℤ) ∣ R.ord (v : B) := by
    rw [show (v : B) = (c : B) / (u : B) ^ (n : ℤ) by
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_div_eq_div_val],
      R.ord_div_zpow c.ne_zero u.ne_zero]
    exact dvd_sub (hc R) (dvd_mul_right _ _)
  have hdiv (R : TauCeti.Place k L) : (n : ℤ) ∣ R.ord (f : L) :=
    dvd_ord_algHom_apply i R hv
  have hd' : Q.valuation ((f : L) - algebraMap k L (algebraMap k0 k (d : k0))) < 1 := by
    rw [← IsScalarTower.algebraMap_apply]
    exact hd
  refine fixes_root_of_div_pow σ (u := j (u : B)) (by simp) (hσ _) ?_ z hz
  intro y hy
  have hy' : y ^ n = j (v : B) := by
    simpa only [v, zpow_natCast, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      map_div₀, map_pow] using hy
  refine fixes_root_of_fixes_abel_division σ τ h hL α hker hsurj s hs hn hb hsb
    (f := f) hdiv (by simp) (by simp)
    (hP v) hd' (hτ _) hτP hτQ ?_ y hy'
  intro x hx
  have hx' : IsIntegral k0 (x ^ n) := hx.symm ▸ isIntegral_algebraMap
  have hi : IsIntegral k0 x := IsIntegral.of_pow hn hx'
  have hmem : x ∈ Set.range (algebraMap k0 k) :=
    hi.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)
  obtain ⟨a, ha⟩ := hmem
  rw [← ha, ← j.commutes]
  exact hσ _

end SectionConjecture.AbelKummer
