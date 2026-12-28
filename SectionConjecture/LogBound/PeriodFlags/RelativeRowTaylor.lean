import SectionConjecture.LogBound.PeriodFlags.RowPartials
import SectionConjecture.LogBound.JointPlan.Centres.LogExtension
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# The relative row equation in the two ordinary polynomial frames

Retain the Lie and torus variables until the coefficients are extracted.
The Lie coefficient acquires its sign from w ↦ −w. Only the torus
constant term enters the discrepancy, after normalizing by the Tate period.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open Equations.Jet JointPlan.Centres MvPolynomial Matrix

variable {h d R : ℕ}

/-- Truncation to the displacement algebra, as a complex algebra map. -/
def logJetHom (i : Fin R) :
    MvPowerSeries (Fin h) ℂ →ₐ[ℂ] Ambient.Space ℂ (Fin h) (i.val + 1) where
  toRingHom := (MvPowerSeries.truncTotalAlgHom (Fin h) ℂ (i.val + 1)).toRingHom
  commutes' c := by
    change logJet i (algebraMap ℂ (MvPowerSeries (Fin h) ℂ) c) = _
    rw [logJet, Algebra.algebraMap_eq_smul_one, map_smul,
      MvPowerSeries.truncTotal_one (Nat.succ_ne_zero i.val), map_smul, map_one,
      Algebra.algebraMap_eq_smul_one]

private theorem coeff_reflection {T : Type} [CommRing T] (q : MvPolynomial (Fin h) T)
    (m : Fin h →₀ ℕ) :
    (aeval (fun j : Fin h => (-X j : MvPolynomial (Fin h) T)) q).coeff m =
      (-1 : T) ^ m.degree * q.coeff m := by
  have mono (n : Fin h →₀ ℕ) (a : T) :
      aeval (fun j : Fin h => (-X j : MvPolynomial (Fin h) T)) (monomial n a) =
        monomial n ((-1 : T) ^ n.degree * a) := by
    have neg (j : Fin h) : (-X j : MvPolynomial (Fin h) T) = -1 * X j := by simp
    rw [aeval_monomial, algebraMap_eq, monomial_eq, map_mul, map_pow, map_neg, map_one]
    simp only [Finsupp.prod, Finsupp.degree_apply, neg, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ac_rfl
  conv_lhs => rw [q.as_sum, map_sum]
  simp only [coeff_sum, mono, coeff_monomial, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i hm
    have hz : q.coeff m = 0 := notMem_support_iff.mp hm
    exact (mul_eq_zero_of_right _ hz).symm

/-- Ordinary coefficients of the two substitutions on a horizontal column.
Both logarithms include their chosen constant terms. U is unnormalized. -/
def relativeColumn (M : Matrix (Fin h) (Fin h) ℂ) (τ : ℂˣ)
    (Z U : Fin h → MvPowerSeries (Fin h) ℂ) (P : Request h d → ℂ)
    (D : Coeff h d R → ℂ) : Ix h d R → MvPowerSeries (Fin h) ℂ :=
  Sum.elim
    (fun μ => (aeval (fun j => ∑ l, M j l • (C (Z l) + X l)) (polynomial P)).coeff
      (Finsupp.equivFunOnFinite.symm μ.exp))
    (fun p => (aeval (fun j => τ⁻¹.val • (C (U j) + X j)) (Extension.row D p.1)).coeff
      (Finsupp.equivFunOnFinite.symm p.2.exp))

set_option maxHeartbeats 400000 in
/-- Truncate the coefficients and reflect the Lie variables. This
calculation does not depend on the presentation of the jet algebra. -/
private theorem map_reflected {T : Type} [CommRing T] [Algebra ℂ T]
    (J : MvPowerSeries (Fin h) ℂ →ₐ[ℂ] T)
    (M : Matrix (Fin h) (Fin h) ℂ) (Z : Fin h → MvPowerSeries (Fin h) ℂ)
    (z : Fin h → T) (hZ : ∀ l, J (Z l) = z l) (p : MvPolynomial (Fin h) ℂ)
    (m : Fin h →₀ ℕ) :
    J ((-1) ^ m.degree *
      (aeval (fun j => ∑ l, M j l • (C (Z l) + X l)) p).coeff m) =
      (aeval (fun j => ∑ l, M j l • (C (z l) - X l)) p).coeff m := by
  let F : MvPolynomial (Fin h) (MvPowerSeries (Fin h) ℂ) →ₐ[ℂ] MvPolynomial (Fin h) T :=
    ((aeval (fun j : Fin h => (-X j : MvPolynomial (Fin h) T))).restrictScalars ℂ).comp
      (mapAlgHom J)
  have hC (l : Fin h) : F (C (Z l)) = C (z l) := by
    change aeval (fun j : Fin h => (-X j : MvPolynomial (Fin h) T))
      (MvPolynomial.map J.toRingHom (C (Z l))) = _
    rw [map_C, aeval_C, algebraMap_eq]
    exact congrArg C (hZ l)
  have hX (l : Fin h) : F (X l) = -X l := by
    change aeval (fun j : Fin h => (-X j : MvPolynomial (Fin h) T))
      (MvPolynomial.map J.toRingHom (X l)) = _
    rw [map_X, aeval_X]
  let q := aeval (fun j => ∑ l, M j l • (C (Z l) + X l)) p
  have he : F q = aeval (fun j => ∑ l, M j l • (C (z l) - X l)) p := by
    unfold q
    rw [comp_aeval_apply]
    simp only [map_sum, map_smul, map_add, hC, hX, sub_eq_add_neg]
  rw [← he]
  change J ((-1) ^ m.degree * q.coeff m) =
    (aeval (fun j : Fin h => (-X j : MvPolynomial (Fin h) T))
      (MvPolynomial.map J.toRingHom q)).coeff m
  rw [map_mul, map_pow, map_neg, map_one, coeff_reflection]
  exact congrArg ((-1 : T) ^ m.degree * ·) (MvPolynomial.coeff_map J.toRingHom q m).symm

variable {S : MarkedWires.Shape} {H : Ranks.Hodge h d R}
  {A : HodgeData S H} {arc : Bool} {b : Location A arc}
  (E : Extension b) (i : Fin R) (τ : ℂˣ) (Z U : Fin h → MvPowerSeries (Fin h) ℂ)
  (P : Request h d → ℂ) (D : Coeff h d R → ℂ)

set_option maxHeartbeats 400000 in
private theorem lie_entry (hZ : ∀ j, logJet i (Z j) = b.log i j) (μ : Request h d) :
    logJet i ((-1) ^ μ.degree * relativeColumn b.inversePeriods τ Z U P D (.inl μ)) =
      ((b.relative i).rows (polynomial P)).coeff (Finsupp.equivFunOnFinite.symm μ.exp) := by
  let m := Finsupp.equivFunOnFinite.symm μ.exp
  have hd : m.degree = μ.degree := by simp [m, Finsupp.degree_eq_sum, Request.degree]
  rw [← hd]
  exact map_reflected (logJetHom i) b.inversePeriods Z (b.log i) hZ (polynomial P) m

set_option maxHeartbeats 400000 in
private theorem torus_entry
    (hU : ∀ j, logJet i (τ⁻¹.val • U j) = E.inputChange i (Ambient.coord (i.val + 1) E.endpoint j))
    (μ : Request h d) :
    logJet i (relativeColumn b.inversePeriods τ Z U P D (.inr (μ, default))) =
      E.inputChange i (Ambient.taylor (i.val + 1) E.endpoint (Extension.row D μ)) := by
  let B := MvPowerSeries (Fin h) ℂ
  let ε : MvPolynomial (Fin h) B →ₐ[ℂ] B :=
    { toRingHom := constantCoeff
      commutes' := fun c => constantCoeff_C (Fin h) (algebraMap ℂ B c) }
  have hε (p : MvPolynomial (Fin h) B) : p.coeff 0 = ε p := rfl
  have hC (j : Fin h) : ε (C (U j)) = U j := constantCoeff_C _ _
  have hX (j : Fin h) : ε (X j) = 0 := constantCoeff_X _ _
  have h0 : Finsupp.equivFunOnFinite.symm (default : Request h (R - 1)).exp = 0 :=
    Finsupp.equivFunOnFinite_symm_coe (0 : Fin h →₀ ℕ)
  let J := logJetHom (h := h) i
  change J ((aeval (fun j => τ⁻¹.val • (C (U j) + X j)) (Extension.row D μ)).coeff
    (Finsupp.equivFunOnFinite.symm (default : Request h (R - 1)).exp)) = _
  rw [h0, hε, comp_aeval_apply]
  simp only [map_smul, map_add, hC, hX, add_zero]
  rw [comp_aeval_apply, Ambient.taylor]
  change _ = (E.inputChange i).toAlgHom
    (aeval (Ambient.coord (i.val + 1) E.endpoint) (Extension.row D μ))
  rw [comp_aeval_apply]
  exact congrArg (fun u : Fin h → Ambient.Space ℂ (Fin h) (i.val + 1) =>
    aeval u (Extension.row D μ)) (funext hU)

/-- At a sampled location it suffices to compare the individual logarithm jets
and the images of the endpoint generators. The coefficient rows then agree
at order i exactly when the scalar discrepancies vanish at that order. -/
theorem matchesRows_iff_logJet
    (hZ : ∀ j, logJet i (Z j) = b.log i j)
    (hU : ∀ j, logJet i (τ⁻¹.val • U j) = E.inputChange i (Ambient.coord (i.val + 1) E.endpoint j)) :
    E.matchesRows i P D ↔ ∀ μ : Request h d,
      logJet i (rowDifference (relativeColumn b.inversePeriods τ Z U P D) μ) = 0 := by
  unfold Extension.matchesRows
  refine forall_congr' fun μ => ?_
  rw [rowDifference, show ∀ f g : MvPowerSeries (Fin h) ℂ,
    logJet i (f - g) = logJet i f - logJet i g from fun f g => map_sub (logJetHom i) f g,
    sub_eq_zero, torus_entry E i τ Z U P D hU μ, lie_entry i τ Z U P D hZ μ]

/-- The raw logarithm on the torus chart with normalized central value L. -/
def rawTorusLog (τ y : ℂˣ) (L : ℂ) (j : Fin h) : MvPowerSeries (Fin h) ℂ :=
  PowerSeries.subst (y⁻¹.val • MvPowerSeries.X j) (PowerSeries.log ℂ) +
    τ.val • algebraMap ℂ _ L

set_option maxHeartbeats 400000 in
/-- The actual logarithmic input change on the endpoint generators.
Only the powers below the jet order survive substitution. -/
theorem logJet_ofTorus (b : Location A arc) (y : A.outputVariables.α → ℂˣ)
    (L : A.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ A.outputVariables.α (i.val + 1))ˣ)
    (j : Fin h) :
    let E := Extension.ofTorus b τ y L u
    logJet i (τ⁻¹.val • rawTorusLog τ (y (A.endpointSlot j)) (L (A.endpointSlot j)) j) =
      E.inputChange i (Ambient.coord (i.val + 1) E.endpoint j) := by
  let J := logJetHom (h := h) i
  let a := (y (A.endpointSlot j))⁻¹.val
  let x := a • (MvPowerSeries.X j : MvPowerSeries (Fin h) ℂ)
  have hx : PowerSeries.HasSubst x := .of_constantCoeff_zero (by simp [x])
  have hX : J (MvPowerSeries.X j) = Ambient.delta ℂ (Fin h) (i.val + 1) j := by
    have e := (MvPowerSeries.truncTotalAlgHom (Fin h) ℂ (i.val + 1)).commutes (X j)
    rw [MvPowerSeries.algebraMap_apply', MvPolynomial.coe_X, MvPowerSeries.map_X] at e
    exact e
  have hj : J x = a • Ambient.delta ℂ (Fin h) (i.val + 1) j := by
    unfold x
    rw [map_smul, hX]
  let F := J.comp (PowerSeries.substAlgHom (R := ℂ) hx)
  have hn : F PowerSeries.X ^ (i.val + 1) = 0 := by
    rw [show F PowerSeries.X = J x from congrArg J (PowerSeries.substAlgHom_X (R := ℂ) hx),
      hj, smul_pow, Coding.JetUnit.nil, smul_zero]
  have hs : J (PowerSeries.subst x (PowerSeries.log ℂ)) = jetLog i.val (J x) := by
    have hd : PowerSeries.X ^ (i.val + 1) ∣ PowerSeries.log ℂ -
        (PowerSeries.trunc (i.val + 1) (PowerSeries.log ℂ) : PowerSeries ℂ) := by
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro n hn
      rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hn, sub_self]
    obtain ⟨q, hq⟩ := hd
    have e := congrArg F hq
    rw [map_sub, map_mul, map_pow, hn, zero_mul, sub_eq_zero] at e
    rw [← PowerSeries.coe_substAlgHom hx]
    change F (PowerSeries.log ℂ) = _
    rw [e, jetLog, Polynomial.aeval_algHom_apply]
    exact congrArg J (PowerSeries.substAlgHom_coe (R := ℂ) hx _)
  change J (τ⁻¹.val • (PowerSeries.subst x (PowerSeries.log ℂ) +
    τ.val • algebraMap ℂ _ (L (A.endpointSlot j)))) =
      logChange i.val τ (fun k => some (y (A.endpointSlot k)))
        (Ambient.coord (i.val + 1) (L ∘ A.endpointSlot) j)
  rw [map_smul, map_add, hs, hj, map_smul, J.commutes, smul_add, smul_smul,
    Units.inv_mul, one_smul, Ambient.coord, map_add, logChange_delta, AlgEquiv.commutes]
  rfl

end SectionConjecture.LogBound.PeriodFlags
