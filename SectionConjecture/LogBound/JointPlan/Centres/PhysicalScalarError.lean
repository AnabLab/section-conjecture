import SectionConjecture.LogBound.JointPlan.Centres.DisplacedScalar
import SectionConjecture.LogBound.JointPlan.Centres.PhysicalLieError

/-!
# From physical columns to the centred correction

The extra constant, the time powers and the whole negative list
cancel exactly. The equation and point inputs use the shared polynomial
estimate, with the original arithmetic scale on the point monomials.
The independent copy contributes at most one further column error.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open PadicSchanuel Encoding EncodingParameters
open MarkedWires Equations.Jet MvPolynomial Filter Scales Coding
open scoped Alphabet

namespace FactorialColumns

variable (D : Band)

set_option maxHeartbeats 400000 in
theorem eventually_input_monomial_error (N R : ℕ) (hR : 0 < R) (τ : ℂˣ) :
    ∀ᶠ k : ℝ in atTop, ∀ {S : Shape} {h d : ℕ} {H : Ranks.Hodge h d R}
      {A : HodgeData S H} {arc : Bool} (b : Location A arc)
      (y z : A.outputVariables.α → ℂˣ) (u f : A.outputVariables.α) {E : ℝ},
      Nat.card A.outputVariables.α = N → 0 ≤ E → y u = z u → y f = z f →
      ‖(z u).val‖ ≤ 1 → (z f).val = ((code D true R R k).H : ℂ) →
      pointValues A z = b.point →
      (∀ j, ‖b.point j‖ ≤ Real.exp (k ^ (D.α + 10 * D.upper))) →
      (∀ j, ‖pointValues A y j - b.point j‖ ≤ Real.exp (-E)) →
      ∀ (i : Fin R) (m : A.jets.pointVariables.α →₀ ℕ), m.degree < R →
        JetBound (Real.exp (-E + k ^ (D.α + 10 * D.upper + D.τ₁)))
          (logTaylor i.val τ y (sharedPolynomial A u f (monomial m 1)) -
            logTaylor i.val τ z (sharedPolynomial A u f (monomial m 1))) := by
  filter_upwards [eventually_ge_atTop 1, eventually_shared_threshold D N R R τ,
    eventually_shared_loss D, eventually_factorial_point_bound D R hR] with k hk cut loss fac
  intro S h d H A arc b y z u f E card hE hu hf hu' hf' hp hz hd i m hm
  obtain ⟨hQ, hdeg, hB⟩ := cut A.outputVariables.α card
  refine (jetBound_shared_points (A := A) i τ y z u f hQ hB hE hu hf
    (hu'.trans (Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans hk) _))) ?_
    (by rw [hp]; exact hz) (by rw [hp]; exact hd) _
    (size_input_monomial m ((Nat.cast_le.mpr hm.le).trans hdeg))).mono
      (Real.exp_le_exp.mpr (by linarith only [loss]))
  rw [hf', Complex.norm_natCast]
  exact fac

end FactorialColumns

namespace WireSide

open FactorialColumns

private theorem jetBound_scaled {σ : Type} {n : ℕ} {x : Ambient.Space ℂ σ n}
    {η M : ℝ} {c : ℂ} (hc : ‖c‖ ≤ M) (hx : JetBound η x) :
    JetBound (M * η) (c • x) := by
  refine (jetBound_iff _).mpr fun m => ?_
  rw [map_smul, Pi.smul_apply, norm_smul]
  exact mul_le_mul hc ((jetBound_iff _).mp hx m) (norm_nonneg _) ((norm_nonneg _).trans hc)

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData (Restriction.systems W h d R I X O).shape H} {arc : Bool}
    (b : Location A arc) (i : Fin R) (τ : ℂˣ) (y z : A.outputVariables.α → ℂˣ)
    (u f : A.outputVariables.α)

local notation "L" => LongScalar (Restriction.systems W h d R I X O)

set_option maxHeartbeats 400000 in
theorem physicalColumn_error {η M : ℝ} (hη : 0 ≤ η)
    (hu : y u = z u) (hf : y f = z f)
    (ht : y (A.outputCoordinates (.inr ())) = z (A.outputCoordinates (.inr ())))
    (hp : pointValues A z = b.point) (hs : ∀ j, ‖b.inputScale j‖ ≤ M)
    (heq : ∀ j, JetBound η
      (normalizedJoint A i τ y u f (b.displacedEquation i j (pointValues A y)) -
        normalizedJoint A i τ z u f (b.equation i j)))
    (hm : ∀ m : A.jets.pointVariables.α →₀ ℕ, m.degree < R → JetBound η
      (logTaylor i.val τ y (sharedPolynomial A u f (monomial m 1)) -
        logTaylor i.val τ z (sharedPolynomial A u f (monomial m 1)))) (a : L) :
    JetBound (max 1 M * η)
      (normalizedJoint A i τ y u f (physicalColumn b i (pointValues A y) a) -
        normalizedJoint A i τ z u f (physicalColumn b i b.point a)) := by
  have stationary (x : Ambient.Joint A.jets.pointVariables.α i.val)
      (hx : x ∈ Ambient.time A.jets.pointVariables.α i.val) :
      JetBound (max 1 M * η)
        (normalizedJoint A i τ y u f x - normalizedJoint A i τ z u f x) := by
    rw [normalizedJoint_time A i τ y z u f hu hf ht x hx, sub_self]
    refine (jetBound_iff _).mpr fun m => ?_
    rw [map_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) hη
  rcases a with ((j | j) | ⟨⟩ | j | j | j) <;> simp only [physicalColumn]
  · exact stationary 0 (Submodule.zero_mem _)
  · rw [Location.displacedEquation_point]
    exact (heq j).mono (le_mul_of_one_le_left hη (le_max_left 1 M))
  · apply stationary
    refine Submodule.mem_prod.mpr ⟨Submodule.mem_span_singleton.mpr ⟨1, ?_⟩, trivial⟩
    simp [JetArc.constantColumn, JetArc.pointColumn]
  · cases hj : A.jets.inputColumns j with
    | inl m =>
      simp only [Location.displacedInput, hj, map_smul, ← smul_sub]
      apply jetBound_scaled ((hs j).trans (le_max_right 1 M))
      rw [← hp, normalizedJoint_polynomial, normalizedJoint_polynomial]
      exact hm m.val m.prop.2
    | inr q =>
      simp only [Location.displacedInput, hj]
      exact stationary _ (Submodule.smul_mem _ _ (TimeJet.inJoint_mem_time _ _ _))
  · apply stationary
    unfold Location.negative
    split
    · exact ((A.jets.arc i).arc.substitute (b.input i j)).property
    · exact Submodule.zero_mem _
  · exact stationary 0 (Submodule.zero_mem _)

set_option maxHeartbeats 400000 in
theorem centredScalarCorrection_displaced_le (Y Z : A.outputVariables.α → ℂ)
    {η ξ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (dx : ∀ a : L, JetBound η
      (normalizedJoint A i τ y u f (physicalColumn b i (pointValues A y) a) -
        normalizedJoint A i τ z u f (physicalColumn b i b.point a)))
    (dy : ∀ μ, JetBound ξ
      (logTaylor i.val τ y (sharedPolynomial A u f (liePolynomial A μ)) -
        ((torusAt b τ z Z u f).outputChange i).symm (copiedMultiplier (torusAt b τ z Z u f) i μ)))
    (a : L) (l : O.α) :
    ‖centredScalarCorrection (torusAt b τ y Y u f) (displacedScalarCorrection b i τ y Y u f)
        (Pi.single a 1) l -
      centredScalarCorrection (torusAt b τ z Z u f) (scalarCorrectionMap (torusAt b τ z Z u f) i)
        (Pi.single a 1) l‖ ≤ η + ξ := by
  let T := torusAt b τ y Y u f
  let v := scalarRecentre A (-T.endpoint) (-T.output) (Pi.single a 1)
  refine centredScalarCorrection_entry_of_jets (torusAt b τ z Z u f) T i
    (displacedScalarCorrection b i τ y Y u f) a
    ((T.ramp i).val * A.includeJet i (physicalJoint b i (pointValues A y) v))
    (displacedMultiplier b i τ y Y u f) hη hξ
    (displacedScalarCorrection_apply b i τ y Y u f v) ?_ ?_ l
  · unfold v
    rw [physicalJoint_recentred, physicalJoint_single, idealScalar_log]
    exact dx a
  · intro μ
    rw [displacedMultiplier_log]
    exact dy μ

set_option maxHeartbeats 400000 in
/-- The complete entry input to the aligned scalar frame comparison,
on either branch and at every truncation order. -/
theorem eventually_scalar_error (D : Band) (N d R : ℕ) (hR : 0 < R) (τ : ℂˣ) :
    ∀ᶠ k : ℝ in atTop, ∀ {W I X O : FI} {h : ℕ} {H : Ranks.Hodge h d R}
      {A : HodgeData (Restriction.systems W h d R I X O).shape H} {arc : Bool}
      (b : Location A arc) (y z : A.outputVariables.α → ℂˣ) (u f : A.outputVariables.α) {E M : ℝ},
      Nat.card A.outputVariables.α = N → A.jets.EquationSize (k ^ (D.τ₁ / 2)) →
      0 ≤ E → y u = z u → y f = z f →
      y (A.outputCoordinates (.inr ())) = z (A.outputCoordinates (.inr ())) →
      ‖(z u).val‖ ≤ 1 → (z f).val = ((code D true R R k).H : ℂ) →
      pointValues A z = b.point →
      (∀ j, ‖b.point j‖ ≤ Real.exp (k ^ (D.α + 10 * D.upper))) →
      (∀ j, ‖pointValues A y j - b.point j‖ ≤ Real.exp (-E)) →
      (∀ j, ‖b.inputScale j‖ ≤ M) →
      ∀ (i : Fin R) (Z Y : A.outputVariables.α → ℂ)
        (a : LongScalar (Restriction.systems W h d R I X O)) (l : O.α),
      ‖centredScalarCorrection (torusAt b τ y Y u f) (displacedScalarCorrection b i τ y Y u f)
          (Pi.single a 1) l -
        centredScalarCorrection (torusAt b τ z Z u f) (scalarCorrectionMap (torusAt b τ z Z u f) i)
          (Pi.single a 1) l‖ ≤ (max 1 M + 1) * Real.exp (-E + k ^ (D.α + 10 * D.upper + D.τ₁)) := by
  filter_upwards [eventually_column_errors D N d R hR τ,
    eventually_input_monomial_error D N R hR τ] with k cols points
  intro W I X O h H A arc b y z u f E M card eqs hE hu hf ht hu' hf' hp hz hd hs i Z Y a l
  obtain ⟨heq, hlie⟩ := cols b y z u f card eqs hE hu hf ht hu' hf' hp hz hd i Z
  have hm := points b y z u f card hE hu hf hu' hf' hp hz hd i
  rw [add_mul, one_mul]
  exact centredScalarCorrection_displaced_le b i τ y z u f Y Z
    (mul_nonneg (zero_le_one.trans (le_max_left 1 M)) (Real.exp_pos _).le) (Real.exp_pos _).le
    (physicalColumn_error b i τ y z u f (Real.exp_pos _).le hu hf ht hp hs heq hm) hlie a l

end WireSide
end SectionConjecture.LogBound.JointPlan.Centres
