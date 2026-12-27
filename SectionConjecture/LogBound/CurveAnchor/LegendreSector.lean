import SectionConjecture.LogBound.CurveAnchor.Comparison
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreLogSolution
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix

/-!
# Legendre sector with the prescribed residue

At the cusp zero the Euler coefficient is regular with value
`-num 0`. Retain this value when putting the equation in logarithmic
form, to compute the de Rham projection of the Hom.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open Matrix Filter
open scoped Topology Matrix.Norms.Operator

local notation "τ" => (2 * Real.pi * Complex.I : ℂ)

private def euler (x : ℂ) : Sq := (x ^ 2 - 1)⁻¹ • num x

private lemma euler_zero : euler 0 = -num 0 := by simp [euler]

private lemma euler_reg : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ euler z := by
  have h : ∀ᶠ z in 𝓝 (0:ℂ), z ^ 2 - 1 ≠ 0 :=
    (continuousAt_id.pow 2 |>.sub continuousAt_const).eventually
      (isOpen_ne.mem_nhds (by simp : (0:ℂ)^2 - 1 ≠ 0))
  filter_upwards [h] with z hz
  have a : DifferentiableAt ℂ (fun x : ℂ => x ^ 2 - 1) z := by fun_prop
  exact (a.inv hz).smul (num_diff z)

private lemma euler_step {z : ℂ} (hz : z ≠ 0) :
    (z * τ) • ode z = τ • euler z := by
  rw [ode, euler, smul_smul, smul_smul, mul_inv, ← mul_assoc, mul_comm z,
    mul_assoc τ z, mul_inv_cancel₀ hz, mul_one]

private lemma residue_sq : (-num 0) * (-num 0) = 0 := by
  rw [neg_mul_neg, num_sq (by simp [den])]

private theorem normal_form (P : ℂ → GL Ix ℂ) (h : Equation q P) :
    ∃ (C : GL Ix ℂ) (G : ℂ → Sq), Tendsto G high (𝓝 C.val) ∧
      (∀ z, G (z+1) = G z) ∧
      ∀ᶠ z in high, (P z).val =
        (1 + z • (C.val * (τ • -num 0) * C⁻¹.val)) * G z := by
  let l (z : ℂ) := τ * z
  have der z : HasDerivAt l τ z := by simpa using (hasDerivAt_id' z).const_mul τ
  have disk : q = fun z => Complex.exp (l z) := funext q_eq_exp
  have small := tendsto_q.mono_right nhdsWithin_le_nhds
  have hn : euler 0 ^ 2 = 0 := by rw [euler_zero, sq, residue_sq]
  obtain ⟨C, G, u, g0, hg, hp⟩ := exists_log_form (P := fun z => (P z).val)
    (ℓ := l) (d := fun _ => τ) (L := high) euler_reg (.of_nilpotent ⟨2, hn⟩)
    (fun s hs => by
      obtain ⟨U,hu,ho,hc,hsub⟩ := high_open (p := fun z => z ∈ s) hs
      exact ⟨U, hu, ho, isConnected_iff_connectedSpace.mpr inferInstance, hsub⟩)
    (disk ▸ small) (by
      filter_upwards [h] with z hz
      refine ⟨der z, (P z).isUnit, ?_⟩
      have dq : HasDerivAt q (q z * τ) z := by rw [disk]; exact (der z).cexp
      have d := hz.2 _ dq
      rw [euler_step (q_ne _), disk] at d
      exact d)
  refine ⟨u.unit, fun z => C * G (q z), ?_, fun z => congrArg (fun w => C * G w) (q_step z), ?_⟩
  · have hg' := hg.self_of_nhds.1.continuousAt.tendsto.comp small
    simpa [Function.comp_def, g0] using (tendsto_const_nhds (x := C)).mul hg'
  filter_upwards [hp] with z h
  have hexp : NormedSpace.exp (l z • euler 0) = 1 + z • τ • -num 0 := by
    rw [Grid.exp_of_pow_zero ℂ (show (l z • euler 0)^2 = 0 by rw [smul_pow, hn, smul_zero])]
    simp [Finset.sum_range_succ, l, euler_zero, smul_smul, mul_comm z]
  rw [h, hexp, ← congrFun disk z]
  change C * _ * _ = (1 + z • (C * _ * u.unit⁻¹.val)) * (C * _)
  rw [← Matrix.mul_assoc (1 + _)]
  congr 1
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc _ u.unit⁻¹.val,
    show u.unit⁻¹.val * C = 1 from Units.inv_mul u.unit, Matrix.mul_one]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Panel 2 (line E).H Ix}

/-- Use any supplied high lift, retaining the residue in the de Rham
basis and the exact shift by one on the regular factor. -/
theorem sector (h : IsLegendre V) (a : ℂ → (line E).H.Mark)
    (ha : ∀ᶠ z in high, ContinuousAt a z)
    (hq : ∀ᶠ z in high, coord (a z) = Puiseux.q z) :
    ∃ A : LogSector V, A.mark = a ∧
      A.N = A.C.val * (τ • -num 0) * A.C⁻¹.val ∧
      ∀ z, A.reg (z+1) = A.reg z := by
  have he : (coord ∘ a) =ᶠ[high] q := by
    filter_upwards [hq] with z hz using hz.trans (q_eq_exp z).symm
  have eq : Equation q (V.P ∘ a) := by
    filter_upwards [h.equation ha, high_nhds he] with z hz e
    exact ⟨e.self_of_nhds ▸ hz.1, fun v d => by
      have t := hz.2 v (d.congr_of_eventuallyEq e)
      rwa [e.self_of_nhds] at t⟩
  obtain ⟨C,G,hg,step,p⟩ := normal_form _ eq
  refine ⟨⟨a, ha, C.val * (τ • -num 0) * C⁻¹.val, ?_, G, C, hg, p⟩, rfl, rfl, step⟩
  rw [← sq, Units.conj_pow, smul_pow, sq (-num 0), residue_sq, smul_zero, mul_zero, zero_mul]


/-- One positive turn of the chosen logarithm has Betti matrix
`1 + N`. This identifies its sign in the supplied sector marking. -/
theorem positive_turn (A : LogSector V)
    (hq : ∀ᶠ z in high, coord (A.mark z) = Puiseux.q z)
    (step : ∀ z, A.reg (z+1) = A.reg z) :
    ∀ᶠ z in high, ∃ e, (V.shift (A.mark z) (A.mark (z+1)) e).val.map
      (algebraMap ℚ ℂ) = 1 + A.N := by
  filter_upwards [A.period, high_step.eventually A.period, hq, high_step.eventually hq]
    with z p p' h h'
  have e := loc_of_eq (h.trans ((Puiseux.q_add_one z).symm.trans h'.symm))
  refine ⟨e, ?_⟩
  apply (V.P (A.mark z)).mul_left_inj.mp
  have v := congrArg Units.val (V.P_eq _ _ e)
  change _ = (V.shift _ _ e).val.map (algebraMap ℚ ℂ) * _ at v
  change (V.P (A.mark (z+1))).val = _ at p'
  rw [← v, p', step, p, ← Matrix.mul_assoc]
  congr 1
  rw [add_smul, one_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.add_mul, Matrix.one_mul, A.square, add_zero, add_comm (z • A.N), add_assoc]

end SectionConjecture.LogBound.CurveAnchor.Legendre
