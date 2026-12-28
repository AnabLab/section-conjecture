import SectionConjecture.LogBound.TorusSamples.ArcInput
import SectionConjecture.LogBound.TorusExpansion.SampleTime

/-!
# The two powered clocks and the common ramp of a chosen shutter

Keep the time root of the marking at the ordinary endpoint and use
the time axis of the mesh at the analytic endpoint. The same phased
ramp power goes into both installed tuples. The marking may be over a
larger field than the input pair.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSamples

open OAI.NumberTheory.Transcendence Arith Groups VolumeComparison Puiseux
open PadicSchanuel Encoding EncodingParameters
open ShutterRoots.Marking (archSlot)
attribute [local instance] FixedField.number

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {K : IntermediateField ℚ k} {I : Finset (PadicAlgCl p)} {R : ℕ} {V : FI}
  (Q : ArcInput V K I R) {F : Type} [Field F]

theorem ArcInput.basis_nonzero : Q.pair.β ≠ 0 := by
  intro h
  have one := Q.pair.unit ((localPlace Q.ground.ξ).cHom.comp Q.ground.φ)
  rw [h, map_zero, norm_zero] at one
  exact zero_ne_one one

/-- Apply the ground identity from the chosen reference pair. It may
be read on the transported arc, or with the inverse automorphism on
the ordinary centre as in the two ordered projections. -/
theorem ArcInput.reference_restrictions (g : qbar ≃ₐ[ℚ] qbar) (φ : k →+* qbar)
    (hg : ∀ x : Q.ground.F, g (Q.ground.φ x) = φ x.val) (ω : qbar →+* ℂ) :
    (ω.comp g.toRingEquiv.toRingHom).comp Q.ground.φ =
        (ω.comp φ).comp Q.ground.F.val.toRingHom ∧
    ω.comp Q.ground.φ = (ω.comp (g.symm.toRingEquiv.toRingHom.comp φ)).comp
      Q.ground.F.val.toRingHom := by
  refine ⟨RingHom.ext fun x => congrArg ω (hg x), RingHom.ext fun x => ?_⟩
  exact congrArg ω ((g.symm_apply_apply (Q.ground.φ x)).symm.trans (congrArg g.symm (hg x)))

/-- The agreement on the transported arc also covers the stationary
letters, even when their roots have enlarged the marking field. -/
theorem ArcInput.shutter_restrict (ι : Q.ground.F →+* F) (φ : F →+* qbar)
    (χ : qbar →+* qbar) (hφ : φ.comp ι = χ.comp Q.ground.φ)
    (ω : qbar →+* ℂ) (ν : k →+* ℂ)
    (agree : (ω.comp χ).comp Q.ground.φ = ν.comp Q.ground.F.val.toRingHom) :
    (ω.comp φ).comp ι = ν.comp Q.ground.F.val.toRingHom := by
  change ω.comp (φ.comp ι) = _
  rw [hφ]
  exact agree

variable {J : Type} (e : J → ℕ+) (W : J → ℝ) (ξ : J → Circle)

/-- The root used in the ordinary ramp, with its angle unchanged. -/
def meshRoot (a : J) (j : ℕ) : ℂˣ :=
  archSlot (tint e W ξ) a
    (norm_pos_iff.mp ((rad_pos e W a).trans_eq (norm_tint e W ξ a).symm)) j

theorem meshRoot_power (a : J) {j N : ℕ} (hj : N * j = (e a : ℕ)) :
    (meshRoot e W ξ a j ^ N).val = tint e W ξ a ^ (e a : ℕ) := by
  rw [Units.val_pow_eq_pow_val]
  change (tint e W ξ a ^ j) ^ N = _
  rw [← pow_mul, Nat.mul_comm j N, hj]

variable [CharZero F] {N D : ℕ} [NeZero N] {g : EncodingParameters}

set_option maxHeartbeats 400000 in
/-- At ν use the given extension σ on the shutter field, without
choosing a new phase or a new embedding for either endpoint. -/
theorem ArcInput.installed_roots (ν : k →+* ℂ) (ι : Q.ground.F →+* F)
    (U : ShutterRoots.Marking N D g (ι Q.pair.β) (ι Q.rule.t)) (σ : F →+* ℂ)
    (agree : σ.comp ι = ν.comp Q.ground.F.val.toRingHom)
    (r t : J) {j m : ℕ} (hr : N * j = (e r : ℕ)) (ht : N * m = (e t : ℕ))
    {κ s : ℝ} (hk : 0 ≤ κ) (depth : W r = κ ^ s)
    {time : ℂ} (read : time = tint e W ξ t ^ (e t : ℕ)) :
    let τ := (ν.comp Q.ground.F.val.toRingHom).toRatAlgHom
    let u := meshRoot e W ξ r j
    let ta := meshRoot e W ξ t m
    ‖(u ^ N).val‖ = Real.exp (-(κ ^ s)) ∧ ‖(u ^ N).val‖ ≤ 1 ∧
    (ta ^ N).val = time ∧
    ∃ tb : ℂˣ, σ U.time = tb.val ∧ (tb ^ N).val = τ Q.rule.t ∧
      ∀ (X : V.α → ℂˣ) (w : ℂˣ),
      let y := U.values (V := V) ((map_ne_zero ι).mpr Q.basis_nonzero) σ X u w
      (y (.inl (.inr ()))).val = τ Q.pair.β ∧ y (.inr 2) = u ^ N ∧
        (y (.inr 0)).val = (w ^ N).val ∧ (y (.inr 5)).val = (g.H : ℂ) := by
  intro τ u ta
  have norm : ‖(u ^ N).val‖ = Real.exp (-(κ ^ s)) := by
    unfold u
    rw [meshRoot_power e W ξ r hr, TorusExpansion.norm_tint_time, depth]
  have clock : σ U.time ^ N = τ Q.rule.t := by
    rw [← map_pow, U.clock]
    exact DFunLike.congr_fun agree Q.rule.t
  have nz : σ U.time ≠ 0 := by
    intro eq
    have ne : τ Q.rule.t ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr Q.rule.ne
    exact ne (clock.symm.trans (by rw [eq, zero_pow (NeZero.ne N)]))
  refine ⟨norm, norm.le.trans (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg hk _))), (meshRoot_power e W ξ t ht).trans read.symm,
    Units.mk0 (σ U.time) nz, rfl, ?_, ?_⟩
  · rw [Units.val_pow_eq_pow_val]
    exact clock
  · intro X w y
    have hβ := (map_ne_zero ι).mpr Q.basis_nonzero
    exact ⟨(U.basis (V := V) hβ σ X u w).trans (DFunLike.congr_fun agree Q.pair.β),
      rfl, rfl, (U.base (V := V) hβ σ X u w).factorial⟩

end SectionConjecture.LogBound.TorusSamples
