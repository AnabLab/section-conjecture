import SectionConjecture.LogBound.MovingGates.DigitAlphabet
import Mathlib.Topology.Algebra.UniformRing

/-!
# Extension of a compatible embedding to the local ring

Proof-ArcField §2. Use the same dense subring to prescribe the
values at every compatible embedding. Uniform continuity on it
suffices and the image stays in the closed unit ball.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Digit

noncomputable section

open Topology UniformSpace

variable {D K L : Type} [CommRing D] [NormedField K] [NormedField L] [CompleteSpace L]
  (σ : D →+* K) (τ : D →+* L)

/-- Extend by uniform continuity from the dense image of the integers. -/
theorem extend (hi : Function.Injective σ)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : D, ‖σ x‖ < δ → ‖τ x‖ < ε)
    (hb : ∀ x : D, ‖τ x‖ ≤ 1) :
    ∃ ρ : localRing σ →+* L, Continuous ρ ∧
      (∀ x, ρ (includeLocal σ x) = τ x) ∧ ∀ x, ‖ρ x‖ ≤ 1 := by
  let i : σ.range →+* localRing σ := Subring.inclusion σ.range.le_topologicalClosure
  have hui : IsUniformInducing i := (show Isometry i from fun _ _ => rfl).isUniformInducing
  have hd : DenseRange i :=
    (denseRange_inclusion_iff (s := (σ.range : Set K)) subset_closure).mpr subset_rfl
  let e := RingEquiv.ofBijective σ.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), σ.rangeRestrict_surjective⟩
  let f := τ.comp e.symm.toRingHom
  have hf : UniformContinuous f := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hu ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    change dist (σ x) (σ y) < δ → dist (τ (e.symm (e x))) (τ (e.symm (e y))) < ε
    rw [e.symm_apply_apply, e.symm_apply_apply, dist_eq_norm_sub, dist_eq_norm_sub,
      ← map_sub, ← map_sub]
    exact h _
  let ρ := IsDenseInducing.extendRingHom hui hd hf
  have hc : Continuous ρ := (uniformContinuous_uniformly_extend hui hd hf).continuous
  have he (x : D) : ρ (i (e x)) = τ x := by
    change (hui.isDenseInducing hd).extend f (i (e x)) = _
    rw [IsDenseInducing.extend_eq _ hf.continuous]
    exact congrArg τ (e.symm_apply_apply x)
  refine ⟨ρ, hc, he, fun x => ?_⟩
  refine hd.induction_on x (isClosed_le hc.norm continuous_const) ?_
  intro y
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [he]
  exact hb _

end
end SectionConjecture.LogBound.MovingGates.Radial.Digit
