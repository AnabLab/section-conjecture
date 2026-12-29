import SectionConjecture.LogBound.PlaneAnchor.LocalIntegrals

/-! # Uniqueness of the finite part and slope at a point of the face -/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Expansion

open Filter Topology Node

variable {S G : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {p : S} {g : G}
    {F : S × G × ℂ → ℂ → ℝ → ℂ} {U B U' B' : S × G × ℂ → ℂ}

/-- Two consecutive sheets determine both coefficients off the face.
At the face itself use continuity along the time coordinate. -/
theorem spin_unique
    (h : Expansion (p, g, 0) (fun y => y.2.2) F U B)
    (h' : Expansion (p, g, 0) (fun y => y.2.2) F U' B') :
    U (p, g, 0) = U' (p, g, 0) ∧ B (p, g, 0) = B' (p, g, 0) := by
  let y := fun w : ℂ => (p, g, w)
  have cy : ContinuousAt y 0 := by unfold y; fun_prop
  have hy : Tendsto y (𝓝[≠] (0 : ℂ)) (𝓝 (p, g, (0 : ℂ))) :=
    cy.tendsto.mono_left nhdsWithin_le_nhds
  have eq : ∀ᶠ w in 𝓝[≠] (0 : ℂ), U (y w) = U' (y w) ∧ B (y w) = B' (y w) := by
    filter_upwards [hy.eventually h.formula, hy.eventually h'.formula, self_mem_nhdsWithin]
      with w hw hw' hn
    have sheet (τ : ℂ) (ht : Complex.exp (spin * τ) = w) :
        U (y w) + τ * B (y w) = U' (y w) + τ * B' (y w) :=
      (hw τ ht).2.symm.trans (hw' τ ht).2
    have hs : spin ≠ 0 := mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    let τ := Complex.log w / spin
    have ht : Complex.exp (spin * τ) = w := by
      rw [show spin * τ = Complex.log w from mul_div_cancel₀ _ hs]
      exact Complex.exp_log (show w ≠ 0 from hn)
    have ht' : Complex.exp (spin * (τ + 1)) = w := by
      rw [mul_add, mul_one, Complex.exp_add, ht, spin, Complex.exp_two_pi_mul_I, mul_one]
    have a := sheet τ ht
    have b := sheet (τ + 1) ht'
    simp only [add_mul, one_mul, ← add_assoc] at b
    rw [a] at b
    have hb := add_left_cancel b
    rw [hb] at a
    exact ⟨add_right_cancel a, hb⟩
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (h.regular.continuousAt.tendsto.comp hy)
      (h'.regular.continuousAt.tendsto.comp hy) (eq.mono fun _ e => e.1),
    tendsto_nhds_unique_of_eventuallyEq (h.slope.continuousAt.tendsto.comp hy)
      (h'.slope.continuousAt.tendsto.comp hy) (eq.mono fun _ e => e.2)⟩

end SectionConjecture.LogBound.PlaneAnchor.Expansion
