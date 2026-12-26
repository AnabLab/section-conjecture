import SectionConjecture.LogBound.TorusCovariance.Port

/-!
# The additive complex frame in prescribed markings

In a scalar step the logarithms on all stationary coordinates agree.
They give a stationary choice of roots, so we can use the covariance
of `Route.port` to pass to unrelated endpoint markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel Polylogarithm FourierFrames
open TorusActions TorusCovariance

variable {s : Shape} {N : ℕ} [NeZero N] {i : s.Q}

/-- The endpoint with the specified logarithms. -/
def point (x : s.Q → ℂ) (j : s.Q) : ℂˣ := Units.mk0 (spin (x j)) (spin_ne _)

/-- Roots at the logarithmic lift used in the analytic calculation. -/
def marking (N : ℕ) [NeZero N] (x : s.Q → ℂ) : Endpoint N (point x) where
  ζ := Units.mk0 (spin (1 / N)) (spin_ne _)
  primitive := IsPrimitiveRoot.coe_units_iff.mp (spin_primitive N)
  r j := Units.mk0 (spin (x j / N)) (spin_ne _)
  power j := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact spin_div_pow _

/-- The analytic branch agrees with the distinguished small root on
every sheet. No continuity in the prescribed markings is required. -/
theorem actual_marking {v : AbsoluteValue ℂ ℝ} (hv : ∀ z, v z = ‖z‖)
    {c : s.Code} {x : s.Q → ℂ} (h : Small v c i (point x)) :
    actual v c i (marking N x) = analyticRoots c i N x := by
  have ha := settled v c i (marking N x) (Or.inl hv) h
  have hb := analyticRoots_ready (N := N) c i x hv
  ext j
  · rfl
  · exact (ha.branch j).unique (hb.branch j (ha.branch j).small)

/-- The stationary lift coming from a pair of logarithms. -/
def route (N : ℕ) [NeZero N] {x y : s.Q → ℂ}
    (off : ∀ j, j ≠ i → x j = y j) : Route N i (point x) (point y) where
  left := marking N x
  right := marking N y
  gen := rfl
  fixed j hj := by
    apply Units.ext
    change spin (x j / N) = spin (y j / N)
    rw [off j hj]

variable {m : Type} [Fintype m] [DecidableEq m] (p : GL s.Wire (ZMod N) →* Equiv.Perm m)
    {v : AbsoluteValue ℂ ℝ} {c : s.Code} {x y : s.Q → ℂ}

/-- Match the analytic gate to the auxiliary step. -/
theorem basic_route (D : ℕ) (hv : ∀ z, v z = ‖z‖)
    (hx : Small v c i (point x)) (hy : Small v c i (point y))
    (off : ∀ j, j ≠ i → x j = y j) :
    Route.basic p v c D (route N off) = torusTransport c i D p x y := by
  change rootTransport D p _ (actual _ _ _ (marking N x)) (actual _ _ _ (marking N y)) = _
  rw [actual_marking hv hx, actual_marking hv hy]
  rfl

/-- The two corrections are the actual changes of labels, including
the Tate factor for a change of generator. -/
theorem port_eq (D : ℕ) (hv : ∀ z, v z = ‖z‖)
    (hx : Small v c i (point x)) (hy : Small v c i (point y))
    (off : ∀ j, j ≠ i → x j = y j)
    (A : Route N i (point x) (point y)) (a : Endpoint N (point x)) (b : Endpoint N (point y)) :
    Route.port p v c D A a b =
      extra p D (marking N y) b * torusTransport c i D p x y *
        (extra p D (marking N x) a)⁻¹ := by
  rw [Route.independent p v c D (route N off) A a b (Or.inl hv) hx hy, Route.port,
    basic_route p D hv hx hy off]
  rfl

end

end SectionConjecture.LogBound.ScalarSteps
