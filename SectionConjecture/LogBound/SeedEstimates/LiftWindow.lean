import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Continuous evaluations on one principal open

For M3 only values on the chosen compact window matter. Use any point
of that window to define the evaluations outside it.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

theorem lift_window {R P : Type} [CommRing R] [TopologicalSpace P] (φ : P → R →+* ℂ)
    (x : R) {W : Set P} (hw : W.Nonempty)
    (hc : ∀ a, ContinuousOn (fun p => φ p a) W) (hx : ∀ p ∈ W, φ p x ≠ 0) :
    ∃ ψ : P → Localization.Away x →+* ℂ,
      (∀ p ∈ W, (ψ p).comp (algebraMap R (Localization.Away x)) = φ p) ∧
      ∀ a, ContinuousOn (fun p => ψ p a) W := by
  classical
  obtain ⟨p₀,h₀⟩ := hw
  let u (p : P) (hp : p ∈ W) : Localization.Away x →+* ℂ :=
    IsLocalization.Away.lift x (isUnit_iff_ne_zero.mpr (hx p hp))
  let ψ (p : P) := if hp : p ∈ W then u p hp else u p₀ h₀
  have hv (p : P) (hp : p ∈ W) (a : R) :
      ψ p (algebraMap R (Localization.Away x) a) = φ p a := by
    rw [show ψ p = u p hp by simp [ψ, hp]]
    exact IsLocalization.Away.lift_eq _ _ _
  refine ⟨ψ, fun p hp => RingHom.ext (hv p hp), fun y => ?_⟩
  obtain ⟨n,a,h⟩ := IsLocalization.Away.surj x y
  refine ((hc a).div ((hc x).pow n) (fun p hp => pow_ne_zero n (hx p hp))).congr ?_
  intro p hp
  change ψ p y = φ p a / φ p x ^ n
  rw [eq_div_iff (pow_ne_zero _ (hx p hp)), ← hv p hp x, ← hv p hp a, ← map_pow, ← map_mul, h]

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
