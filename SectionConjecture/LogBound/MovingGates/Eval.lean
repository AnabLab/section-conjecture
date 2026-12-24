import SectionConjecture.LogBound.MovingGates.Route

/-!
# Evaluating the moving leaf gates

#1312: "The actual evaluation is identified." The gate of a route is built over any commutative
ring from the markings at its vertices (`gate`, `gate_map`). At a point `z` where all the
markings converge absolutely, the gate and its inverse converge absolutely, and their
evaluations are the gate and inverse gate of the evaluated markings `M.F.A →+* W`. This holds
over every complete normed field `W`: over `ℂ` at the archimedean place, and over `ℂ_[p]` at a
receiver. It is openai/math's `CompositeHeights.eval_step` pattern (codomain restriction to
`absoluteRing`, then the change of rings by `evalRingHom`), for the whole gate.

Composed with `gate_subst`, this gives the evaluation of the substituted gates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux
open MarkedCharts

variable {S : Bottom} {M : MarkedChart S} {L : Type} [Fintype L] [DecidableEq L]
  {W : Type} [NormedField W] {J : Type} [Fintype J]
  (σ : qbar →+* W) (z : J → W) (ρ : M.G → Equiv.Perm L) (D m : ℕ) {n : ℕ}
  (shear : Fin (n + 1) → Equiv.Perm L) {γ : Fin (n + 1) → (M.F.A →+* Puiseux J qbar)}
  (hγ : ∀ i f, Absolute σ z (γ i f))

/-- The scalars, as series converging absolutely at `z`. -/
def constAt : qbar →+* absoluteRing σ z :=
  HahnSeries.C.codRestrict (absoluteRing σ z) fun c => absolute_C c

include hγ

/-- The gate built over the series converging absolutely at `z`. -/
def gateAt : (Matrix (L × Bool × Fin D) (L × Bool × Fin D) (absoluteRing σ z))ˣ :=
  gate (constAt σ z) ρ D m shear fun i => (γ i).codRestrict (absoluteRing σ z) (hγ i)

theorem gateAt_val :
    (gateAt σ z ρ D m shear hγ).val.map (absoluteRing σ z).subtype =
      (gate HahnSeries.C ρ D m shear γ).val := by
  rw [gateAt, gate_map]
  rfl

theorem gateAt_inv_val :
    (gateAt σ z ρ D m shear hγ)⁻¹.val.map (absoluteRing σ z).subtype =
      (gate HahnSeries.C ρ D m shear γ)⁻¹.val := by
  rw [gateAt, gate_inv_map]
  rfl

/-- The gate converges absolutely wherever the markings do. -/
theorem absoluteM_gate : AbsoluteM σ z (gate HahnSeries.C ρ D m shear γ).val := by
  rw [← gateAt_val σ z ρ D m shear hγ]
  exact fun x y => ((gateAt σ z ρ D m shear hγ).val x y).2

/-- The inverse gate converges absolutely wherever the markings do. -/
theorem absoluteM_gate_inv : AbsoluteM σ z (gate HahnSeries.C ρ D m shear γ)⁻¹.val := by
  rw [← gateAt_inv_val σ z ρ D m shear hγ]
  exact fun x y => ((gateAt σ z ρ D m shear hγ)⁻¹.val x y).2

variable [CompleteSpace W]

/-- The markings evaluated at `z`. -/
def evalMarkings : Fin (n + 1) → (M.F.A →+* W) := fun i =>
  (evalRingHom σ z).comp ((γ i).codRestrict (absoluteRing σ z) (hγ i))

@[simp] theorem evalMarkings_apply (i : Fin (n + 1)) (f : M.F.A) :
    evalMarkings σ z hγ i f = eval σ z (γ i f) := rfl

omit [Fintype L] [DecidableEq L] hγ in
theorem evalRingHom_comp_constAt : (evalRingHom σ z).comp (constAt σ z) = σ :=
  RingHom.ext fun c => eval_C c

/-- **The evaluation of a moving leaf gate** is the gate of the evaluated markings. -/
theorem evalM_gate :
    evalM σ z (gate HahnSeries.C ρ D m shear γ).val =
      (gate σ ρ D m shear (evalMarkings σ z hγ)).val := by
  have h := gate_map (constAt σ z) ρ D m shear
    (fun i => (γ i).codRestrict (absoluteRing σ z) (hγ i)) (evalRingHom σ z)
  rw [evalRingHom_comp_constAt] at h
  rw [← gateAt_val σ z ρ D m shear hγ]
  exact h

/-- **The evaluation of the inverse gate** is the inverse gate of the evaluated markings. -/
theorem evalM_gate_inv :
    evalM σ z (gate HahnSeries.C ρ D m shear γ)⁻¹.val =
      (gate σ ρ D m shear (evalMarkings σ z hγ))⁻¹.val := by
  have h := gate_inv_map (constAt σ z) ρ D m shear
    (fun i => (γ i).codRestrict (absoluteRing σ z) (hγ i)) (evalRingHom σ z)
  rw [evalRingHom_comp_constAt] at h
  rw [← gateAt_inv_val σ z ρ D m shear hγ]
  exact h

end

end SectionConjecture.LogBound.MovingGates
