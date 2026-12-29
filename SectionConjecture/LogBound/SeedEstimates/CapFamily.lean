import SectionConjecture.LogBound.SeedEstimates.CuspLine

/-!
# A continuous family of caps with prescribed logarithms

Trmark 194–212. Vary the passive coordinates while keeping the chosen
root order and following a continuous logarithm, including the winding, along the entire family.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CuspLine

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped unitInterval

variable {J : Hall} (C : Cage J) (hc : C.cusp) (d : ℕ+)
    {β : I → I → J.A →+* ℂ} {τ : I → ℂ}
    (hβ : ∀ t, Continuous (β t)) (clear : ∀ t, Clear C (β t) (τ t))

theorem cap_family (ct : Continuous τ)
    (cont : Continuous (fun p : I × I => β p.1 p.2)) :
    (rooted C hc d).Family (fun t => (cap C hc d (hβ t) (clear t)).ray) := by
  let : Nonempty (J.A →+* ℂ) := ⟨J.a.toRingHom⟩
  unfold cap
  apply Edge.RootDiagram.load_family
  change (edge C hc).Family (fun t => radial C hc (clear t))
  constructor
  · apply continuous_points.mpr
    apply (filled C hc).continuous_family
    · intro a
      exact (continuous_points.mp cont a).congr (fun p => (radial_base C hc (clear p.1) p.2 a).symm)
    · have ht : Continuous (fun p : I × I => (p.2 : ℝ) * Puiseux.q (τ p.1)) :=
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
          (Puiseux.continuous_q.comp (ct.comp continuous_fst))
      exact ht.congr (fun p => (radial_time C hc (clear p.1) p.2).symm)
  · refine (ct.comp continuous_fst).continuousOn.add
      (ContinuousOn.div_const (Complex.continuous_ofReal.comp_continuousOn
        (f := fun p : I × I => Real.log p.2) ?_) _)
    apply (continuous_subtype_val.comp continuous_snd).continuousOn.log
    intro p hp hz
    apply hp
    rw [radial_time]
    change (p.2 : ℝ) = 0 at hz
    rw [hz, Complex.ofReal_zero, zero_mul]

end SectionConjecture.LogBound.SeedEstimates.CuspLine
