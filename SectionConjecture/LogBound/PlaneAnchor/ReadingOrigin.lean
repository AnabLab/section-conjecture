import SectionConjecture.LogBound.PlaneAnchor.SpinUnique
import SectionConjecture.LogBound.PlaneAnchor.ChartPeriods
import SectionConjecture.LogBound.PlaneAnchor.FaceValues

/-!
# Evaluating any chosen reading at the node

Recover the coefficients from two sheets of the given integral. This
allows the split used to evaluate the reference periods to be chosen
independently of the simultaneous comparison with the moving pencil.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Reading

open Metric Topology

variable {S G J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
    {C : Chart S G} {p : S} {g : G} {u v c : ℂ}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    (R : Reading C p g B u v c) (hh : AnalyticAt ℂ C.h (p, g, 0)) (j : J)
    (D : Split (pulled (parameterEquiv (S × G × ℂ)) (p, g, 0) (C.density (B j))))
    (hu : ‖u‖ < D.r) (hv : ‖v‖ < D.r)

include hh hu hv in
/-- Evaluate both coefficients with a split of one's choice. -/
theorem origin :
    R.finitePart j (p, g, 0) = D.finitePart 0 u v 0 c ∧
    R.slope j (p, g, 0) = D.slope 0 0 := by
  let e := parameterEquiv (S × G × ℂ)
  let x := (p, g, (0 : ℂ))
  let k := fun y => e (y - x)
  have hk : AnalyticAt ℂ k x :=
    (e.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have a := (D.expansions hk (by simpa [k] using D.pos) hu hv
    (w := fun y => y.2.2) (analyticAt_snd.comp analyticAt_snd) rfl hh R.regular R.unit).1
  simp only [k, e, x, pulled_apply] at a
  simpa only [R.initial, sub_self, map_zero, zero_mul, mul_zero] using
    (R.crossing j).spin_unique a

include hh hu hv in
/-- The positive waist reads the actual residue with its orientation. -/
theorem waist_origin :
    R.slope j (p, g, 0) = spin * C.density (B j) ((p, g, 0), 0) := by
  rw [(R.origin hh j D hu hv).2, Split.slope,
    collar_residue D.eqn (show ‖(0 : Fin (Module.finrank ℂ (S × G × ℂ)) → ℂ)‖ < D.r by
      simpa using D.pos)]
  simp only [pulled, map_zero, add_zero]; rfl

include hh hu hv in
/-- A zero-residue column reads the signed primitive differences at the cuts. -/
theorem primitive_origin (h0 : C.density (B j) ((p, g, 0), 0) = 0)
    {U V : ℂ → ℂ} (cu : ContinuousOn U (ball 0 D.r)) (cv : ContinuousOn V (ball 0 D.r))
    (du : ∀ z, ‖z‖ < D.r → z ≠ 0 →
      HasDerivAt U (C.density (B j) ((p, g, 0), z, 0) / z) z)
    (dv : ∀ z, ‖z‖ < D.r → z ≠ 0 →
      HasDerivAt V (-C.density (B j) ((p, g, 0), 0, z) / z) z) :
    R.slope j (p, g, 0) = 0 ∧
    R.finitePart j (p, g, 0) = (U 0 - U u) + (V v - V 0) := by
  rw [R.waist_origin hh j D hu hv, h0, mul_zero, (R.origin hh j D hu hv).1]
  exact ⟨rfl, D.finitePart_endpoints (by simpa using D.pos) hu hv (by simp only [pulled, map_zero, add_zero]; exact h0)
    cu cv (by simpa [pulled] using du) (by simpa [pulled] using dv) c⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Reading
