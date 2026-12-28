import SectionConjecture.LogBound.PlaneAnchor.PlaneBlock
import SectionConjecture.LogBound.PlaneAnchor.StripScaled
import SectionConjecture.LogBound.PlaneAnchor.HomBound
import SectionConjecture.LogBound.CurveAnchor.Mild

/-!
# Growth of the Hom from Legendre to the plane family

At a point on the face the supplied logarithm is asymptotic to the same
parameter for both factors. Their periods and inverses grow at most linearly,
so exponent two works for the Hom and its inverse on every approach.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients LegendreFamily
open Filter
open scoped unitInterval Topology Matrix.Norms.Elementwise

variable {S : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

/-- It suffices to have one marked strip at each point of the face, with
location matching for every sheet near that point. -/
theorem mild {b : CurveInduction S} {D : Coeff b.star.U.H n} {R : Coeff (line E).H Ix}
    (f : Pass b.star.U.H (line E).H) (hd : D.Good) (hr : R.Good)
    {V : Panel 2 b.star.U.H n} (dP : D.P = V.P) (overlap : MarkedStrip.ConstantChanges V)
    {L : Panel 2 (line E).H Ix} (rP : R.P = L.P) (F : CurveAnchor.Legendre.Frame L)
    (coord_eq : ∀ a, coord (f.lift a) = b.star.U.H.eval a (b.star.loc.ψ b.t))
    (strips : ∀ x : b.Y.Pt, x b.t = 0 →
      ∃ T : MarkedStrip V x (fun y => y b.t), ∀ᶠ y in 𝓝 x, ∀ s z,
        b.star.loc.pt (b.star.U.H.loc s) = y → Puiseux.q z = y b.t →
        b.star.U.H.loc s = b.star.U.H.loc (T.mark y z)) :
    Mild b D (R.pull f) := by
  intro p hp z hz x lim rat
  refine ⟨2, ?_⟩
  by_cases hx : x b.t = 0
  case neg => exact LegendreTest.interior p z (hd.tensor (hr.pull f).dual) hp lim hx
  obtain ⟨T, hT⟩ := strips x hx
  let y (i : I) := b.star.loc.pt (b.star.U.H.loc (p i))
  have cy : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt y i := by
    have c : ContinuousOn y (Set.Ioi 0) :=
      (b.star.loc.pt.continuous.comp b.star.U.H.loc.continuous).comp_continuousOn hp
    exact eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp c)
  have cw : Continuous (fun u : b.Y.Pt => u b.t) := Sol.continuous_apply b.t
  have q0 : Tendsto (fun i => Puiseux.q (z i)) (𝓝[>] 0) (𝓝 0) := by
    have h := (rat hx).mul ((cw.tendsto x).comp lim)
    rw [hx, mul_zero] at h
    exact h.congr fun i => div_mul_cancel₀ _
      ((b.star.inlet.unit.map (b.star.U.H.eval (p i))).ne_zero)
  have high := CurveAnchor.high_of_q q0
  have cp : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt (fun j => (V.P (p j)).val) i := by
    rw [← dP]
    exact eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp
      ((Units.continuous_val.comp hd.cont).comp_continuousOn hp))
  obtain ⟨a, a'⟩ := T.scaled overlap p y z lim cy hz high (rat hx)
    (cy.mono fun _ h => cw.continuousAt.comp h)
    ((lim.eventually hT).mono fun i hi t ht => hi (p i) t rfl ht) cp
  have leg : Tendsto (fun i => coord (f.lift (p i)) / Puiseux.q (z i)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [coord_eq, inv_div, inv_one] using (rat hx).inv₀ one_ne_zero
  obtain ⟨d, d'⟩ := LegendreTest.along F (f.lift ∘ p)
    (f.lift.continuous.comp_continuousOn hp) z hz high one_ne_zero leg
  simp only [block, Coeff.tensor_P, Coeff.dual_P, Coeff.pull_P, dP, rP]
  exact ⟨hom_bound high a d', hom_bound high a' d⟩

end SectionConjecture.LogBound.PlaneAnchor
