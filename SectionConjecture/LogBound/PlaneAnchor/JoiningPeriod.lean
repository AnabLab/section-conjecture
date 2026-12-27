import SectionConjecture.LogBound.AbelianPanel.Reading
import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration

/-!
# The relative period in the joining-loop orientation

C2.16a, #2721 and doubt 6 of #3672. The first mark is P and the second
is Q. We read Q to P, so the incidence class −δ(1) reads as one. On the
curve the differential is used on the smooth open avoiding its poles.
The joining line remains in the endpoint correction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell SFT Geo
open SectionConjecture.LogBound.AbelianPanel.TwoMarks
open OAI.NumberTheory.Transcendence.Analytic

/-- Apply the relative comparison after pulling the chosen algebraic
column to the complex fibre. Only the difference of the two values of
the zero-form is prescribed, allowing shifts by a constant. -/
theorem joining_period [Geo.Comparison]
    {A : Type} [CommRing A] {s : A →+* ℂ}
    {X : SchFT ℂ} [Smooth X.π] {x : Option Unit → (SFT.base (Sp ℂ) ⟶ X)}
    {U V : Cell (SchFT A)} (f : V ⟶ U) (g : Along (cell x) V (Sp.map s))
    (p : Route x (Sp.pt (RingHom.id ℂ))) (w : U.HN 1)
    (ω : X.AlgForms.E 1) (b : (markObj (Sp ℂ) (Option Unit)).AlgForms.E (1-1))
    (cycle : PairFormCycle (i := 1) (markMap x) ω b)
    (rep : (cell x).fromN 1 (g.pullN 1 (pullN 1 f w)) =
      pullD 1 (toMarks x) (pairForm (markMap x) 1 ω b))
    (yP yQ jP jQ : ℂ)
    (hb : let value := fun i => (asForm (RingHom.id ℂ) b).value
            (markPt (Sp.pt (RingHom.id ℂ)) (Option Unit) i)
          value (some ()) - value none = yQ - yP + jQ - jP)
    (F : ℝ → X.pt (Sp.pt (RingHom.id ℂ)))
    (smooth : SmoothOn F (Set.Icc 0 1))
    (path : ∀ t : unitInterval, F t = p.symm t) :
    -reading f g p ℂ (U.periodN s 1 w) =
      (∫ t in (0 : ℝ)..1, Analytic.Ext.eval (fun _ : Fin 1 => (1 : ℝ))
        ((asForm (RingHom.id ℂ) ω).eval F t)) + (yQ - yP + jQ - jP) := by
  dsimp only at hb
  have rel := cycle.pull_asForm (RingHom.id ℂ)
  have eq := relRestrictSmooth_period_pairForm (RingHom.id ℂ) cycle
  -- Read the route from Q back to P, so that the correction is the value at Q minus at P.
  rw [reading_period f g p w _ rep, read_pull, ← Betti.relValue_symm,
    Betti.relValue_of_integral (asForm_closed (RingHom.id ℂ) cycle.1) rel eq p.symm smooth path,
    add_sub_assoc, hb]

end SectionConjecture.LogBound.PlaneAnchor.Relative
