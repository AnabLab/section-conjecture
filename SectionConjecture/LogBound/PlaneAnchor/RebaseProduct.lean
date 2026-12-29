import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.AffineLoops

/-!
# Realizing two rebased monodromies by one loop

This file proves C2.10 of the curve construction plan on issue #2721, as stated in issue #3143.
It pairs the rebased loops, applies `Arena.loop_section`, and projects the resulting homotopy.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Routes

open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

/-- The two monodromies can be realized on the same final open.
The two independent loops can be based outside that open. -/
theorem rebase_product {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] (A : Arena (X × Y))
    (g : C(W, X × Y)) (r : X × Y → W)
    (h : ∀ᶠ z in A.near, ContinuousAt r z ∧ g (r z) = z)
    (b : W) (hb : r A.x = b)
    {x : X} {y : Y} (a : Path (g b).1 x) (d : Path (g b).2 y)
    (p : Path x x) (q : Path y y) :
    ∃ v : Path b b,
      (v.map (continuous_fst.comp g.continuous)).Homotopic
        ((a.trans p).trans a.symm) ∧
      (v.map (continuous_snd.comp g.continuous)).Homotopic
        ((d.trans q).trans d.symm) := by
  let s : Path (g b) (g b) :=
    ((a.trans p).trans a.symm).prod ((d.trans q).trans d.symm)
  obtain ⟨v, hv⟩ := A.loop_section g r h b hb s
  have hfst : s.map continuous_fst = (a.trans p).trans a.symm := by
    ext t
    rfl
  have hsnd : s.map continuous_snd = (d.trans q).trans d.symm := by
    ext t
    rfl
  refine ⟨v, ?_, ?_⟩
  · simpa only [Path.map_map, hfst] using
      hv.map (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X))
  · simpa only [Path.map_map, hsnd] using
      hv.map (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y))

end SectionConjecture.LogBound.PlaneAnchor.Routes
