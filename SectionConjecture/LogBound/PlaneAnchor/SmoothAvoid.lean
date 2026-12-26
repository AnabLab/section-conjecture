import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
import OAI.NumberTheory.Transcendence.Geo.An.Set
import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Point.LocalFamily

/-!
# Smooth loops avoiding a finite divisor

This file proves C2 step 4 of the plan on issue #2721: a based loop on a smooth
projective complex curve has a smooth representative avoiding a finite deleted divisor.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Analytic

/-- A based loop on the complete curve has a smooth representative in the
punctured curve, with the same base point and homotopy on the complete curve. -/
theorem smooth_avoid (C : SchFT ℂ) [Smooth C.π] [IsProjective C.π]
    (hd : ∀ x, C.π.rdim x = 1) (U : C.X.Opens)
    (hf : Set.Finite {x : C.pt (Sp.pt (RingHom.id ℂ)) | x.val.support ∉ U})
    (x : (C.openSub U).pt (Sp.pt (RingHom.id ℂ)))
    (p : Path ((C.openImm U).pt x) ((C.openImm U).pt x)) :
    ∃ (q : Path x x) (g : ℝ → (C.openSub U).pt (Sp.pt (RingHom.id ℂ))),
      SmoothOn g (Set.Icc 0 1) ∧ (∀ t : unitInterval, g t = q t) ∧
        p.Homotopic (q.map ((C.openImm U).an (Sp.pt (RingHom.id ℂ))).continuous) := by
  let f := (C.openImm U).an (Sp.pt (RingHom.id ℂ))
  have hrange : (Set.range f)ᶜ =
      {z : C.pt (Sp.pt (RingHom.id ℂ)) | z.val.support ∉ U} := by
    ext z
    exact not_congr (SFT.mem_range_openImm U z)
  have hdim (z : C.pt (Sp.pt (RingHom.id ℂ))) : 0 < cdim z := by
    rw [C.π.cdim_an, hd]
    exact zero_lt_one
  have hsurj := (paths_removal hdim f
    ((C.openImm U).isOpenEmbedding_an (Sp.pt (RingHom.id ℂ))).isEmbedding.isInducing
    (by rw [hrange]; exact hf.countable)).2.2 x x
  obtain ⟨γ, hγ⟩ := hsurj (Path.Homotopic.Quotient.mk p)
  obtain ⟨q, hq, hs⟩ := Curves.exists_sits_path γ
  refine ⟨q, q.extend, fun {_} _ ↦ hs.smooth _, fun t ↦ q.extend_apply t.property, ?_⟩
  apply Path.Homotopic.Quotient.eq.mp
  change Path.Homotopic.Quotient.mk p = (Path.Homotopic.Quotient.mk q).map f
  rw [hq]
  exact hγ.symm

end SectionConjecture.LogBound.PlaneAnchor
