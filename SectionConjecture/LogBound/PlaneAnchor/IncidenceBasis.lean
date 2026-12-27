import SectionConjecture.LogBound.PlaneAnchor.AdaptedCollapse
import SectionConjecture.LogBound.PlaneAnchor.CollapseTower
import SectionConjecture.LogBound.PlaneAnchor.LabelledIncidence

/-!
# Transport the integral columns of the pinch to the contracted cone

C2.16a, #2721 and doubt 6 of #3672. The component and graph columns on
the central fibre are ordered by the actual pinch. The marked class over
the integers is chosen before any change of coefficients.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence Cell Betti
open SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops

/-- Place the basis from the topological collapse on the contracted model,
using the same integral classes at every finite level. -/
theorem incidence_basis {S : Scheme.{0}} {Z : SFT S} {W X : Cell (SFT S)}
    {G B Y : Type} [TopologicalSpace Y] [Fintype G] [Fintype B]
    (s : S.pt ℂ) {f : C(Y, Z.pt s)} {b : Basis (G ⊕ B ⊕ G) ℚ (cohom ℚ Y 1)}
    (d : Descent f b) (u : W ⟶ X) (v : W ⟶ single Z)
    (hu : Function.Bijective (pullB s ℤ 1 u)) (hu' : Function.Bijective (pullB s ℚ 1 u))
    (hv : Function.Bijective (pullB s ℚ 1 v)) :
    ∃ (a : B ⊕ G → X.HB s ℤ 1) (e : Basis (B ⊕ G) ℚ (X.HB s ℚ 1)),
      (∀ i, X.castB s 1 ℤ ℚ (a i) = e i) ∧
      (∀ i, pullB s ℚ 1 u (e i) = pullB s ℚ 1 v ((singleB s ℚ 1 Z).symm (d.c i))) ∧
      (∀ i, pullB s ℤ 1 u (a i) = pullB s ℤ 1 v ((singleB s ℤ 1 Z).symm (d.a i))) ∧
      ∀ (R : Type) [CommRing R] i,
        pullB s R 1 u (X.castB s 1 ℤ R (a i)) =
          pullB s R 1 v ((singleB s R 1 Z).symm (extendH ℤ R (Z.pt s) 1 (d.a i))) ∧
        pullH R f 1 (extendH ℤ R (Z.pt s) 1 (d.a i)) =
          extendH ℤ R Y 1 (d.d (.inr i)) := by
  -- The rational pullbacks are isomorphisms: carry `d.c` to the contracted cone.
  let Pu := LinearEquiv.ofBijective (pullB s ℚ 1 u) hu'
  let Pv := LinearEquiv.ofBijective (pullB s ℚ 1 v) hv
  let e : Basis (B ⊕ G) ℚ (X.HB s ℚ 1) :=
    ((d.c.map (singleB s ℚ 1 Z).symm).map Pv).map Pu.symm
  have he (i : B ⊕ G) :
      pullB s ℚ 1 u (e i) = pullB s ℚ 1 v ((singleB s ℚ 1 Z).symm (d.c i)) := by
    simp only [e, Basis.map_apply]
    exact Pu.apply_symm_apply _
  -- The integral columns use only the integral inverse of the pullback by `u`.
  let a (i : B ⊕ G) : X.HB s ℤ 1 :=
    (Equiv.ofBijective _ hu).symm (pullB s ℤ 1 v ((singleB s ℤ 1 Z).symm (d.a i)))
  have ha (i : B ⊕ G) :
      pullB s ℤ 1 u (a i) = pullB s ℤ 1 v ((singleB s ℤ 1 Z).symm (d.a i)) :=
    Equiv.ofBijective_apply_symm_apply _ hu _
  -- A change of coefficients commutes with both pullbacks and with `singleB`.
  have hR (R : Type) [CommRing R] (i : B ⊕ G) :
      pullB s R 1 u (X.castB s 1 ℤ R (a i)) =
        pullB s R 1 v ((singleB s R 1 Z).symm (extendH ℤ R (Z.pt s) 1 (d.a i))) := by
    have hc : (single Z).castB s 1 ℤ R ((singleB s ℤ 1 Z).symm (d.a i)) =
        (singleB s R 1 Z).symm (extendH ℤ R (Z.pt s) 1 (d.a i)) := by
      apply (singleB s R 1 Z).injective
      rw [Cell.singleB_castB, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [← hc, Cell.castB_apply, Cell.castB_apply, ← Cell.postS_pullS, ← Cell.postS_pullS, ha]
  refine ⟨a, e, fun i => ?_, he, ha, fun R _ i => ⟨hR R i, d.change i R _⟩⟩
  -- Over the rationals the integral column is the basis vector, by injectivity of `u`.
  apply hu'.1
  rw [hR ℚ i, he i, extendH_apply]
  exact congrArg _ (congrArg _ (d.central i))

end SectionConjecture.LogBound.PlaneAnchor.Relative
