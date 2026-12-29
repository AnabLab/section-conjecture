import SectionConjecture.LogBound.PlaneAnchor.JoiningCone
import SectionConjecture.LogBound.PlaneAnchor.JoiningRead

/-!
# A joining loop as a functional on the contracted two-mark cone
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell SFT Betti
open SectionConjecture.LogBound.AbelianPanel.TwoMarks

/-- Compare the rational loop on the singular plane curve and the
corresponding relative path on the other component after contraction.
The path on the other component runs in reverse. -/
theorem joining_row_value {S : Scheme.{0}} {C J Z : SFT S}
    (x : Option Unit → (SFT.base S ⟶ C)) (y : Option Unit → (SFT.base S ⟶ J))
    (z : Option Unit → (SFT.base S ⟶ Z))
    (c : C ⟶ Z) (l : J ⟶ Z) (hc : ∀ i, x i ≫ c = z (id i))
    (hl : ∀ i, y i ≫ l = z (id i)) (s : S.pt ℂ)
    (p : Route x s) (q : Route y s) (u v : Route z s)
    (hu : ∀ t, u t = c.an s (p t)) (hv : ∀ t, v t = l.an s (q t))
    (R : Type) [CommRing R] (hJ : Subsingleton ((single J).HB s R 1))
    (a : (cell x).HB s R 1) (w : (single Z).HB s R 1) :
    let T := single (SFT.base S)
    let row := fun i => Cell.plus.lift (singleMap (x i)) (-singleMap (y i))
    let f := Cell.plus.desc (row (some ())) (row none)
    let b := Cell.plus.desc (𝟙 (single C)) (singleMap J.toBase ≫ singleMap (x none))
    let π := Cell.plus.desc (singleMap c) (singleMap l)
    ∀ (sq : Cell.plus.fst T T ≫ diff x = f ≫ b) (zero : f ≫ π = 0),
      let r := coneMap f (diff x) (Cell.plus.fst T T) b sq
      Function.Injective (pullB s R 1 r) →
      pullB s R 1 r a = pullB s R 1 (coneDesc f π zero) w →
      loopValue (u.symm.trans v) (singleB s R 1 Z w) = -read x s R p a := by
  intro T row f b π sq zero r hr hra
  obtain ⟨⟨d, hd⟩, JR⟩ := joining_read x y z c l hc hl s p q u v hu hv R w
  have key : pullB s R 1 r a =
      pullB s R 1 (coneDesc f π zero ≫ inCone (singleMap (markMap z))) d := by
    rw [hra, Cell.pullS_comp_apply, hd]
  obtain ⟨t, ht₁, ht₂⟩ := joining_cone x y z c l hc hl s R hJ a d sq zero hr key
  rw [JR d hd, ht₁, read_boundary, ht₂, map_sub, read_boundary]
  abel

end SectionConjecture.LogBound.PlaneAnchor.Relative
