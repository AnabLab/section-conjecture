/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.AxisEquations
import SectionConjecture.LogBound.PlaneAnchor.BranchValues
import SectionConjecture.LogBound.PlaneAnchor.CollisionFinite
import SectionConjecture.LogBound.PlaneAnchor.GenericDegreeOne
import SectionConjecture.LogBound.PlaneAnchor.GeometricJets
import SectionConjecture.LogBound.PlaneAnchor.JoiningRows
import SectionConjecture.LogBound.PlaneAnchor.NodalFromAvoidance
import SectionConjecture.LogBound.PlaneAnchor.PointedPencil
import SectionConjecture.LogBound.PlaneAnchor.ProjectionAxis

/-! # A pointed plane projection and its abscissa

Both incidence arguments use the same uniform kernel avoidance statement (#3100).
The vertical test on the chosen plane rows also gives the finite map to the line
needed to form the equation of this very projection.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry CategoryTheory JoiningSection OAI.NumberTheory.Transcendence.Groups

/-- Transverse collisions are finite and imply generic degree one for the plane map. -/
theorem Projection.imageCriteria : ImageCriteria where
  finite := Projection.collision_finite
  degree := @Projection.generic_degree_one

variable {K : Type} [Field K] [CharZero K] {σ : K →+* ℂ}
  {X : SchFT K} {p q : X.ratPt} {n : ℕ} (M : PointedModel X p q n)
  [Fintype M.sectionJ.ι] {D : SchFT ℂ} (a : SFT.Cart (Sp.map σ) D M.C)
  (avoid : ∀ {κ : Type} [Fintype κ] {T : Type} [Preaffine T] [Affine T]
    {Z : Set T} (_ : ZConstructible Z) {m : ℕ} (_ : zdim Z < m)
    (A : T → Matrix (Fin m) κ ℂ) (_ : ∀ i j, Regular fun t => A t i j)
    (_ : ∀ t ∈ Z, Function.Surjective (A t).mulVec),
    ∃ U : Set (κ → ℂ), ZOpen U ∧ U.Nonempty ∧
      ∀ u ∈ U, ∀ t ∈ Z, (A t).mulVec u ≠ 0)

include avoid

/-- The geometric jet family, nodality and joining conditions for row selection. -/
theorem Projection.inputs_of_avoidance : RowSelection.Inputs where
  family := @Projection.geometric_jets
  nodal := by
    intro ι inst
    exact Projection.nodal @avoid
  joining := by
    intro ι inst K α field inf fin
    exact Projection.joining_rows

/-- The same avoidance statement separates the abscissae of the node branches. -/
theorem Projection.branchInput_of_avoidance : RowSelection.BranchInput := by
  intro ι inst
  exact Projection.branch_values @avoid

namespace PointedModel

local instance : Fintype (M.sectionJ.baseChange a).ι :=
  inferInstanceAs (Fintype M.sectionJ.ι)

/-- Choose the two rows over the ground field once. They give a finite abscissa map
and a finite plane map, generically an isomorphism onto its image, with all the
joining, nodal and vertical tests on the specified complex fibre. -/
theorem exists_pointed_axes [PathConnectedSpace (X.pt (Sp.pt σ))] (hn : 7 ≤ n) :
    ∃ (c d : (Fin n → M.sectionJ.ι) → K)
      (hX : (M.sectionJ.L ^ n).Generates (M.sectionJ.axisPair c d))
      (hP : (M.sectionJ.L ^ n).Generates (M.sectionJ.planeTriple c d)),
      IsFinite (axisMap hX).hom ∧ IsFinite (planeMap hP).hom ∧
      RowSelection.Tests (M.sectionJ.baseChange a) (σ ∘ c) (σ ∘ d) ∧
      RowSelection.Vertical (M.sectionJ.baseChange a) (σ ∘ c) (σ ∘ d) ∧
      ∃ U : (planeMap hP).hom.image.Opens, (U : Set (planeMap hP).hom.image).Nonempty ∧
        IsIso ((planeMap hP).hom.toImage ∣_ U) := by
  obtain ⟨c, d, hP, hfin, ht, hv, hiso⟩ := M.exists_birational_pencil a
    (Projection.inputs_of_avoidance @avoid) (Projection.branchInput_of_avoidance @avoid)
    Projection.imageCriteria hn
  have hX := M.sectionJ.axis_generates c d a hv
  exact ⟨c, d, hX, hP, axisMap_finite hX (by omega), hfin, ht, hv, hiso⟩

/-- Keep the original tests and generic isomorphism together with both equations of
the chosen projection. No second application of incidence avoidance is required. -/
theorem exists_pointed_equations [PathConnectedSpace (X.pt (Sp.pt σ))] (hn : 7 ≤ n) :
    ∃ (c d : (Fin n → M.sectionJ.ι) → K)
      (hX : (M.sectionJ.L ^ n).Generates (M.sectionJ.axisPair c d))
      (hP : (M.sectionJ.L ^ n).Generates (M.sectionJ.planeTriple c d)),
      IsFinite (axisMap hX).hom ∧ IsFinite (planeMap hP).hom ∧
      RowSelection.Tests (M.sectionJ.baseChange a) (σ ∘ c) (σ ∘ d) ∧
      RowSelection.Vertical (M.sectionJ.baseChange a) (σ ∘ c) (σ ∘ d) ∧
      (∃ U : (planeMap hP).hom.image.Opens, (U : Set (planeMap hP).hom.image).Nonempty ∧
        IsIso ((planeMap hP).hom.toImage ∣_ U)) ∧ HasChartEquations hX hP := by
  obtain ⟨c, d, hX, hP, hx, hp, ht, hv, U, hU, hi⟩ := M.exists_pointed_axes a @avoid hn
  have := M.irreducible σ
  exact ⟨c, d, hX, hP, hx, hp, ht, hv, ⟨U, hU, hi⟩,
    axis_equations hX hP M.dim (by omega) U hU⟩

end PointedModel
end SectionConjecture.LogBound.PlaneAnchor
