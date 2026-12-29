import SectionConjecture.LogBound.AbelianPanel.Fibres
import SectionConjecture.LogBound.AbelianPanel.Displacement
import SectionConjecture.LogBound.AbelianPanel.Invariant
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods

/-!
# Invariant forms in the Hodge filtration of a two-section cone

On each field-valued fibre the lift with zero boundary component comes
from a global differential on the projective variety. Its class lies in
the first Hodge step, as does its period in every compatible frame.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module Geo Matrix

namespace SectionConjecture.LogBound.AbelianPanel

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms toForm

variable {H : Hall} {G : AGp (Sp H.E)} (Y : G.pt (Sp.pt (algebraMap H.E H.A)))

section

variable {K : Type} [CommRing K] (t : H.A →+* K)

/-- The Cartesian map from the difference cone on the two specialized sections. -/
abbrev fieldAlong : Along (TwoMarks.cell (fieldMarks Y t)) (relative Y) (Sp.map t) :=
  TwoMarks.along _ (fieldMarks_comm Y t)

lemma fieldAlong_isCart : (fieldAlong Y t).IsCart :=
  TwoMarks.along_isCart _ (fieldMarks_comm Y t)

end

section

variable {K : Type} [Field K] (t : H.A →+* K) (ℓ : Dual H.E G.ratLie)

/-- The cochain on a fibre is the pulled-back invariant form with no boundary term. -/
lemma fieldAlong_relativeInvariant {s : H.E →+* K} (h : t.comp (algebraMap H.E H.A) = s)
    (c : SFT.Cart (Sp.map s) ((overHall G).baseChange (Sp.map t)) G.alg)
    (hc : c.hom = ((overHall G).cart (Sp.map t)).hom ≫ (G.alg.cart (toE H)).hom) :
    (fieldAlong Y t).pullN 1 (relativeInvariant ℓ Y) =
      intoN _ (relativeClass (NΓ K) (TwoMarks.diff (fieldMarks Y t))
        ((cohSingleIso (NΓ K) ((overHall G).baseChange (Sp.map t))).inv.f 1
          ((Along.pullObj (NΓbase s) c.hom c.over).f 1 (G.invariantForm ℓ)))) := by
  have := point_degree_one H.A
  have hh := c.over
  rw [hc] at hh
  have eq := pullN_relative_comp (f := TwoMarks.diff (fieldMarks Y t))
    (g := TwoMarks.diff (abelianMarks Y)) (x := G.invariantForm ℓ)
    _ ((overHall G).cart (Sp.map t)).over _ (G.alg.cart (toE H)).over h hh
    (TwoMarks.comm_diff _ (fieldMarks_comm Y t)) (G.cycle_invariantForm ℓ)
  refine eq.trans ?_
  simp only [← hc]

/-- On a projective abelian variety the zero-boundary lift lies in the first
Hodge step at every field-valued fibre admitting a complex embedding. -/
theorem relativeInvariant_mem_FD (s : K →+* ℂ) (hg : G.AbVar) :
    (TwoMarks.cell (fieldMarks Y t)).fromN 1
      ((fieldAlong Y t).pullN 1 (relativeInvariant ℓ Y)) ∈
      (TwoMarks.cell (fieldMarks Y t)).FD 1 1 := by
  have hp : IsProjective ((overHall G).baseChange (Sp.map t)).π :=
    .of_isPullback ((overHall G).cart _).pb (projective_overHall G hg)
  let c := (((overHall G).cart (Sp.map t)).comp (G.alg.cart (toE H))).cast
    (Sp.map_comp t (algebraMap H.E H.A)).symm
  rw [fieldAlong_relativeInvariant Y t ℓ rfl c rfl]
  exact projective_relativeClass_mem_FD s (TwoMarks.square (fieldMarks Y t))
    ((G.cycle_invariantForm ℓ).map _)

end

/-- On the complex fibre the resulting relative class is the pullback of the
marked pair class of the transported invariant differential. -/
lemma fromN_fieldAlong (v : H.Mark) (ℓ : Dual H.E G.ratLie) :
    (TwoMarks.cell (fieldMarks Y (H.eval v))).fromN 1
      ((fieldAlong Y (H.eval v)).pullN 1 (relativeInvariant ℓ Y)) =
      pullD 1 (TwoMarks.toMarks (fieldMarks Y (H.eval v)))
        (pairForm (SFT.markMap (X := (fibreGroup G v).alg) (fieldMarks Y (H.eval v))) 1
          (atFibre (fibreCart G v) ℓ) 0) := by
  rw [fieldAlong_relativeInvariant Y _ ℓ (eval_ground v) (fibreCart G v).alg
    (fibreCart_hom G v)]
  exact (pullD_pairForm_zero (X := (fibreGroup G v).alg) (x := atFibre (fibreCart G v) ℓ)
    (TwoMarks.square (X := (fibreGroup G v).alg) (fieldMarks Y (H.eval v)))
    (pairFormCycle_one _ (atFibre_closed (fibreCart G v) ℓ))).symm

end SectionConjecture.LogBound.AbelianPanel
