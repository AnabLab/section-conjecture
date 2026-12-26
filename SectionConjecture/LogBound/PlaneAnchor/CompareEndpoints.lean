import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkBetti
import OAI.NumberTheory.Transcendence.Geo.Betti.RelPath

/-!
# The two-point pair and the cone of the difference of the points

Let `d : Bool → (base S ⟶ C)` be two sections, `P = d false` and `Q = d true`. This file compares
the first Betti cohomology of the pair `(C, {P, Q})` with that of the cone of the formal
difference `Q - P`. The comparison map is bijective, sends the class with boundary values `c` to
the class with coordinate `c Q - c P`, and a path from `Q` to `P` reads the negative of this
coordinate. Neither connectedness of `C` nor `P ≠ Q` is needed.

This is C2.18-19 of the curve construction for issue #2721 (work item #3159).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

namespace CompareEndpoints

variable {S : Scheme.{0}} {C : SFT S} (d : Bool → (SFT.base S ⟶ C))

/-- The ordered difference of the two boundary inclusions lies over the ordered difference
`Q - P` of the two sections. -/
lemma square :
    (Cell.singleMap (SFT.markIn S true) - Cell.singleMap (SFT.markIn S false)) ≫
        Cell.singleMap (SFT.markMap d) =
      (Cell.singleMap (d true) - Cell.singleMap (d false)) ≫ 𝟙 (Cell.single C) := by
  rw [Preadditive.sub_comp, ← Cell.singleMap_comp, ← Cell.singleMap_comp,
    SFT.markIn_markMap, SFT.markIn_markMap, Category.comp_id]

variable (s : S.pt ℂ) (R : Type) [Ring R]

/-- In degree zero, pulling back along the difference of the boundary inclusions subtracts
the two boundary values. -/
lemma pull_sub_markIn (x : (Cell.single (SFT.markObj S Bool)).HB s R 0) :
    Cell.pullB s R 0
        (Cell.singleMap (SFT.markIn S true) - Cell.singleMap (SFT.markIn S false)) x =
      Cell.unitB s R (Cell.markB s R Bool x true - Cell.markB s R Bool x false) := by
  rw [Cell.pullB, Cell.pullS_sub, LinearMap.sub_apply, map_sub]
  exact congrArg₂ _ (Cell.pull_markIn s R x true) (Cell.pull_markIn s R x false)

/-- The comparison map from the cohomology of the pair to that of the difference cone. -/
abbrev comparison :
    (Cell.cone (Cell.singleMap (SFT.markMap d))).HB s R 1 →ₗ[R]
      (Cell.cone (Cell.singleMap (d true) - Cell.singleMap (d false))).HB s R 1 :=
  Cell.pullB s R 1 (Cell.coneMap _ _ _ (𝟙 _) (square d))

/-- The comparison map sends the class with boundary values `c` to the class with coordinate
`c true - c false`. -/
lemma comparison_markδ (c : Bool → R) :
    comparison d s R (Cell.markδ s R (SFT.markMap d) c) =
      Cell.δB s R (Cell.singleMap (d true) - Cell.singleMap (d false)) (zero_add 1)
        (Cell.unitB s R (c true - c false)) := by
  have h := pull_sub_markIn s R ((Cell.markB s R Bool).symm c)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [← h]
  exact (Cell.δS_pullS (SFT.anFunctor s) R _ _ _ _ (square d) (zero_add 1) _).symm

/-- The comparison map commutes with forgetting the boundary. -/
lemma forget_comparison (z : (Cell.cone (Cell.singleMap (SFT.markMap d))).HB s R 1) :
    Cell.pullB s R 1 (Cell.inCone (Cell.singleMap (d true) - Cell.singleMap (d false)))
        (comparison d s R z) =
      Cell.forgetB s R 1 (SFT.markMap d) z := by
  rw [← Cell.pullS_comp_apply, Cell.inCone_coneMap, Category.id_comp]

/-- A class of the pair with trivial comparison class vanishes. -/
lemma comparison_injective : Function.Injective (comparison d s R) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  have h0 : Cell.forgetB s R 1 (SFT.markMap d) z = 0 := by
    rw [← forget_comparison, hz, map_zero]
  obtain ⟨c, rfl⟩ := (Cell.exact_markδ_forgetB s R _ z).mp h0
  rw [comparison_markδ] at hz
  obtain ⟨x, hx⟩ := (Cell.exact_pullS_δS _ R _ (zero_add 1) _).mp hz
  -- the restriction of `x` to the boundary has the same difference of values as `c`
  let y := Cell.pullB s R 0 (Cell.singleMap (SFT.markMap d)) x
  have hy : Cell.markB s R Bool y true - Cell.markB s R Bool y false = c true - c false := by
    apply (Cell.unitB s R).injective
    rw [← pull_sub_markIn, ← Cell.pullS_comp_apply, square, Category.comp_id]
    exact hx
  have hc : c = Cell.markB s R Bool y + fun _ => c false - Cell.markB s R Bool y false := by
    funext i
    cases i
    · simp
    · rw [Pi.add_apply, add_sub_left_comm, hy]
      abel
  rw [hc, map_add, Cell.markδ_const, add_zero, Cell.markδ, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact (Cell.exact_pullS_δS _ R _ (zero_add 1) _).mpr ⟨x, rfl⟩

/-- Every class of the difference cone comes from the pair. -/
lemma comparison_surjective : Function.Surjective (comparison d s R) := by
  intro w
  obtain ⟨z, hz⟩ := Cell.surjective_forgetB s R (SFT.markMap d) one_ne_zero
    (Cell.pullB s R 1 (Cell.inCone _) w)
  rw [← forget_comparison, eq_comm, ← sub_eq_zero, ← map_sub] at hz
  obtain ⟨b, hb⟩ := (Cell.exact_δS_pullS _ R _ (zero_add 1) _).mp hz
  obtain ⟨r, rfl⟩ := (Cell.unitB s R).surjective b
  refine ⟨z + Cell.markδ s R (SFT.markMap d) (fun i => bif i then r else 0), ?_⟩
  rw [map_add, comparison_markδ, Bool.cond_true, Bool.cond_false, sub_zero]
  exact (congrArg _ hb).trans (add_sub_cancel _ _)

/-- A path between marked points evaluates the class with boundary values `c` as the value at
its end minus the value at its start. -/
lemma relValue_markδ {i j : Bool} (c : Bool → R)
    (γ : Path ((SFT.markMap d).an s (SFT.markPt s Bool i))
      ((SFT.markMap d).an s (SFT.markPt s Bool j))) :
    Betti.relValue ((SFT.markMap d).an s) (x := SFT.markPt s Bool i) (y := SFT.markPt s Bool j)
        γ (Cell.pairB s R 1 (SFT.markMap d) (Cell.markδ s R (SFT.markMap d) c)) =
      c j - c i := by
  rw [Cell.markδ, LinearMap.comp_apply, LinearEquiv.coe_coe, Cell.pairB_δB]
  refine (Betti.relValue_δ _ γ _).trans ?_
  rw [← Cell.markB_at, ← Cell.markB_at, LinearEquiv.apply_symm_apply]

end CompareEndpoints

/-- The false label is P, the true label Q. A path from Q to P reads the
negative of the connecting coordinate for the formal difference Q − P. -/
theorem compare_endpoints {S : Scheme.{0}} {C : SFT S}
    (d : Bool → (SFT.base S ⟶ C)) :
    let f := Cell.singleMap (d true) - Cell.singleMap (d false)
    let a := Cell.singleMap (SFT.markIn S true) - Cell.singleMap (SFT.markIn S false)
    let g := Cell.singleMap (SFT.markMap d)
    ∃ sq : a ≫ g = f ≫ 𝟙 (Cell.single C),
      ∀ (s : S.pt ℂ) (R : Type) [Ring R],
        let φ := Cell.pullB s R 1 (Cell.coneMap f g a (𝟙 _) sq)
        Function.Bijective φ ∧
        (∀ c : Bool → R, φ (Cell.markδ s R (SFT.markMap d) c) =
          Cell.δB s R f (zero_add 1) (Cell.unitB s R (c true - c false))) ∧
        ∀ (γ : Path ((SFT.markMap d).an s (SFT.markPt s Bool true))
            ((SFT.markMap d).an s (SFT.markPt s Bool false)))
          (z : (Cell.cone g).HB s R 1) (r : R),
          φ z = Cell.δB s R f (zero_add 1) (Cell.unitB s R r) →
          Betti.relValue ((SFT.markMap d).an s)
            (x := SFT.markPt s Bool true) (y := SFT.markPt s Bool false)
            γ (Cell.pairB s R 1 (SFT.markMap d) z) = -r := by
  refine ⟨CompareEndpoints.square d, fun s R _ => ⟨⟨CompareEndpoints.comparison_injective d s R,
    CompareEndpoints.comparison_surjective d s R⟩, CompareEndpoints.comparison_markδ d s R,
    fun γ z r hz => ?_⟩⟩
  obtain rfl : z = Cell.markδ s R (SFT.markMap d) (fun i => bif i then r else 0) := by
    apply CompareEndpoints.comparison_injective d s R
    rw [CompareEndpoints.comparison_markδ, Bool.cond_true, Bool.cond_false, sub_zero]
    exact hz
  rw [CompareEndpoints.relValue_markδ, Bool.cond_true, Bool.cond_false, zero_sub]

end SectionConjecture.LogBound.PlaneAnchor.Relative
