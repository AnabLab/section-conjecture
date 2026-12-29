import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Convex.Contractible

/-!
# Lifting a punctured strip through a covering map

This file proves `strip_lift` (C2.14, used in step 14 of the plan on issue #2721): a family of
points of a marked spread, parametrized by the punctured strip `[0, 1] × (0, δ) × [0, 1]`, lifts
to a continuous family of marks. The strip is identified with a convex box in `ℝ³`, which is
simply connected and locally path connected, so the lifting criterion for covering maps applies.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Matrix Set
open scoped unitInterval

namespace StripLift

/-- The real box `[0, 1] × (0, d) × [0, 1]`, with the pair order of `strip_lift`. -/
def box (d : ℝ) : Set ((ℝ × ℝ) × ℝ) := (Icc 0 1 ×ˢ Ioo 0 d) ×ˢ Icc 0 1

/-- The box is convex. -/
lemma convex_box (d : ℝ) : Convex ℝ (box d) :=
  ((convex_Icc 0 1).prod (convex_Ioo 0 d)).prod (convex_Icc 0 1)

/-- The real coordinates of a point of the strip lie in the box. -/
lemma coe_mem_box {δ : I} {x : (I × I) × I} (hx : x ∈ (univ ×ˢ Ioo 0 δ) ×ˢ (univ : Set I)) :
    (((x.1.1 : ℝ), (x.1.2 : ℝ)), (x.2 : ℝ)) ∈ box δ :=
  ⟨⟨x.1.1.2, hx.1.2.1, hx.1.2.2⟩, x.2.2⟩

/-- The point of the strip with given real coordinates in the box. -/
def ofBox (δ : I) (y : box δ) : (I × I) × I :=
  ((⟨y.1.1.1, y.2.1.1⟩, ⟨y.1.1.2, y.2.1.2.1.le, y.2.1.2.2.le.trans δ.2.2⟩), ⟨y.1.2, y.2.2⟩)

/-- The map from the box to the strip is continuous. -/
lemma continuous_ofBox (δ : I) : Continuous (ofBox δ) := by
  unfold ofBox
  fun_prop

/-- The map from the box takes values in the strip. -/
lemma ofBox_mem (δ : I) (y : box δ) : ofBox δ y ∈ (univ ×ˢ Ioo 0 δ) ×ˢ (univ : Set I) :=
  ⟨⟨mem_univ _, y.2.1.2.1, y.2.1.2.2⟩, mem_univ _⟩

end StripLift

open StripLift in
/-- Lift all turns through the same marking space on a punctured strip.
The three coordinates are path parameter, radial parameter and turn.
Both ends of a turn are above the same point, but their marks may differ. -/
theorem strip_lift (H : Hall) {δ : I} (hδ : 0 < δ)
    (p : (I × I) × I → H.Pt)
    (hp : ContinuousOn p ((univ ×ˢ Ioo 0 δ) ×ˢ univ)) :
    ∃ m : (I × I) × I → H.Mark, ContinuousOn m ((univ ×ˢ Ioo 0 δ) ×ˢ univ) ∧
      ∀ i t r : I, t ∈ Ioo 0 δ → H.loc (m ((i, t), r)) = p ((i, t), r) := by
  classical
  have hδ' : (0 : ℝ) < δ := hδ
  -- The midpoint of the radial interval gives a base point.
  let a₀ : box δ := ⟨((0, δ / 2), 0),
    ⟨⟨⟨le_rfl, zero_le_one⟩, half_pos hδ', half_lt_self hδ'⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  have : ContractibleSpace (box δ) := (convex_box δ).contractibleSpace ⟨a₀, a₀.2⟩
  have : LocallyPathConnectedSpace (box δ) := (convex_box δ).locallyPathConnectedSpace
  let f : C(box δ, H.Pt) :=
    ⟨fun y ↦ p (ofBox δ y), hp.comp_continuous (continuous_ofBox δ) (ofBox_mem δ)⟩
  obtain ⟨e₀, he₀⟩ := H.surjective (f a₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := H.covering.existsUnique_continuousMap_lifts f a₀ e₀ he₀
  -- Outside the strip the lift takes the fixed value `e₀`.
  refine ⟨fun x ↦ if hx : x ∈ (univ ×ˢ Ioo 0 δ) ×ˢ (univ : Set I) then
    F ⟨_, coe_mem_box hx⟩ else e₀, ?_, fun i t r ht ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun x : ((univ ×ˢ Ioo 0 δ) ×ˢ (univ : Set I) : Set ((I × I) × I)) ↦
        F ⟨_, coe_mem_box x.2⟩ := by fun_prop
    refine hc.congr fun x ↦ ?_
    simp only [domRestrict_apply]
    rw [dite_eq_left x.2]
  · have hx : ((i, t), r) ∈ (univ ×ˢ Ioo 0 δ) ×ˢ (univ : Set I) := ⟨⟨mem_univ _, ht⟩, mem_univ _⟩
    simp only [dite_eq_left hx]
    exact congrFun hF ⟨_, coe_mem_box hx⟩

end SectionConjecture.LogBound.PlaneAnchor.Transport
