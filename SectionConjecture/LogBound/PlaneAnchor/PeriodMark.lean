import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Lemmas

/-!
# Recovering a continuous marking and its transport from pointwise periods

Let `V` be a panel with continuous period matrix, and let `s` choose, not necessarily continuously,
a mark above each point of a continuous family of points. If the period matrix along `s` is
continuous, then `s` can be replaced by a continuous marking with the same periods, and all the
rational changes between the two are trivial (`period_mark`). On an interval it follows that the
arithmetic transport along the family of points is trivial in the original endpoint marks
(`period_sail`).

The rational changes are constant because their entries, as functions on a connected space, are
continuous and take values in the countable set `ℚ ⊆ ℂ`.

This is C2, steps 12–15, of the plan on issue #2721 (issue #3425).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped unitInterval

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    (V : Panel 2 H n) (hv : Continuous V.P)

namespace PeriodMark

/-- A continuous complex function with rational values on a preconnected space is constant. -/
lemma rat_const {T : Type} [TopologicalSpace T] [PreconnectedSpace T] (f : T → ℚ)
    (hf : Continuous fun y => (algebraMap ℚ ℂ) (f y)) (x y : T) : f x = f y :=
  (algebraMap ℚ ℂ).injective <|
    (Set.countable_range (algebraMap ℚ ℂ)).isTotallyDisconnected _
      (Set.range_subset_iff.2 fun z => Set.mem_range_self (f z)) (isPreconnected_range hf)
      (Set.mem_range_self x) (Set.mem_range_self y)

/-- The analytic route of a path whose lift starts at the mark `a` and ends at a mark `c` over the
same point as `b` is the route of the lift, followed by the identification of the endpoints. -/
lemma sail_eq_trans_dock {a b c : H.Mark} (q : Path a c) (e : H.loc c = H.loc b)
    (p : Path (H.loc a) (H.loc b)) (h : ∀ t, p t = H.loc (q t)) :
    H.sail (Path.Homotopic.Quotient.mk p) =
      (H.sail ((Path.Homotopic.Quotient.mk q).map H.loc)).trans (H.dock e) := by
  generalize H.loc b = y at e p
  subst e
  have hp : p = q.map H.loc.continuous := Path.ext (funext h)
  rw [Hall.dock_rfl, Site.FPath.trans_refl, hp]
  rfl

end PeriodMark

include hv in
/-- Realize a pointwise choice of marks by a continuous marking with the
same periods and trivial rational changes. The original choice of marks
need not be continuous, even on the interior of the parameter domain. -/
theorem period_mark {T : Type} [TopologicalSpace T] [SimplyConnectedSpace T]
    [LocallyPathConnectedSpace T] (s : T → H.Mark) (t : T)
    (hl : Continuous (fun y => H.loc (s y)))
    (hp : Continuous (fun y => (V.P (s y)).val)) :
    ∃ u : C(T, H.Mark), u t = s t ∧ ∀ y,
      ∃ e : H.loc (u y) = H.loc (s y), V.shift (u y) (s y) e = 1 ∧ V.P (u y) = V.P (s y) := by
  obtain ⟨u, ⟨hut, hu⟩, -⟩ :=
    H.covering.existsUnique_continuousMap_lifts ⟨fun y => H.loc (s y), hl⟩ t (s t) rfl
  have e (y : T) : H.loc (u y) = H.loc (s y) := congrFun hu y
  -- The complexified rational change is the ratio of the two period matrices.
  have hshift (y : T) : (V.shift (u y) (s y) (e y)).val.map (algebraMap ℚ ℂ) =
      (V.P (s y)).val * ((V.P (u y))⁻¹).val := by
    rw [V.P_eq (u y) (s y) (e y), ← Units.val_mul, mul_inv_cancel_right]
    rfl
  have hc : Continuous fun y => (V.shift (u y) (s y) (e y)).val.map (algebraMap ℚ ℂ) := by
    simp_rw [hshift]
    exact hp.mul (Units.continuous_coe_inv.comp (hv.comp u.continuous))
  have base : V.shift (u t) (s t) (e t) = 1 := by
    have key (a : H.Mark) (ha : a = s t) (d : H.loc a = H.loc (s t)) :
        V.shift a (s t) d = 1 := by
      subst ha
      exact V.shift_rfl _
    exact key _ hut _
  have one (y : T) : V.shift (u y) (s y) (e y) = 1 := by
    rw [← base]
    ext i j
    exact PeriodMark.rat_const (fun y => (V.shift (u y) (s y) (e y)).val i j)
      (hc.matrix_elem i j) y t
  refine ⟨u, hut, fun y => ⟨e y, one y, ?_⟩⟩
  rw [V.P_eq (u y) (s y) (e y), one y, map_one, one_mul]

include hv in
/-- The analytic route in the original endpoint markings acts trivially. -/
theorem period_sail (s : I → H.Mark) (p : Path (H.loc (s 0)) (H.loc (s 1)))
    (hl : ∀ t, p t = H.loc (s t)) (hp : Continuous (fun t => (V.P (s t)).val)) :
    V.tr (s 0) (s 1) (H.sail (Path.Homotopic.Quotient.mk p)) = 1 := by
  have hl' : Continuous fun t => H.loc (s t) := by
    simp_rw [← hl]
    exact p.continuous
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (Set.nonempty_Icc.2 zero_le_one)
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨u, hu, h⟩ := period_mark V hv s 0 hl' hp
  obtain ⟨e, he, -⟩ := h 1
  let q : Path (s 0) (u 1) := ⟨u, hu, rfl⟩
  rw [PeriodMark.sail_eq_trans_dock q e p fun t => (hl t).trans (h t).choose.symm,
    V.tr_trans, V.tr_sail, V.tr_dock, he, map_one, mul_one]

end SectionConjecture.LogBound.PlaneAnchor
