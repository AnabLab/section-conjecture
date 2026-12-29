import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# The signed turn of a crossing, up to homotopy

Two paths with the same endpoints in the closed annulus `I × Circle` are compared by lifting
their relative angle from zero. Measured in turns, the lift ends at an integer `k`, and the two
paths then differ, up to homotopy fixing both endpoints, by the loop which rotates the angle at
the source through `k` turns (`homotopic_waist_iff`). These loops are the powers of a single
positive waist (`waist_powers`).

Both statements come from the strip `I × ℝ` above the annulus: it is contractible, and paths and
their homotopies lift to it through the covering map `Circle.exp`. This is C2 step 5 of the plan
on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open scoped unitInterval

namespace TopologicalTurn

/-- Two paths in the annulus with the same endpoints are homotopic if their angles have real
lifts with the same endpoints: the lifted paths are homotopic in the contractible strip. -/
theorem homotopic_of_lifts {x y : I × Circle} (p q : Path x y) (P Q : C(I, ℝ))
    (h₀ : P 0 = Q 0) (h₁ : P 1 = Q 1)
    (hP : ∀ t, (p t).2 = Circle.exp (P t)) (hQ : ∀ t, (q t).2 = Circle.exp (Q t)) :
    p.Homotopic q := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let g : C(I × ℝ, I × Circle) := ⟨fun z ↦ (z.1, Circle.exp z.2), by fun_prop⟩
  let p' : Path (x.1, P 0) (y.1, P 1) :=
    { toFun := fun t ↦ ((p t).1, P t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let q' : Path (x.1, P 0) (y.1, P 1) :=
    { toFun := fun t ↦ ((q t).1, Q t)
      continuous_toFun := by fun_prop
      source' := by simp [h₀]
      target' := by simp [h₁] }
  obtain ⟨H⟩ := (SimplyConnectedSpace.paths_homotopic p' q').map g
  have ep : (p'.map g.continuous).toContinuousMap = p.toContinuousMap :=
    ContinuousMap.ext fun t ↦ Prod.ext rfl (hP t).symm
  have eq : (q'.map g.continuous).toContinuousMap = q.toContinuousMap :=
    ContinuousMap.ext fun t ↦ Prod.ext rfl (hQ t).symm
  exact ⟨ContinuousMap.HomotopyRel.cast H ep eq⟩

/-- Real lifts of the angles of two homotopic paths in the annulus end at the same point if they
start at the same point. -/
theorem lifts_one_eq {x y : I × Circle} {p q : Path x y} (h : p.Homotopic q) (P Q : C(I, ℝ))
    (h₀ : P 0 = Q 0)
    (hP : ∀ t, (p t).2 = Circle.exp (P t)) (hQ : ∀ t, (q t).2 = Circle.exp (Q t)) :
    P 1 = Q 1 := by
  have H := h.map ⟨Prod.snd, continuous_snd⟩
  have hp : (p.map continuous_snd).toContinuousMap 0 = Circle.exp (P 0) := hP 0
  have hq : (q.map continuous_snd).toContinuousMap 0 = Circle.exp (P 0) := h₀ ▸ hQ 0
  have := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel H (P 0) hp hq
  rwa [← (Circle.isCoveringMap_exp.eq_liftPath_iff' hp).2 ⟨funext fun t ↦ (hP t).symm, rfl⟩,
    ← (Circle.isCoveringMap_exp.eq_liftPath_iff' hq).2
      ⟨funext fun t ↦ (hQ t).symm, h₀.symm⟩] at this

/-- The angle of a path in the annulus has a continuous real lift. -/
theorem exists_lift {x y : I × Circle} (p : Path x y) (a : ℝ) (ha : x.2 = Circle.exp a) :
    ∃ P : C(I, ℝ), P 0 = a ∧ ∀ t, (p t).2 = Circle.exp (P t) := by
  obtain ⟨P, hP, h₀⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    (p.map continuous_snd : C(I, Circle)) a (by simpa using ha)
  exact ⟨P, h₀, fun t ↦ (congr_fun hP t).symm⟩

/-- If `P` lifts the angle of `p`, the angle of `p` preceded by `k` turns at the source has a lift
from `P 0` to `P 1 + 2πk`. -/
theorem exists_lift_waist_trans {x y : I × Circle} (p : Path x y) (k : ℤ) (w : Path x x)
    (hw : ∀ t : I, w t = (x.1, x.2 * Circle.exp (2 * Real.pi * ((k : ℝ) * (t : ℝ)))))
    (P : C(I, ℝ)) (hP : ∀ t, (p t).2 = Circle.exp (P t)) :
    ∃ W : C(I, ℝ), W 0 = P 0 ∧ W 1 = P 1 + 2 * Real.pi * k ∧
      ∀ t, (w.trans p t).2 = Circle.exp (W t) := by
  have hx : x.2 = Circle.exp (P 0) := by simpa using hP 0
  let A : Path (P 0) (P 0 + 2 * Real.pi * k) :=
    { toFun := fun t ↦ P 0 + 2 * Real.pi * (k * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let B : Path (P 0 + 2 * Real.pi * k) (P 1 + 2 * Real.pi * k) :=
    { toFun := fun t ↦ P t + 2 * Real.pi * k
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  refine ⟨A.trans B, by simp, by simp, fun t ↦ ?_⟩
  have hA (t : I) : (w t).2 = Circle.exp (A t) := by
    rw [hw, hx]
    exact (Circle.exp_add _ _).symm
  have hB (t : I) : (p t).2 = Circle.exp (B t) := by
    rw [hP]
    change _ = Circle.exp (P t + 2 * Real.pi * k)
    rw [Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
  change _ = Circle.exp (A.trans B t)
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hA _, hB _]

/-- A path whose angle relative to `p` lifts from `0` to `k` turns is homotopic to `k` turns at
the source followed by `p`. -/
theorem homotopic_waist_of_lift {x y : I × Circle} (p q : Path x y) (k : ℤ) (w : Path x x)
    (hw : ∀ t : I, w t = (x.1, x.2 * Circle.exp (2 * Real.pi * ((k : ℝ) * (t : ℝ)))))
    (d : C(I, ℝ)) (h₀ : d 0 = 0) (h₁ : d 1 = (k : ℝ))
    (hd : ∀ t : I, (q t).2 = (p t).2 * Circle.exp (2 * Real.pi * d t)) :
    q.Homotopic (w.trans p) := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective x.2
  obtain ⟨P, -, hP⟩ := exists_lift p a ha.symm
  obtain ⟨W, W₀, W₁, hW⟩ := exists_lift_waist_trans p k w hw P hP
  refine homotopic_of_lifts _ _ ⟨fun t ↦ P t + 2 * Real.pi * d t, by fun_prop⟩ W ?_ ?_ ?_ hW
  · simp [h₀, W₀]
  · simp [h₁, W₁]
  · intro t
    rw [hd, hP]
    exact (Circle.exp_add _ _).symm

/-- The loop at `x` which rotates the angle through `k` turns. -/
def waist (x : I × Circle) (k : ℤ) : Path x x where
  toFun t := (x.1, x.2 * Circle.exp (2 * Real.pi * ((k : ℝ) * (t : ℝ))))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Circle.exp_two_pi_mul_int]

/-- Turns add: `j + k` turns are homotopic to `j` turns followed by `k` turns. -/
theorem waist_add (x : I × Circle) (j k : ℤ) :
    (waist x (j + k)).Homotopic ((waist x j).trans (waist x k)) := by
  refine homotopic_waist_of_lift _ _ j _ (fun _ ↦ rfl)
    ⟨fun t ↦ (j : ℝ) * t, by fun_prop⟩ (by simp) (by simp) fun t ↦ ?_
  change x.2 * Circle.exp (2 * Real.pi * (((j + k : ℤ) : ℝ) * t)) =
    x.2 * Circle.exp (2 * Real.pi * (k * t)) * Circle.exp (2 * Real.pi * (j * t))
  rw [mul_assoc x.2, ← Circle.exp_add]
  congr 2
  push_cast
  ring

/-- Rotation at `x` as a homomorphism from the integers to the fundamental group. -/
def waistHom (x : I × Circle) : Multiplicative ℤ →* FundamentalGroup (I × Circle) x :=
  MonoidHom.mk' (fun k ↦ FundamentalGroup.fromPath ⟦waist x k.toAdd⟧) fun j k ↦ by
    rw [mul_comm]
    exact Quotient.sound (waist_add x k.toAdd j.toAdd)

end TopologicalTurn

/-- Rotating the angular coordinate through k turns represents the
k-th power of one positive waist, including negative k. -/
theorem waist_powers (x : I × Circle) :
    ∃ w : ℤ → Path x x,
      (∀ k : ℤ, ∀ t : I,
        w k t = (x.1, x.2 * Circle.exp (2 * Real.pi * ((k : ℝ) * (t : ℝ))))) ∧
      ∀ k : ℤ, FundamentalGroup.fromPath ⟦w k⟧ = FundamentalGroup.fromPath ⟦w 1⟧ ^ k := by
  refine ⟨TopologicalTurn.waist x, fun _ _ ↦ rfl, fun k ↦ ?_⟩
  have h := map_zpow (TopologicalTurn.waistHom x) (Multiplicative.ofAdd 1) k
  rwa [← ofAdd_zsmul, smul_eq_mul, mul_one] at h

/-- Two paths in the annulus differ up to homotopy fixing both endpoints
by k turns at the source exactly when their relative angle, lifted from
zero and measured in turns, ends at k. -/
theorem homotopic_waist_iff {x y : I × Circle} (p q : Path x y)
    (k : ℤ) (w : Path x x)
    (hw : ∀ t : I, w t = (x.1, x.2 * Circle.exp (2 * Real.pi * ((k : ℝ) * (t : ℝ))))) :
    q.Homotopic (w.trans p) ↔
      ∃ d : C(I, ℝ), d 0 = 0 ∧ d 1 = (k : ℝ) ∧
        ∀ t : I, (q t).2 = (p t).2 * Circle.exp (2 * Real.pi * d t) := by
  refine ⟨fun h ↦ ?_, fun ⟨d, h₀, h₁, hd⟩ ↦
    TopologicalTurn.homotopic_waist_of_lift p q k w hw d h₀ h₁ hd⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective x.2
  obtain ⟨P, P₀, hP⟩ := TopologicalTurn.exists_lift p a ha.symm
  obtain ⟨Q, Q₀, hQ⟩ := TopologicalTurn.exists_lift q a ha.symm
  obtain ⟨W, W₀, W₁, hW⟩ := TopologicalTurn.exists_lift_waist_trans p k w hw P hP
  have h₁ := TopologicalTurn.lifts_one_eq h Q W (by rw [Q₀, W₀, P₀]) hQ hW
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  refine ⟨⟨fun t ↦ (Q t - P t) / (2 * Real.pi), by fun_prop⟩, ?_, ?_, fun t ↦ ?_⟩
  · simp [Q₀, P₀]
  · change (Q 1 - P 1) / (2 * Real.pi) = k
    rw [h₁, W₁, add_sub_cancel_left, mul_div_cancel_left₀ _ hpi]
  · change _ = _ * Circle.exp (2 * Real.pi * ((Q t - P t) / (2 * Real.pi)))
    rw [mul_div_cancel₀ _ hpi, hQ, hP, ← Circle.exp_add, add_sub_cancel]

end SectionConjecture.LogBound.PlaneAnchor.Node
