import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import Mathlib.Analysis.Complex.Circle

/-!
# Collapse probes and one collar turn

Let `c` be a closed singular one-cochain with arbitrary additive coefficients.

* `patch_sum`: two families of paths, indexed by the same permutation and joined by paths at the
  vertices, have the same total value on `c` as soon as each pair of corresponding edges lies in a
  contractible patch or bounds a square.
* `crossing_turn`: if a path moves with its initial point fixed while its endpoint traverses a
  loop `w`, then its value on `c` changes by the value of `w`.
* `twist_value`: one full twist of a collar changes the value of a crossing path by the value of
  the waist.

These are steps 5 and 16 of part C2 of the plan on issue #2721. All three results follow from one
formula for the boundary of a square (`ProbeTwist.square_formula`): the cocycle has a primitive on
a contractible parameter space, and the values of the primitive at the four corners cancel.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A]

/-- A moving segment either stays in a contractible patch or sweeps a square.
The four endpoints are tracked separately. -/
def Patch {x y x' y' : X} (p : Path x y) (q : Path x' y')
    (a : Path x x') (b : Path y y') : Prop :=
  (∃ U : Set X, ContractibleSpace U ∧ ∀ t, p t ∈ U ∧ q t ∈ U ∧ a t ∈ U ∧ b t ∈ U) ∨
  (∃ F : C(I × I, X), (∀ t, F (0,t) = p t) ∧ (∀ t, F (1,t) = q t) ∧
    (∀ t, F (t,0) = a t) ∧ (∀ t, F (t,1) = b t))

namespace ProbeTwist

/-- A closed one-cochain has a primitive along a map from a contractible space: its value on a path
that lifts to that space is the difference of the values of the primitive at the endpoints. -/
theorem exists_primitive {Y : Type} [TopologicalSpace Y] [ContractibleSpace Y]
    {c : (cochain A X).E 1} (hc : (cochain A X).Cycle c) (f : C(Y, X)) :
    ∃ v : Y → A, ∀ ⦃x y : X⦄ (p : Path x y) (q : C(I, Y)), (∀ t, f (q t) = p t) →
      pathEval p c = v (q 1) - v (q 0) := by
  obtain ⟨b, hb⟩ := (OAI.NumberTheory.Transcendence.Cx.exact_iff.mp
    (cohom_subsingleton_contractible (by decide)) _ (hc.map (pull A f))).exists_d_eq
    (i := 0) (by decide)
  refine ⟨evalZero b, fun x y p q e => ?_⟩
  let q' : Path (q 0) (q 1) := ⟨q, rfl, rfl⟩
  rw [← pathEval_d q' b, hb, pathEval_pull,
    pathEval_congr (p := q'.map f.continuous) (q := p) e]

/-- The boundary formula for a square whose four sides lift to a contractible space, with matching
corners. -/
theorem square_formula {Y : Type} [TopologicalSpace Y] [ContractibleSpace Y]
    {c : (cochain A X).E 1} (hc : (cochain A X).Cycle c) (f : C(Y, X))
    {x y x' y' : X} (p : Path x y) (q : Path x' y') (a : Path x x') (b : Path y y')
    (P Q L R : C(I, Y)) (hP : ∀ t, f (P t) = p t) (hQ : ∀ t, f (Q t) = q t)
    (hL : ∀ t, f (L t) = a t) (hR : ∀ t, f (R t) = b t)
    (h₀₀ : P 0 = L 0) (h₀₁ : P 1 = R 0) (h₁₀ : Q 0 = L 1) (h₁₁ : Q 1 = R 1) :
    pathEval p c + pathEval b c = pathEval a c + pathEval q c := by
  obtain ⟨v, hv⟩ := exists_primitive hc f
  rw [hv p P hP, hv q Q hQ, hv a L hL, hv b R hR, h₀₀, h₀₁, h₁₀, h₁₁]
  abel

/-- The boundary formula for a map from the unit square. -/
theorem interval_square {c : (cochain A X).E 1} (hc : (cochain A X).Cycle c) (F : C(I × I, X))
    {x y x' y' : X} (p : Path x y) (q : Path x' y') (a : Path x x') (b : Path y y')
    (hp : ∀ t, F (0, t) = p t) (hq : ∀ t, F (1, t) = q t)
    (ha : ∀ t, F (t, 0) = a t) (hb : ∀ t, F (t, 1) = b t) :
    pathEval p c + pathEval b c = pathEval a c + pathEval q c := by
  have : ContractibleSpace I := contractible_interval
  exact square_formula hc F p q a b ⟨fun t => (0, t), by fun_prop⟩ ⟨fun t => (1, t), by fun_prop⟩
    ⟨fun t => (t, 0), by fun_prop⟩ ⟨fun t => (t, 1), by fun_prop⟩ hp hq ha hb rfl rfl rfl rfl

/-- The boundary formula for a patch. -/
theorem patch_formula {c : (cochain A X).E 1} (hc : (cochain A X).Cycle c)
    {x y x' y' : X} {p : Path x y} {q : Path x' y'} {a : Path x x'} {b : Path y y'}
    (h : Patch p q a b) :
    pathEval p c + pathEval b c = pathEval a c + pathEval q c := by
  obtain ⟨U, hU, h⟩ | ⟨F, hp, hq, ha, hb⟩ := h
  · exact square_formula hc (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) p q a b
      ⟨fun t => ⟨p t, (h t).1⟩, by fun_prop⟩ ⟨fun t => ⟨q t, (h t).2.1⟩, by fun_prop⟩
      ⟨fun t => ⟨a t, (h t).2.2.1⟩, by fun_prop⟩ ⟨fun t => ⟨b t, (h t).2.2.2⟩, by fun_prop⟩
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (Subtype.ext (by simp)) (Subtype.ext (by simp))
      (Subtype.ext (by simp)) (Subtype.ext (by simp))
  · exact interval_square hc F p q a b hp hq ha hb

end ProbeTwist

/-- Two families of paths with a common indexing permutation, joined by paths at the vertices and
by patches along the edges, have the same total value on a closed one-cochain. The formula for each
patch is summed; the vertex corrections cancel after reindexing by the permutation. -/
theorem patch_sum {ι : Type} [Fintype ι] (next : Equiv.Perm ι)
    {x y : ι → X} (p : ∀ i, Path (x i) (x (next i)))
    (q : ∀ i, Path (y i) (y (next i))) (a : ∀ i, Path (x i) (y i))
    (h : ∀ i, Patch (p i) (q i) (a i) (a (next i)))
    {c : (cochain A X).E 1} (hc : (cochain A X).Cycle c) :
    ∑ i, pathEval (p i) c = ∑ i, pathEval (q i) c := by
  have h' := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => ProbeTwist.patch_formula hc (h i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp next (fun i => pathEval (a i) c), add_comm] at h'
  exact add_left_cancel h'

/-- Track a crossing and both its endpoints during a turn. A stationary
outer endpoint contributes zero and the other endpoint traverses a waist. -/
theorem crossing_turn {c : (cochain A X).E 1} (hc : (cochain A X).Cycle c)
    (F : C(I × I, X)) (x y : X) (p q : Path x y) (w : Path y y)
    (start : ∀ u, F (0,u) = p u) (stop : ∀ u, F (1,u) = q u)
    (outer : ∀ t, F (t,0) = x) (inner : ∀ t, F (t,1) = w t) :
    pathEval q c = pathEval p c + pathEval w c := by
  have h := ProbeTwist.interval_square hc F p q (Path.refl x) w start stop outer inner
  rw [pathEval_refl hc, zero_add] at h
  exact h.symm

/-- One collar, in a fixed annulus, with an arbitrary continuous
twisting profile between its boundaries. -/
theorem twist_value {c : (cochain A X).E 1} (hc : (cochain A X).Cycle c)
    (f : C(I × Circle, X)) (ρ : C(I, ℝ)) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1)
    {x y : X} (p q : Path x y) (w : Path y y)
    (start : ∀ u, p u = f (u, 1))
    (stop : ∀ u, q u = f (u, Circle.exp (2 * Real.pi * ρ u)))
    (waist : ∀ t : I, w t = f (1, Circle.exp (2 * Real.pi * (t : ℝ)))) :
    pathEval q c = pathEval p c + pathEval w c := by
  let F : C(I × I, X) :=
    ⟨fun z => f (z.2, Circle.exp (2 * Real.pi * ((z.1 : ℝ) * ρ z.2))), by fun_prop⟩
  refine crossing_turn hc F x y p q w (fun u => ?_) (fun u => ?_) (fun t => ?_) (fun t => ?_)
  · simp [F, start]
  · simp [F, stop]
  · simpa [F, h₀] using (start 0).symm
  · simp [F, h₁, waist]

end SectionConjecture.LogBound.PlaneAnchor.Node
