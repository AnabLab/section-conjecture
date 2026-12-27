import SectionConjecture.LogBound.PlaneAnchor.Smoothing

/-!
# Crossing values and graph periods on the face

When the two axis restrictions agree, changing the smoothing changes the
finite part by the residue times the change of the chosen logarithm.
The incoming segment runs to the node on the first branch. The outgoing
segment starts there on the second. Each primitive has its own additive
constant, so only differences on the same branch enter the formula.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Metric

namespace Split

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : (ι → ℂ) × ℂ × ℂ → ℂ} {g : (κ → ℂ) × ℂ × ℂ → ℂ}
    (D : Split f) (D' : Split g) {p : ι → ℂ} {p' : κ → ℂ} {a b : ℂ}

private lemma continuous_axes (hp : ‖p‖ < D.r) {r : ℝ} (hr : r ≤ D.r) :
    ContinuousOn (fun u : ℂ => D.Q (p, u, 0)) (ball 0 r) ∧
    ContinuousOn (fun v : ℂ => D.Q (p, 0, v)) (ball 0 r) := by
  have hz : ‖(0 : ℂ)‖ < D.r := by simpa using D.pos
  exact ⟨D.prim.continuousOn.comp (f := fun u : ℂ => (p, u, (0 : ℂ))) (by fun_prop)
      (fun _ h => D.inside hp ((mem_ball_zero_iff.mp h).trans_le hr) hz),
    D.prim.continuousOn.comp (f := fun v : ℂ => (p, (0 : ℂ), v)) (by fun_prop)
      (fun _ h => D.inside hp hz ((mem_ball_zero_iff.mp h).trans_le hr))⟩

/-- The finite crossing changes by the residue times the change of logarithm.
The coefficient of logarithmic time agrees on the two faces. -/
theorem face_compare (hp : ‖p‖ < D.r) (hp' : ‖p'‖ < D'.r)
    (ha : ‖a‖ < min D.r D'.r) (hb : ‖b‖ < min D.r D'.r)
    (hu : ∀ u : ℂ, ‖u‖ < min D.r D'.r → f (p, u, 0) = g (p', u, 0))
    (hv : ∀ v : ℂ, ‖v‖ < min D.r D'.r → f (p, 0, v) = g (p', 0, v))
    (l l' : ℂ) :
    D.finitePart p a b 0 l - D'.finitePart p' a b 0 l' = (l - l') * f (p, 0, 0) ∧
    D.slope p 0 = D'.slope p' 0 := by
  have hA : D.A (p, 0) = D'.A (p', 0) := by
    rw [collar_residue D.eqn hp, collar_residue D'.eqn hp']
    exact hu 0 (by simpa using lt_min D.pos D'.pos)
  obtain ⟨cu, cv⟩ := D.continuous_axes hp (min_le_left D.r D'.r)
  obtain ⟨cu', cv'⟩ := D'.continuous_axes hp' (min_le_right D.r D'.r)
  have eu := radial_eq (cu.sub cu') (fun u h hn => by
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
    simpa only [hu u h, hA, sub_self] using
      (collar_deriv_u D.prim.differentiableOn D.eqn hp h₁ hn).sub
      (collar_deriv_u D'.prim.differentiableOn D'.eqn hp' h₂ hn)) ha
  have ev := radial_eq (cv.sub cv') (fun v h hn => by
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
    simpa only [hv v h, hA, sub_self] using
      (collar_deriv_v D.prim.differentiableOn D.eqn hp h₁ hn).sub
      (collar_deriv_v D'.prim.differentiableOn D'.eqn hp' h₂ hn)) hb
  refine ⟨?_, by rw [slope, slope, hA]⟩
  rw [finitePart_zero, finitePart_zero, ← hA, collar_residue D.eqn hp]
  simp only [Pi.sub_apply] at eu ev
  linear_combination ev - eu

/-- The positive waist has zero period at a zero-residue point. -/
theorem slope_zero (hp : ‖p‖ < D.r) (h0 : f (p, 0, 0) = 0) :
    D.slope p 0 = 0 := by
  rw [slope, collar_residue D.eqn hp, h0, mul_zero]

/-- The finite part is the sum of the two oriented endpoint differences
for arbitrary continuous primitives of the regular branch forms. -/
theorem finitePart_endpoints (hp : ‖p‖ < D.r) (ha : ‖a‖ < D.r) (hb : ‖b‖ < D.r)
    (h0 : f (p, 0, 0) = 0) {U V : ℂ → ℂ}
    (cu : ContinuousOn U (ball 0 D.r)) (cv : ContinuousOn V (ball 0 D.r))
    (du : ∀ u, ‖u‖ < D.r → u ≠ 0 → HasDerivAt U (f (p, u, 0) / u) u)
    (dv : ∀ v, ‖v‖ < D.r → v ≠ 0 → HasDerivAt V (-f (p, 0, v) / v) v) (l : ℂ) :
    D.finitePart p a b 0 l = (U 0 - U a) + (V b - V 0) := by
  have hA := (collar_residue D.eqn hp).trans h0
  obtain ⟨c₁, c₂⟩ := D.continuous_axes hp le_rfl
  have eu := radial_eq (c₁.sub cu) (fun u h hn => by
    simpa only [hA, sub_zero, sub_self] using
      (collar_deriv_u D.prim.differentiableOn D.eqn hp h hn).sub (du u h hn)) ha
  have ev := radial_eq (c₂.sub cv) (fun v h hn => by
    simpa only [hA, zero_sub, sub_self] using
      (collar_deriv_v D.prim.differentiableOn D.eqn hp h hn).sub (dv v h hn)) hb
  rw [finitePart_zero, hA, mul_zero, zero_add]
  simp only [Pi.sub_apply] at eu ev
  linear_combination ev - eu

end Split

/-- Cancel the intermediate values of a single primitive along a subdivided arc. -/
theorem sum_primitive {k : ℕ} (v : Fin (k + 1) → ℂ) (a : Fin k → ℂ)
    (ha : ∀ i, a i = v i.succ - v i.castSucc) :
    ∑ i, a i = v (Fin.last k) - v 0 := by
  simp_rw [ha, Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ v).symm.trans (Fin.sum_univ_castSucc v)
  linear_combination h

/-- Exact forms contribute zero on component cycles. -/
theorem closed_primitive {k : ℕ} (v : Fin (k + 1) → ℂ) (a : Fin k → ℂ)
    (ha : ∀ i, a i = v i.succ - v i.castSucc) (hv : v (Fin.last k) = v 0) :
    ∑ i, a i = 0 := by
  rw [sum_primitive v a ha, hv, sub_self]

/-- For a self-node with incidence x⁺ − x⁻, follow C from the plus branch
to the minus branch and then cross back. On an exact column the endpoint
terms leave the incidence entry minus the difference of branch values. -/
theorem self_node_entry {k : ℕ} (v : Fin (k + 1) → ℂ) (a : Fin k → ℂ)
    (ha : ∀ i, a i = v i.succ - v i.castSucc)
    {p plus minus : ℂ} (hp : p = (minus - v (Fin.last k)) + (v 0 - plus)) (y : ℂ) :
    (∑ i, a i) + p + y = y + minus - plus := by
  rw [sum_primitive v a ha, hp]
  ring

/-- In a graph cycle cross from C to J at P, follow J to Q, and return
to C at Q. The two crossing terms are evaluated by `finitePart_endpoints`
in the C-to-J orientation. The last two terms are the incidence cochain.
For literal plane forms they vanish. The expression on the right uses
the full path on C and the corrected jump of C2.16a. -/
theorem graph_entry {k : ℕ} (v : Fin (k + 1) → ℂ) (a : Fin k → ℂ)
    (ha : ∀ i, a i = v i.succ - v i.castSucc)
    {p q cp cq jp jq : ℂ}
    (hp : p = cp + (v 0 - jp)) (hq : q = cq + (v (Fin.last k) - jq))
    (c yP yQ : ℂ) :
    c + p + (∑ i, a i) - q + (yQ - yP) =
      (c + cp - cq) + (yQ - yP + jq - jp) := by
  rw [hp, hq, sum_primitive v a ha]
  ring

/-- For a globally exact form on C as well, the cycle reads just the jump
between the two branches at each node. -/
theorem exact_graph_entry {k l : ℕ} (u : Fin (k + 1) → ℂ) (a : Fin k → ℂ)
    (v : Fin (l + 1) → ℂ) (b : Fin l → ℂ)
    (ha : ∀ i, a i = u i.succ - u i.castSucc)
    (hb : ∀ i, b i = v i.succ - v i.castSucc)
    {p q cp cq jp jq : ℂ}
    (hp : p = (cp - u (Fin.last k)) + (v 0 - jp))
    (hq : q = (cq - u 0) + (v (Fin.last l) - jq))
    (yP yQ : ℂ) :
    (∑ i, a i) + p + (∑ i, b i) - q + (yQ - yP) =
      (yQ + jq - cq) - (yP + jp - cp) := by
  rw [graph_entry v b hb hp hq, sum_primitive u a ha]
  ring

end SectionConjecture.LogBound.PlaneAnchor.Node
