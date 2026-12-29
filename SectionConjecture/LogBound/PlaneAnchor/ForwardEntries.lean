import SectionConjecture.LogBound.PlaneAnchor.FaceValues

/-!
# The graph row in the order of the forward cylinders

Start on the line at Q, cross to the original curve, follow it from Q to P,
cross the tree edge backwards and return on the line from P to Q. Both
crossing values are supplied as forward readings, with the line first.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node

/-- Here cp and cq are the final segments on the curve, each oriented from
the node to the cut. The line primitive at Q enters with positive sign. -/
theorem forward_graph_entry {l : ℕ} (v : Fin (l + 1) → ℂ) (b : Fin l → ℂ)
    (hb : ∀ i, b i = v i.succ - v i.castSucc)
    {p q cp cq jp jq : ℂ}
    (hp : p = (jp - v 0) + cp) (hq : q = (jq - v (Fin.last l)) + cq)
    (c yP yQ : ℂ) :
    q + c - p + (∑ i, b i) + (yQ - yP) =
      (c + cq - cp) + (yQ - yP + jq - jp) := by
  have hp' : -p = -cp + (v 0 - jp) := by rw [hp]; ring
  have hq' : -q = -cq + (v (Fin.last l) - jq) := by rw [hq]; ring
  linear_combination graph_entry v b hb hp' hq' c yP yQ

/-- On an exact column the same order gives the jump at Q minus the
jump at P. The incidence part of a literal plane form is zero. -/
theorem forward_exact_graph_entry {k l : ℕ} (u : Fin (k + 1) → ℂ) (a : Fin k → ℂ)
    (v : Fin (l + 1) → ℂ) (b : Fin l → ℂ)
    (ha : ∀ i, a i = u i.succ - u i.castSucc)
    (hb : ∀ i, b i = v i.succ - v i.castSucc)
    {p q cp cq jp jq : ℂ}
    (hp : p = (jp - v 0) + (u (Fin.last k) - cp))
    (hq : q = (jq - v (Fin.last l)) + (u 0 - cq)) (yP yQ : ℂ) :
    q + (∑ i, a i) - p + (∑ i, b i) + (yQ - yP) =
      (yQ + jq - cq) - (yP + jp - cp) := by
  rw [forward_graph_entry v b hb hp hq, sum_primitive u a ha]
  ring

end SectionConjecture.LogBound.PlaneAnchor.Node
