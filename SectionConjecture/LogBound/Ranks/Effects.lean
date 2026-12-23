import SectionConjecture.LogBound.Ranks.Rows

/-!
# Induced flags for the lower rows of Lemma 17.1 (`lem:table`)

For a lower bound one can pay for a containing space, order by
order. This applies to each lift before averaging. No simultaneous
frame is needed here.
-/

namespace SectionConjecture.LogBound.Ranks

open Module

noncomputable section

variable {h d R : ℕ} {α : Type}

/-- Spaces of jet effects after division by the invertible common
multiplier. A choice of larger containing spaces is also allowed. -/
abbrev Effects (b : Costs h d R) := ∀ i : Fin R, Submodule ℂ (b.jets i).V

/-- Sum of the charged dimensions over all active steps. -/
def Effects.total {b : Costs h d R} (e : Effects b) : ℝ :=
  ∑ i, (finrank ℂ (e i) : ℝ)

/-- Induced-flag inequalities of §17 before estimating three ranks.
The conditions on G separate membership in joint jets from vanishing
on the arc (`eq:graphlog`). -/
structure Induced (a : Readings h d α) (b : Costs h d R) (η : ℝ) where
  point : Effects b
  arc : Effects b
  parameter : Effects b
  point_le : ∀ i, point i ≤ (b.jets i).point
  joint : ∀ i, arc i ≤ (b.jets i).both
  graph : ∀ i, ∀ v ∈ arc i, (b.jets i).arc v = 0
  parameter_le : ∀ i, parameter i ≤ (b.jets i).time
  PI : b.base + b.full η + b.eqs - 2 * η * point.total ≤ a.m (a.U 0)
  pcC : b.base + 2 * b.L - 2 * η * R ≤ a.m a.pcC
  G : b.base + b.hyperplane η + b.eqs + b.X - 2 * η * arc.total ≤ a.arcG
  CXO : b.L + b.X + b.out ≤ a.cxo
  CN : b.L + b.X - 2 * η * parameter.total ≤ a.arcCN

/-- Lemma 17.1 (`lem:table`), the three rank upper bounds used
for induced flags. Apply `Submodule.finrank_mono` term by term.
For G intersect `joint` with the kernel given by `graph`. The
minus sign on the active charges requires η ≥ 0. -/
theorem Induced.lower {a : Readings h d α} {b : Costs h d R} {η : ℝ}
    (s : Induced a b η) (he : 0 ≤ η) : Lower a b η := by
  have charge {e f : Effects b} (hle : ∀ i, e i ≤ f i) :
      2 * η * e.total ≤ 2 * η * f.total := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (Submodule.finrank_mono (hle i))
  have arc_le : ∀ i, s.arc i ≤ (b.jets i).vanish := fun i =>
    le_inf (s.joint i) fun v hv => LinearMap.mem_ker.mpr (s.graph i v hv)
  exact ⟨(sub_le_sub_left (charge s.point_le) _).trans s.PI, s.pcC,
    (sub_le_sub_left (charge arc_le) _).trans s.G, s.CXO,
    (sub_le_sub_left (charge s.parameter_le) _).trans s.CN⟩

end
end SectionConjecture.LogBound.Ranks
