import SectionConjecture.LogBound.Hubs.Operator
import SectionConjecture.LogBound.UnitGrid.Units

/-!
# Polynomial approximation at a prescribed point

The unit-torus application after Corollary 23.5 (`cor:orduse`)
has a right inverse at every tuple. Before taking powers we can
approximate a row at fixed tolerance, with exact agreement at
one prescribed tuple. A single correction, after clearing
denominators by a polynomial of unit norm, suffices. The degree
bound must precede the choice of the tuple.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.ThermalPrice PadicSchanuel.LocalWeights
open Tensor Tensor.Flat UltrametricAbsoluteValue
open scoped Matrix

open UnitGrid MvPolynomial

variable {p b : ℕ} [Fact p.Prime] {D X : Type}

/-- Coordinates of a tuple of units. -/
def coords (x : Torus p b) : Fin b → ℂ_[p] := fun i => (x i).val

/-- Uniform polynomial approximation after clearing denominators.
The multiplier has norm 1 everywhere on the torus. -/
def Approximable (T : Torus p b → Matrix D X ℂ_[p]) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (r : MvPolynomial (Fin b) ℂ_[p])
    (F : D × X → MvPolynomial (Fin b) ℂ_[p]) (S : Torus p b → Matrix D X ℂ_[p]),
      (∀ z, ‖eval (coords z) r‖ = 1) ∧
      (∀ z, (fun i => eval (coords z) (F i)) = eval (coords z) r • vec (S z)) ∧
      ∀ z, EntrywiseNormBound (S z - T z) δ

/-- Correct the polynomial by the discrepancy at the prescribed
point. In an ultrametric field this costs no additional error. -/
theorem Approximable.match_at [Fintype D] [Fintype X] {T : Torus p b → Matrix D X ℂ_[p]}
    (ha : Approximable T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ x : Torus p b, ∃ (r : MvPolynomial (Fin b) ℂ_[p])
      (F : D × X → MvPolynomial (Fin b) ℂ_[p]) (S : Torus p b → Matrix D X ℂ_[p]),
        (∀ i, (F i).totalDegree ≤ n) ∧ (∀ z, ‖eval (coords z) r‖ = 1) ∧
        (∀ z, (fun i => eval (coords z) (F i)) = eval (coords z) r • vec (S z)) ∧
        S x = T x ∧ ∀ z, EntrywiseNormBound (S z - T z) δ := by
  classical
  obtain ⟨r, F, S, hr, he, hs⟩ := ha δ hδ
  let n := max (Finset.univ.sup fun i => (F i).totalDegree) r.totalDegree
  refine ⟨n, fun x => ?_⟩
  let E := T x - S x
  refine ⟨r, fun i => F i + r * MvPolynomial.C (vec E i), fun z => S z + E,
    ?_, hr, ?_, by simp [E], ?_⟩
  · intro i
    refine (totalDegree_add _ _).trans (max_le_max ?_ ?_)
    · exact Finset.le_sup (f := fun j => (F j).totalDegree) (Finset.mem_univ i)
    · exact (totalDegree_mul _ _).trans (by simp)
  · intro z
    funext i
    have h := congrFun (he z) i
    simp only [map_add, map_mul, eval_C, h, Pi.smul_apply, smul_eq_mul]
    simp [vec, mul_add]
  · intro z
    have hE : EntrywiseNormBound E δ := by
      refine ⟨hδ.le, fun i j => ?_⟩
      change ‖T x i j - S x i j‖ ≤ δ
      rw [norm_sub_rev]
      exact (hs x).2 i j
    rw [add_sub_right_comm]
    exact (hs z).add_same hE
/-- Points on the small torus are themselves units. -/
theorem torus_disk (z : Torus p b) (y : Fin b → ℂ_[p]) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hy : ∀ i, ‖y i - (z i).val‖ = r) :
    ∃ w : Torus p b, coords w = y ∧ dist w z ≤ r := by
  have hu (i : Fin b) : ‖y i‖ = 1 := by
    have lt : ‖y i - (z i).val‖ < ‖(z i).val‖ := by rwa [hy, (z i).property]
    simpa [(z i).property] using
      (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne).trans
        (max_eq_right lt.le)
  refine ⟨fun i => ⟨y i, hu i⟩, rfl, (dist_pi_le_iff hr.le).mpr ?_⟩
  intro i
  rw [Subtype.dist_eq, dist_eq_norm]
  exact (hy i).le

/-- A common radius for comparing all values on the small tori
with the values at their centres. -/
theorem disk_radius [Fintype D] [Fintype X] {T : Torus p b → Matrix D X ℂ_[p]}
    (hu : UniformContinuous fun z => vec (T z)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℂ_[p], (0 < ‖ρ‖ ∧ ‖ρ‖ < 1) ∧ ∀ (w z : Torus p b), dist w z ≤ ‖ρ‖ →
      EntrywiseNormBound (T w - T z) δ := by
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuous_iff.mp hu δ hδ
  obtain ⟨ρ, hp, hl⟩ := NormedField.exists_norm_lt ℂ_[p] (lt_min hr zero_lt_one)
  obtain ⟨hu, hv⟩ := lt_min_iff.mp hl
  refine ⟨ρ, ⟨hp, hv⟩, fun w z hw => ⟨hδ.le, fun i j => ?_⟩⟩
  have hs := h (hw.trans_lt hu)
  rw [dist_eq_norm] at hs
  exact (norm_le_pi_norm _ (i,j)).trans hs.le

end
end SectionConjecture.LogBound.Hubs
