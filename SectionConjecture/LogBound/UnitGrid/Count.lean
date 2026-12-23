import SectionConjecture.LogBound.UnitGrid.Interpolation

/-!
# Counting bad cells for a normalized tensor score

Lemma 23.3 and the polynomial truncation step of Lemma 23.4.
The score may depend on the hub position and the tensor format.
Only its sum bound is used after controlling the disks.
-/

open Filter Topology MvPolynomial

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

variable {p b L : ℕ} [Fact p.Prime]

/-- A polynomial test at one power and hub position. Exponentiate
the functional divided by its width and normalize by a nonzero
evaluation. The estimate on a bad disk includes the cost of rescaling
by any scalar with the interpolation bound. -/
structure Test (g : Grid p b L) where
  D : ℕ
  m : ℕ
  pos : 0 < m
  n : ℕ
  F : Fin n → MvPolynomial (Fin b) ℂ_[p]
  degree : ∀ j, (F j).totalDegree ≤ D
  score : (Fin n → ℂ_[p]) → ℝ
  subadd : ∀ (r : ℕ) (w : Fin r → Fin n → ℂ_[p]), score (∑ i, w i) ≤ ∑ i, score (w i)
  x : Fin b → ℂ_[p]
  unit : ∀ i, ‖x i‖ = 1
  peak : 1 ≤ score (fun j => eval x (F j))
  ρ : ℂ_[p]
  radius : 0 < ‖ρ‖ ∧ ‖ρ‖ < 1
  bad : Finset (Cell b L)
  small : ∀ z ∈ bad, ∀ y : Fin b → ℂ_[p], (∀ i, ‖y i - g.axes i (z i)‖ = ‖ρ‖) →
    ∀ c : ℂ_[p], ‖c‖ * ‖ρ‖ ^ m ≤ 1 →
    score (fun j => c * eval y (F j)) ≤ 1 / (terms b D + 1 : ℝ)

namespace Test

variable {g : Grid p b L} (t : Test g)

/-- A constant multiplicity on the bad cells suffices for
simultaneous avoidance. The width does not enter the count. -/
theorem count : t.bad.card * t.m ≤ t.D * L ^ (b - 1) := by
  by_contra! h
  obtain ⟨n, z, y, c, hn, hz, hy, hc, hf⟩ :=
    g.interpolate t.bad t.m t.D h t.x t.unit t.ρ t.radius.1 t.radius.2
  let w (i : Fin n) (j : Fin t.n) := c i * eval (y i) (t.F j)
  have he : (fun j => eval t.x (t.F j)) = ∑ i, w i := by
    funext j
    rw [Finset.sum_apply]
    exact hf _ (t.degree j)
  apply (lt_irrefl (1 : ℝ))
  calc
    _ ≤ t.score (∑ i, w i) := he ▸ t.peak
    _ ≤ ∑ i, t.score (w i) := t.subadd n w
    _ ≤ ∑ _i : Fin n, 1 / (terms b t.D + 1 : ℝ) :=
        Finset.sum_le_sum fun i _ => t.small _ (hz i) _ (hy i) _ (hc i)
    _ = (n : ℝ) / (terms b t.D + 1) := by
      simp [div_eq_mul_inv]
    _ < 1 := by
      rw [div_lt_one (by positivity)]
      exact lt_add_of_le_of_pos (by exact_mod_cast hn) zero_lt_one

/-- Union bounds can use this integral quota without rounding up. -/
def quota := t.D * L ^ (b - 1) / t.m

theorem card_le : t.bad.card ≤ t.quota := (Nat.le_div_iff_mul_le t.pos).mpr t.count

end Test

end
end SectionConjecture.LogBound.UnitGrid
