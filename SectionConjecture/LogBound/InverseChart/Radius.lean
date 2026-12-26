import SectionConjecture.LogBound.InverseChart.Majorant
import SectionConjecture.LogBound.InverseChart.RegularMass
import SectionConjecture.LogBound.InverseChart.ArithmeticChart

/-!
# A common radius for the prescribed functions

Trperiod 779–795. At each absolute value, choose the bound on the
unknowns first, then the radius of the polydisk in the scaled
parameters. One choice works for the entire finite family.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPowerSeries

private theorem small_factor {ι : Type} [Finite ι] (a : ι → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, a i * δ ≤ 1 := by
  obtain ⟨B, hB⟩ := Finite.exists_le a
  have h : 1 ≤ max 1 B := le_max_left ..
  have hp : 0 < max 1 B := zero_lt_one.trans_le h
  refine ⟨(max 1 B)⁻¹, inv_pos.mpr hp, inv_le_one_of_one_le₀ h, fun i => ?_⟩
  exact (mul_inv_le_iff₀ hp).mpr (by rw [one_mul]; exact (hB i).trans (le_max_right ..))

variable {k R σ ι : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Fintype σ] [Finite ι] {q : R →ₐ[k] k} {u : σ → R} {b : Parameters q u}
  {l : ι → Regular q} (v : AbsoluteValue k ℝ) (D : ArithmeticChart b l)
  {f : R →ₐ[k] b.Series} (hf : b.IsInverse f)

include D hf in
/-- A positive radius sufficient even after scaling the inputs. -/
theorem ArithmeticChart.radius (a : k) :
    let g := (scale b.J a).comp f
    ∃ r : ℝ, 0 < r ∧ ∀ i, ∀ y : b.Series, g (l i).den * y = g (l i).num →
      ∀ n, mass v r n (y - C (l i).centre) ≤ 1 := by
  intro g
  let cost : σ ⊕ ι → ℝ := Sum.elim (System.cost v D.system)
    (fun i => Regular.Formula.cost v (D.formula i))
  obtain ⟨δ, hδ, hd, hc⟩ := small_factor cost
  have ha := v.nonneg a
  let r := δ ^ 2 / (v a + 1)
  have hr : 0 < r := by unfold r; positivity
  have hg : ∀ x, constantCoeff (g x) = q x := fun x =>
    (scale_constant _ _).trans (hf.origin x)
  have hx (n : ℕ) (j : b.J) : mass v r n (g (b.coord j)) ≤ δ ^ 2 := by
    rw [show g (b.coord j) = a • X j by
      rw [show g (b.coord j) = scale b.J a (f (b.coord j)) from rfl, Parameters.coord,
        hf.parameter, scale_X], mass_smul]
    refine (mul_le_mul_of_nonneg_left (mass_X v hr.le n j) ha).trans ?_
    unfold r
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg δ]
  have hy (n : ℕ) (i : σ) : mass v r n (g (shift q u i)) ≤ δ :=
    (D.solves.map g).majorant v (fun j => (hg _).trans (shift_zero q u j))
      hr.le hδ.le hd hx (fun j => hc (.inl j)) n i
  exact ⟨r, hr, fun i y h n => Regular.Formula.mass_le v (D.formula i)
    hr.le hd (hc (.inr i)) hg hy h n⟩

end
end SectionConjecture.LogBound.InverseChart
