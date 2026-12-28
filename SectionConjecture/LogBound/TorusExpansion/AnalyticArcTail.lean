import SectionConjecture.LogBound.TorusExpansion.ArcPosition

/-!
# The complex arc after a quadratic cutoff

The time root enters here only via its power. On a fixed smaller disc
the tail of every embedded series after degree ⌊k²⌋ is exponentially
small at any prescribed linear rate, uniformly in the interpolation.
-/


set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial
open OAI.NumberTheory.RankCircuits.EC InverseChart ComplexGraph

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

attribute [local instance] completedAlgebra FixedField.number

open Real

private theorem one_variable_sum {F : PowerSeries ℂ} {t : ℂ} (h : w∞.Sums F
    (fun _ => t) (w∞.sum F (fun _ => t))) :
    HasSum (fun m : ℕ => PowerSeries.coeff m F * t ^ m)
      (w∞.sum F (fun _ => t)) := by
  have hh : HasSum (fun d : Unit →₀ ℕ =>
      MvPowerSeries.coeff d F * d.prod (fun _ n => t ^ n))
      (w∞.sum F (fun _ => t)) := World.hasSum_iff_loc.mp h
  have hs := (Finsupp.uniqueEquiv ()).symm.hasSum_iff.mpr hh
  change HasSum (fun m : ℕ => MvPowerSeries.coeff (Finsupp.single () m) F *
    (Finsupp.single () m).prod (fun _ n => t ^ n)) _ at hs
  have hp (m : ℕ) : (Finsupp.single () m).prod (fun _ n => t ^ n) = t ^ m :=
    Finsupp.prod_single_index (h := fun (_ : Unit) (n : ℕ) => t ^ n) (pow_zero t)
  simp only [hp] at hs
  exact hs

private theorem tail_le {L B : ℝ} {t : ℂ} {F : PowerSeries ℂ}
    (hs : w∞.Sums F (fun _ => t) (w∞.sum F (fun _ => t)))
    (hc : ∀ m, ‖PowerSeries.coeff m F‖ ≤ exp (B + L * m))
    (ht : ‖t‖ ≤ exp (-1) * exp (-L)) (M : ℕ) :
    ‖w∞.sum F (fun _ => t) - ∑ m ∈ Finset.range M, PowerSeries.coeff m F * t ^ m‖ ≤
      exp (B - M) * (1 - exp (-1))⁻¹ := by
  have h := (hasSum_nat_add_iff' M).mpr (one_variable_sum hs)
  have hg := (hasSum_geometric_of_lt_one (exp_pos (-1)).le
    (exp_lt_one_iff.mpr (by norm_num))).mul_left (exp (B - M))
  refine h.norm_le_of_bounded hg fun n => ?_
  rw [norm_mul, norm_pow]
  refine (mul_le_mul (hc (n + M)) (pow_le_pow_left₀ (norm_nonneg _) ht _)
    (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
  exact le_of_eq (congrArg exp (by push_cast; ring))

private theorem eventual_tail (B C : ℝ) :
    ∀ᶠ x : ℝ in atTop, exp (B - (⌊x ^ 2⌋₊ + 1 : ℕ)) * (1 - exp (-1))⁻¹ ≤ exp (-(C * x)) := by
  let L := Real.log (1 - exp (-1))⁻¹
  have hp : 0 < (1 - exp (-1))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C + |B + L|)]
    with x hx hx'
  rw [← Real.exp_log hp, ← exp_add, exp_le_exp]
  have hf := Nat.lt_floor_add_one (x ^ 2)
  push_cast
  change B - _ + L ≤ _
  nlinarith [le_abs_self (B + L), mul_le_mul_of_nonneg_right hx' (zero_le_one.trans hx),
    mul_le_mul_of_nonneg_left hx (abs_nonneg (B + L))]

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k}

variable [Finite σ] [Finite ρ] [Finite τ] {R c a : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {b : Parameters l.T.origin u}
  {A : OnTower Q.ground hv hw z b a}

namespace Interpolation

theorem eventual_graph_tail (A : OnTower Q.ground hv hw z b a) (c : ℕ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ {s : l.Multiple} {d : LocalData W z I s}
      (Y : Interpolation A c d) (α : Q.ground.F →+* ℂ) (n : ℕ)
      (i : Slots σ ρ P.a ⊕ τ) {t : ℂ}, ‖t‖ ≤ exp (-1) * complexRadius Q A c →
        ‖w∞.sum (PowerSeries.map α (Y.arc n i)) (fun _ => t) -
          (PowerSeries.trunc (⌊x ^ 2⌋₊ + 1) (Y.arc n i)).eval₂ α t‖ ≤ exp (-(C * x)) := by
  filter_upwards [eventual_tail A.offset C] with x hx
  intro s d Y α n i t ht
  have hr : ‖t‖ < complexRadius Q A c := ht.trans_lt (mul_lt_of_lt_one_left
    (complexRadius_pos Q A c) (exp_lt_one_iff.mpr (by norm_num)))
  have hs := (Y.arc_coeffBound α n i).converges.hasSeries (fun _ => t) (fun _ => hr)
  have h := (tail_le hs (Y.arc_coeff α n i) ht (⌊x ^ 2⌋₊ + 1)).trans hx
  simpa only [PowerSeries.trunc_apply, Nat.Ico_zero_eq_range, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_monomial, PowerSeries.coeff_map] using h

open VolumeComparison Puiseux

/-- Each designated input moves by at most one error allowance and
one tail allowance. The same threshold works for every level. -/
theorem eventual_corrected_error (A : OnTower Q.ground hv hw z b a) (c : ℕ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ {s : l.Multiple} {d : LocalData W z I s}
      (Y : Interpolation A c d) (α : Q.ground.F →+* ℂ) (n : ℕ)
      (i : Slots σ ρ P.a ⊕ τ) {J : Type} [Fintype J] (e : J → ℕ+) (t r : J)
      (ι : qbar →+* ℂ), ι.comp Q.ground.φ = α → ∀ w : J → ℂ,
      ‖w t ^ (e t : ℕ)‖ ≤ exp (-1) * complexRadius Q A c →
      ‖w r ^ (e r : ℕ)‖ ≤ exp (-(C * x)) →
      let curr := Q.rule.increment (RationalRows.weight Complexity.lie) c A.expansion.chart
        (Y.targets n) i
      ‖eval ι w (MovingGates.Axes.corrected e t r ⌊x ^ 2⌋₊ curr) -
        value (displacement α (Y.arc n)) (fun _ => w t ^ (e t : ℕ)) i‖ ≤
        2 * exp (-(C * x)) := by
  filter_upwards [eventual_graph_tail A c C] with x hx
  intro s d Y α n i J _ e t r ι hι w ht hr curr
  have ht' : ‖w t ^ (e t : ℕ)‖ < complexRadius Q A c := ht.trans_lt
    (mul_lt_of_lt_one_left (complexRadius_pos Q A c) (exp_lt_one_iff.mpr (by norm_num)))
  have eq := Y.corrected_sub_value α n i e t r ⌊x ^ 2⌋₊ ι hι w ht'
  dsimp only at eq
  unfold curr
  rw [eq, two_mul]
  exact (norm_sub_le ..).trans (add_le_add hr (hx Y α n i ht))

end Interpolation

end
end SectionConjecture.LogBound.TorusExpansion
