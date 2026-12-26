import SectionConjecture.LogBound.InternalSheets.GateEndpoints
import SectionConjecture.LogBound.MarkedCharts.ArcEvaluation

/-!
# The common coordinates of an internal row

Lemma 22.4, addendum Proposition 42 and trchoice 46–60. The independent substitution arguments
in Proof-Displacement §§2–4 evaluate at the ordinary coordinates of
the actual row. Equal depths and the powered phases identify the
perturbation in `SignedSamples.fibre_of_gates`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open FullRows PriceRows SignedSamples RowLaws Trace
open scoped Classical

private theorem tint_pow_at {L : Type} (e : L → ℕ+) (S : L → ℝ) (z : L → Circle) (l : L) :
    tint e S z l ^ (e l : ℕ) = (Real.exp (-S l) : ℂ) * ((z l ^ (e l : ℕ) : Circle) : ℂ) := by
  have he : ((e l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (e l).pos.ne'
  rw [Puiseux.tint, mul_pow, ← Complex.ofReal_pow, Puiseux.rad, ← Real.exp_nat_mul,
    ← neg_div, mul_div_cancel₀ _ he, ← Circle.coe_pow]

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n g : ℕ} {q : ℝ} {c : Parameters} {ι : Type}
  (m : MarkedRows hk b j n q (c.ordinary + c.privateDim))
  (slots : TraceRows.Slots c g) (wind : TraceRows.Winding g)
  (outer : slots.Outer b) (a : ι) (t : UnitAddTorus (Fin g))

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

/-- Taking the root order as a power recovers the depth of the independent
coordinate. This computation applies to both the arc and the common row. -/
theorem powered_angle (z : m.L → Circle) (axis : Fin g → m.L) (K : ℝ)
    (hdepth : ∀ i, m.S (axis i) = K) (θ : Fin g → ℝ)
    (hphase : ∀ i, z (axis i) ^ (m.e (axis i) : ℕ) = Circle.exp (θ i)) :
    (fun i => tint m.e m.S z (axis i) ^ (m.e (axis i) : ℕ)) = Trace.angle K θ := by
  funext i
  rw [tint_pow_at, hdepth i, hphase i]
  simp [Trace.angle, torusMap, Circle.coe_exp]

/-- At the arc endpoint the phases may vary freely. Its compact bound only
requires a common depth, with no restriction on the choice of ordinary slots. -/
theorem exists_powered_angle (z : m.L → Circle) (axis : Fin g → m.L) (K : ℝ)
    (hdepth : ∀ i, m.S (axis i) = K) :
    ∃ θ, (fun i => tint m.e m.S z (axis i) ^ (m.e (axis i) : ℕ)) = Trace.angle K θ :=
  ⟨_, powered_angle m z axis K hdepth
    (fun i => TraceRows.angle (z (axis i) ^ (m.e (axis i) : ℕ)))
    fun _ => (TraceRows.exp_angle _).symm⟩

/-- The powered independent arguments in the two substitutions of H7 evaluate
to the indicated coordinates, for arbitrary choices of the other variables. -/
theorem eval_independent_powers {Z : Type} [Fintype Z] (φ : Z ↪ m.L) (axis : Fin g → Z)
    (σ : qbar →+* ℂ) (arg : Fin g → Puiseux m.L qbar)
    (harg : ∀ i, arg i = Puiseux.rename φ (MarkedCharts.sew Z qbar
      (MvPowerSeries.X (axis i) ^ (m.e (φ (axis i)) : ℕ)))) (z : m.L → Circle) :
    (fun i => eval σ (tint m.e m.S z) (arg i)) =
      fun i => tint m.e m.S z (φ (axis i)) ^ (m.e (φ (axis i)) : ℕ) := by
  funext i
  rw [harg i, eval_rename, MvPowerSeries.X_pow_eq, MarkedCharts.sew_monomial,
    eval_single, MarkedCharts.Sew.mon_extend_single, map_one, one_mul, Function.comp_apply]

/-- The selected variables of a marked row give the common perturbation torus
of Lemma 22.4 in ordinary coordinates. The phase equality is for the powers
that occur in the independent substitution arguments of Proof-Displacement §2. -/
theorem common_angle_of_row_depths (axis : Fin g → m.L) (K : ℝ)
    (hdepth : ∀ i, m.S (axis i) = K)
    (hphase : ∀ i, (palette m (slots.recover b (outer, a, t))).2 (axis i) ^
      (m.e (axis i) : ℕ) = Circle.exp (wind.radians t i)) :
    (fun i => tint m.e m.S (palette m (slots.recover b (outer, a, t))).2 (axis i) ^
      (m.e (axis i) : ℕ)) = Trace.angle K (wind.radians t) :=
  powered_angle m _ axis K hdepth _ hphase

end
end SectionConjecture.LogBound.InternalSheets
