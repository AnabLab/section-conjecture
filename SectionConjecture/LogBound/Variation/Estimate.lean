import SectionConjecture.LogBound.Variation.Filtration

/-!
# The grid field estimate of [A, G.12]

Erratum A-1, step 1 and [A, lines 13471–13490].
Use the exact Vec.FieldEstimate statement from the pinned
OrbitSpeed/GridFields module.
-/

namespace SectionConjecture.LogBound.Variation

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec Schanuel Schanuel.MovingFlags Schanuel.CAT LimitStates
open SurfaceMetric MumfordTate.Spec MumfordTate.H.VHS
open Filter Topology
open scoped UpperHalfPlane

variable [Digit] {α : Type} {B : Batch α} {t : Therm} {P : PairGauge}
  {K : LogScale B.U} {N : ℕ} {W : Square B t} {T : Filter α}

local instance : Vec.Variations := Vec.Variations.holds

omit [Digit] in
/-- Absorb the rank and Schwarz constants in a single
exponential envelope valid at every scale of height at least one. -/
theorem exponent {d : ℕ} {c C k : ℝ} (hC : 0 < C) (hk : 1 ≤ k) :
    C * ((d : ℝ) ^ 2 * Real.exp (c * k)) ≤
      Real.exp ((C * (d : ℝ) ^ 2 + c) * k) := by
  rw [← mul_assoc, add_mul, Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (le_mul_of_one_le_right (by positivity) hk).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

variable [∀ i, (B.arena i).FlagInterpolation] [∀ i, (B.arena i).Fold]
  [∀ i, (B.arena i).Spry]

/-- The rate is independent of both the surface and the
variation. The two filters in the pinned statement are kept
separate. The little-oh estimate always uses B.U. -/
theorem coefficients (hP : Vec.Matches P) (h : LineBudget P K N W T) (d : ℕ) :
    ∃ (C : ℝ) (e : α → ℝ), 0 < C ∧ (∀ i, 0 ≤ e i) ∧
      Tendsto (fun k => e k / (Real.log (K.height k) / K.height k)) B.U (𝓝 0) ∧
      ∀ᶠ k in T, FieldBudget N W d k (Real.exp (C * K.height k)) (e k) := by
  obtain ⟨c, hc, hp⟩ := pairs h
  obtain ⟨C, hC, hv⟩ := Variations.uniform d
  refine ⟨C * (d : ℝ) ^ 2 + c, fun k => C * energy P N W k, by positivity,
    fun _ => mul_nonneg hC.le (energy_nonneg ..), ?_, ?_⟩
  · simpa only [mul_zero, mul_div_assoc] using (energy_small h).const_mul C
  · filter_upwards [hp, h.height] with k hk hk'
    exact budget hk hv hP (exponent hC hk')

omit [Digit] in
/-- **[A, Theorem G.12].** The full pinned specification for
fields on all common bands. No hypothesis about generation of
the full matrix algebra by monodromy is used. -/
theorem fieldEstimate : Vec.FieldEstimate := by
  intro digit α B _ _ _ t P hP K N W T h d
  obtain ⟨C, e, hC, -, small, estimate⟩ := coefficients hP h d
  exact ⟨C, e, hC, small, estimate⟩

end
end SectionConjecture.LogBound.Variation
