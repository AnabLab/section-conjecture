import SectionConjecture.LogBound.GridInputs.Thermal

/-!
# Uniform cost per edge of the Hodge grid

[A, §§G.1–2, G.7] and the low row in [S].
Bound the four interpolation errors by one multiple of H + 1,
without choosing the grid or the thermal input. In particular
the low row uses the X component at the lower output.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric Vec

local instance : Vec.Meter := Vec.Meter.holds
local instance : Vec.Laws := Vec.Laws.holds
local instance : Vec.Diamonds := Vec.Diamonds.holds

/-- One constant covering dilation, shear and all four sides of a
normalized comparator. Its argument bounds dilation. -/
def fee (b : ℝ) : ℝ := 1000 * (b ^ 2 + 1)

/-- A uniform allowance for a normalized move. -/
theorem fee_min (b : ℝ) : 4 ≤ fee b := by
  unfold fee
  linarith [sq_nonneg b]

/-- The same constant absorbs the diagonal displacement. -/
theorem twice (b : ℝ) : 2 * b ≤ fee b := by
  unfold fee
  nlinarith [sq_nonneg (b - 1)]

/-- Cost of any one output for a nonnegative elliptic energy. -/
theorem price (b : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    1000 * (h + b ^ 2) ≤ fee b * (h + 1) := by
  unfold fee
  linarith [mul_nonneg hh (sq_nonneg b)]

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
  {P : PairGauge} {t : Therm} {x y : Grid.Site A t}

omit [A.FlagInterpolation] [A.Fold] [A.Spry] in
/-- Enlarging the interpolation allowance preserves the actual
circle used for the test. -/
theorem enlarge {s : Bool} {R d D : ℝ} (h : x.Interpolates s y R d 1) (hle : d ≤ D) :
    x.Interpolates s y R D 1 := by
  intro f hf hi
  obtain ⟨u, he, hw⟩ := h f hf hi
  exact ⟨u, he, hw.trans hle⟩

/-- Cost at the low end, with both directions of interpolation
covered by the comparison at the second input. -/
theorem low (hP : Vec.Matches P) (h : Vec.Edge x y) {b : ℝ} (hy : DilationSpeedBound y b) :
    P.X (x.normalizedLow y) y ≤ fee b * (P.H x y + 1) := by
  have v := (Vec.Diamonds.atA hP).other h hy
  have hy' : 0 ≤ P.Y (x.normalizedLow y) y :=
    (Vec.Meter.atA hP).psd v.lo_edge 0 1
  exact (le_add_of_nonneg_right hy').trans
    (v.lo_XY.trans (price b ((Vec.Meter.atA hP).nonneg (edge_arc h))))

/-- Both normalized outputs preserve the upper bound on the total
elliptic energy for parallel input pairs. -/
theorem parallel (hP : Vec.Matches P) {u v : Grid.Site A t}
    (h : Vec.Edge x u) (g : Vec.Edge y v) (high : Bool) :
    P.H (Grid.output high x y) (Grid.output high u v) ≤ P.H x u + P.H y v := by
  have p := (Vec.Laws.atA hP).compare (edge_arc h) (edge_arc g) true
  obtain ⟨l, r⟩ := Vec.Laws.domains.edge.compare h g true
  simp only [Vec.up, Vec.down, ite_true] at l r p
  cases high <;> simp only [Grid.output, Bool.false_eq_true, ite_false, ite_true]
  · exact (le_add_of_nonneg_right ((Vec.Meter.atA hP).nonneg (edge_arc r))).trans p
  · exact (le_add_of_nonneg_left ((Vec.Meter.atA hP).nonneg (edge_arc l))).trans p

/-- The four disks have the required orientations, with a common
error independent of the inputs. -/
theorem four (hP : Vec.Matches P) (h : Vec.Edge x y) {b : ℝ}
    (hx : DilationSpeedBound x b) (hy : DilationSpeedBound y b)
    {R C : ℝ} (hc : 0 ≤ C)
    (flat : ∀ {u v : Grid.Site A t}, Vec.Edge u v →
      u.Interpolates true v R (C * P.X u v) 1 ∧ v.Interpolates false u R (C * P.Y u v) 1) :
    let lo := x.normalizedLow y
    let hi := x.normalizedHigh y
    let ε := C * fee b * (P.H x y + 1)
    lo.Interpolates true y R ε 1 ∧ x.Interpolates true hi R ε 1 ∧
      lo.Interpolates false x R ε 1 ∧ y.Interpolates false hi R ε 1 := by
  have d := (Vec.Diamonds.atA hP).diamond' h hx
  have e := (Vec.Diamonds.atA hP).other h hy
  have side {u v : Grid.Site A t} (hu : Vec.Edge u v)
      (hl : P.X u v + P.Y u v ≤ 1000 * (P.H x y + b^2)) :
      let q := C * fee b * (P.H x y + 1)
      u.Interpolates true v R q 1 ∧ v.Interpolates false u R q 1 := by
    have hm := Vec.Meter.atA (A := A) (t := t) hP
    have hk := hl.trans (price b (hm.nonneg (edge_arc h)))
    obtain ⟨r, s⟩ := flat hu
    refine ⟨enlarge r ?_, enlarge s ?_⟩
    · rw [mul_assoc C (fee b)]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
        (show 0 ≤ P.Y u v from hm.psd hu 0 1)).trans hk) hc
    · rw [mul_assoc C (fee b)]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left
        (show 0 ≤ P.X u v from hm.psd hu 1 0)).trans hk) hc
  exact ⟨(side e.lo_edge e.lo_XY).1, (side d.hi_edge d.hi_XY).1,
    (side d.lo_edge d.lo_XY).2, (side e.hi_edge e.hi_XY).2⟩

end
end SectionConjecture.LogBound.GridInputs
