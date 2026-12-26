import SectionConjecture.LogBound.CurveAnchor.Projection

/-!
# Marked periods on a logarithmic strip

In C2.14–15 the base point of the face may vary in the auxiliary affine
coordinates as well as on the original base. We use a chart `X` at one
such point. The chart includes the transverse coordinate `w`. The same
regular factor works on every sheet and every approach to that point.
The chosen marks need only realize the periods pointwise.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Type*} [TopologicalSpace X]

/-- Local data from the marked period expansion. The location condition
identifies sheets over the same point of the smooth family. The value
`U x` is fixed before choosing any path. -/
structure MarkedStrip (V : Panel 2 H n) (x : X) (w : X → ℂ) where
  mark : X → ℂ → H.Mark
  N : Matrix n n ℚ
  square : N * N = 0
  U : X → Matrix n n ℂ
  unit : IsUnit (U x)
  regular : ∀ᶠ y in 𝓝 x, ContinuousAt U y
  loc : ∀ᶠ y in 𝓝 x, ∀ z, Puiseux.q z = w y →
    H.loc (mark y z) = H.loc (mark y (z + 1))
  period : ∀ᶠ y in 𝓝 x, ∀ z, Puiseux.q z = w y →
    (V.P (mark y z)).val = (1 + z • N.map (algebraMap ℚ ℂ)) * U y

namespace MarkedStrip

/-- Use the entrywise analytic factor from the period calculation on a face.
The period formula need only hold for logarithms on the punctured chart.
All the chosen matrices and marks are retained definitionally. -/
def ofExpansion {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {V : Panel 2 H n} {x : Y} {w : Y → ℂ}
    (s : Y → ℂ → H.Mark) (N : Matrix n n ℚ) (hN : N * N = 0)
    (U : Y → Matrix n n ℂ) (hu : IsUnit (U x))
    (ha : ∀ i j, AnalyticAt ℂ (fun y => U y i j) x)
    (hl : ∀ᶠ y in 𝓝 x, ∀ z, Puiseux.q z = w y →
      H.loc (s y z) = H.loc (s y (z + 1)))
    (hp : ∀ᶠ y in 𝓝 x, ∀ z, Puiseux.q z = w y →
      (V.P (s y z)).val = (1 + z • N.map (algebraMap ℚ ℂ)) * U y) :
    MarkedStrip V x w where
  mark := s
  N := N
  square := hN
  U := U
  unit := hu
  regular := by
    have h : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun t => U t i j) y :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => (ha i j).eventually_analyticAt
    filter_upwards [h] with y hy
    exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hy i j).continuousAt
  loc := hl
  period := hp

variable {V : Panel 2 H n} {x : X} {w : X → ℂ} (S : MarkedStrip V x w)

/-- The same square-zero logarithm in complex coordinates. -/
theorem square_map :
    S.N.map (algebraMap ℚ ℂ) * S.N.map (algebraMap ℚ ℂ) = 0 := by
  rw [← Matrix.map_mul, S.square, Matrix.map_zero _ (map_zero _)]

/-- Positive continuation changes the actual Betti marking by `1 + N`.
No choice of a continuous lift or of a preferred logarithm is required. -/
theorem positive_turn : ∀ᶠ y in 𝓝 x, ∀ z, Puiseux.q z = w y →
    ∃ e, (V.shift (S.mark y z) (S.mark y (z + 1)) e).val = 1 + S.N := by
  filter_upwards [S.loc, S.period] with y hl hp
  intro z hz
  let e := hl z hz
  refine ⟨e, Matrix.map_injective (algebraMap ℚ ℂ).injective ?_⟩
  dsimp only
  apply (V.P (S.mark y z)).mul_left_inj.mp
  have h := congrArg Units.val (V.P_eq _ _ e)
  change _ = (V.shift _ _ e).val.map (algebraMap ℚ ℂ) * _ at h
  rw [← h, hp _ ((Puiseux.q_add_one z).trans hz), hp z hz,
    Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
    ← Matrix.mul_assoc]
  congr 1
  rw [add_smul, one_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.add_mul, Matrix.one_mul, S.square_map, add_zero, add_comm (z • _), add_assoc]

/-- A single open set on which all the sheet formulas hold. This is
the neighbourhood to use when restricting a joining strip to the chart. -/
def domain : Set X := interior {y | ContinuousAt S.U y ∧
  ∀ z, Puiseux.q z = w y →
    (V.P (S.mark y z)).val = (1 + z • S.N.map (algebraMap ℚ ℂ)) * S.U y}

/-- The domain contains a neighbourhood of the chosen point. -/
theorem domain_mem : S.domain ∈ 𝓝 x :=
  interior_mem_nhds.mpr (S.regular.and S.period)

/-- Restriction to a path, plot or strip with a continuous logarithm
gives continuous periods, even for pointwise choices of marks. -/
theorem continuous_period {T : Type*} [TopologicalSpace T] {y : T → X} {z : T → ℂ}
    (hy : Continuous y) (hz : Continuous z) (hd : ∀ t, y t ∈ S.domain)
    (hq : ∀ t, Puiseux.q (z t) = w (y t)) :
    Continuous (fun t => (V.P (S.mark (y t) (z t))).val) := by
  have h t := interior_subset (hd t)
  have hu : Continuous (S.U ∘ y) :=
    continuous_iff_continuousAt.mpr fun t => (h t).1.comp hy.continuousAt
  exact ((continuous_const.add (hz.smul continuous_const)).matrix_mul hu).congr
    fun t => ((h t).2 _ (hq t)).symm

variable {ι : Type*} {l : Filter ι} {y : ι → X} {z : ι → ℂ}

/-- Both regular factors converge at the same point regardless of the winding. -/
theorem limits (hy : Tendsto y l (𝓝 x)) :
    Tendsto (S.U ∘ y) l (𝓝 (S.U x)) ∧
      Tendsto (fun i => (S.U (y i))⁻¹) l (𝓝 (S.U x)⁻¹) := by
  have h := S.regular.self_of_nhds.tendsto.comp hy
  have ci := continuousAt_matrix_inv (S.U x) (by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv by funext; simp]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp S.unit).ne_zero)
  exact ⟨h, ci.tendsto.comp h⟩

/-- Turning the sheet once multiplies the ray correction on the left.
This concerns the Betti change at a fixed location. Identification with
the arithmetic transport around an inertia route is a separate step. -/
theorem corrected_turn (hy : Tendsto y l (𝓝 x))
    (hq : ∀ᶠ i in l, Puiseux.q (z i) = w (y i))
    (a : ι → H.Mark) (B : GL n ℚ)
    (hb : ∀ᶠ i in l, ∃ e, V.shift (a i) (S.mark (y i) (z i)) e = B) :
    ∀ᶠ i in l, ∃ e, (V.shift (a i) (S.mark (y i) (z i + 1)) e).val = (1 + S.N) * B.val := by
  filter_upwards [hy.eventually S.positive_turn, hq, hb] with i hp hi hB
  obtain ⟨e, he⟩ := hB
  obtain ⟨d, hd⟩ := hp _ hi
  refine ⟨e.trans d, ?_⟩
  rw [V.shift_trans _ _ _ e d, Units.val_mul, hd, he]

/-- In the original ray marking, one rational correction gives the
period and inverse formulas used for comparison and growth. -/
theorem corrected (hy : Tendsto y l (𝓝 x))
    (hq : ∀ᶠ i in l, Puiseux.q (z i) = w (y i))
    (a : ι → H.Mark) (B : GL n ℚ)
    (hb : ∀ᶠ i in l, ∃ e, V.shift (a i) (S.mark (y i) (z i)) e = B) :
    let C := GeneralLinearGroup.map (algebraMap ℚ ℂ) B
    ∀ᶠ i in l, C.val * (V.P (a i)).val =
      (1 + z i • S.N.map (algebraMap ℚ ℂ)) * S.U (y i) ∧
      (V.P (a i))⁻¹.val = (S.U (y i))⁻¹ * (1 - z i • S.N.map (algebraMap ℚ ℂ)) * C.val := by
  intro C
  filter_upwards [hy.eventually S.period, hq, hb] with i hp hi hB
  obtain ⟨e, he⟩ := hB
  have eq := V.P_eq _ _ e
  rw [he] at eq
  have p := hp _ hi
  rw [eq] at p
  refine ⟨p, ?_⟩
  rw [← CurveAnchor.invert_log _ S.square_map (C * V.P (a i)) _ _ p,
    _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

end MarkedStrip
end SectionConjecture.LogBound.PlaneAnchor
