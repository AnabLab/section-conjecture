import SectionConjecture.LogBound.LegendreBlock.Variation
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.UniformSeeds

/-!
# Coefficient growth on a boundary chart

The charge controls all affine coordinates and both denominators.
Consequently a single moderate coefficient gives the upper bound
required of a constant family of period variations.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients Transport HodgeMetric
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
    (B : BoundaryPair E ι) (p : Placement B.U)

def growth : Growth p.X where
  base x := charge B (B.open.coord (B.U.loc (p.f x)))
  two x := by
    unfold charge mass
    exact ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))

theorem marks : (growth B p).marks p.f := by
  intro a
  induction a using B.open.induction with
  | base k =>
    exact (Growth.const (g := growth B p) (algebraMap E ℂ k)).congr
      fun x => ((B.U.loc (p.f x)).commutes k).symm
  | X i =>
    refine ⟨1, fun x => ?_⟩
    rw [pow_one]
    let v := B.open.coord (B.U.loc (p.f x))
    change ‖v i‖ ≤ charge B v
    unfold charge mass
    linarith [norm_le_pi_norm v i, inv_nonneg.mpr (norm_nonneg (B.eval v)),
      inv_nonneg.mpr (norm_nonneg (v none))]
  | add a b ha hb =>
    exact (ha.add hb).congr fun _ => (map_add _ _ _).symm
  | mul a b ha hb =>
    exact (ha.mul hb).congr fun _ => (map_mul _ _ _).symm
  | inv =>
    refine ⟨2, fun x => ?_⟩
    let v := B.open.coord (B.U.loc (p.f x))
    change ‖B.U.loc (p.f x) B.open.inv‖ ≤ charge B v ^ 2
    rw [B.open.apply_inv, B.eval_open, norm_inv, norm_mul, mul_inv, sq]
    have h : 0 ≤ ‖B.eval v‖⁻¹ := by positivity
    have k : 0 ≤ ‖v none‖⁻¹ := by positivity
    have a : ‖B.eval v‖⁻¹ ≤ charge B v := by unfold charge mass; linarith [norm_nonneg v]
    have b : ‖v none‖⁻¹ ≤ charge B v := by unfold charge mass; linarith [norm_nonneg v]
    exact mul_le_mul a b k (h.trans a)

variable {B} {n : Type} [Fintype n] [DecidableEq n]

/-- The index is constant. Take one bound for the finitely many
matrix entries, using the elementwise norm of the metric estimate. -/
theorem moderate (V : PeriodVariation B n) (h : Coefficients.Moderate V.P) :
    HodgeMetric.Moderate (n := fun _ => .of n) (B := B) (fun _ => V) := by
  intro p
  let g := growth B p
  have entry := (h p.f p.cont p.sa g (marks B p)).1
  choose N bound using entry
  let d := Finset.univ.sup fun i => Finset.univ.sup (N i)
  refine ⟨.const d, fun _ x => ?_⟩
  apply Matrix.norm_le_iff (pow_nonneg (g.nonneg x) d) |>.mpr
  intro i j
  exact (bound i j x).trans (pow_le_pow_right₀ (g.one x)
    ((Finset.le_sup (f := N i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i => Finset.univ.sup (N i)) (Finset.mem_univ i))))

open FlagGeneration.GrowthBounds

variable [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n}

/-- A single good variation with a moderate comparison and spanning
calibration loops gives a constant family for the cusp estimate. -/
theorem uniform (c : BoundaryVariation b V) (hv : V.Good) (h : Coefficients.Moderate V.P)
    {G : VariationBase B} (gen : G.Generates V.toArithmeticSystem) :
    UniformPeriod (n := fun _ => .of n) (V := fun _ => V) G (fun _ => c) where
  good _ := hv
  generates _ := gen
  shift x y e := by
    obtain ⟨q,hq⟩ := HeightBound.exists_height (V.shift x y e).val
    exact ⟨.const q, fun _ => hq⟩
  prices := by
    obtain ⟨q,hq⟩ := HeightBound.exists_height (Fintype.card n, V.w, V.pairing.L, V.J, V.ω)
    exact ⟨.const q, fun _ => hq⟩
  upper := moderate V h
  audit := by
    let y := B.D.zero
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖(c.P y).val‖) (by norm_num : (1:ℝ) < 2)
    refine ⟨y, .const k, fun _ hn => ?_⟩
    have : Nonempty n := hn
    exact (div_le_iff₀ (norm_pos_iff.mpr (c.P y).ne_zero)).mp hk.le

end
end SectionConjecture.LogBound.LegendreBlock
