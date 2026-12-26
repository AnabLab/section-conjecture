import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.UniformSeeds
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic

/-!
# Moderate growth of a period variation from moderate growth of its coefficients

The cusp estimate of one period variation (row T3 of the seed bridge, #2721) needs
`HodgeMetric.Moderate`: the period matrix `V.P` grows at most like a power of
`charge B x = mass B x + ‖x none‖⁻¹` along every semialgebraic placement. openai/math proves
growth bounds in another form, `Coefficients.Moderate`. There the period matrix and its inverse
are bounded by powers of any growth gauge `g : Coefficients.Growth X` that bounds the regular
functions along the marking (`g.marks`). It proves this for Legendre panels
(`LegendreFamily.IsLegendre.moderate`), and shows that it survives pullback, duals and changes of
basis.

This file translates between the two forms.
* `chargeGrowth f`: the gauge `charge B` along a marking `f` of the open part `B.U`.
* `chargeGrowth_marks`: every regular function on `B.U` is bounded by a power of `charge`.
  Regular functions are polynomials in the coordinates and in the inverse of the equation of
  the open part, so this is an induction over `Plain.induction`.
* `moderate_of_coefficients`: `Coefficients.Moderate V.P` gives `HodgeMetric.Moderate` for the
  constant family `m ↦ V`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.HodgeBlock

open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Transport FlagGeneration.GrowthBounds
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
  {B : BoundaryPair E ι}

omit [FiniteDimensional ℚ E] in
lemma two_le_charge (x : Option ι → ℂ) : 2 ≤ charge B x :=
  (two_le_mass B x).trans (le_add_of_nonneg_right (inv_nonneg.mpr (norm_nonneg _)))

/-- The growth gauge `charge B` along a marking `f` of the open part of `B`. -/
def chargeGrowth {X : Type} (f : X → B.U.Mark) : Coefficients.Growth X where
  base x := charge B (B.open.coord (B.U.loc (f x)))
  two _ := two_le_charge _

omit [FiniteDimensional ℚ E] in
lemma Growth.bound_add {X : Type} (g : Coefficients.Growth X) {u v : X → ℂ} (hu : g.Bound u)
    (hv : g.Bound v) : g.Bound (fun x => u x + v x) := by
  obtain ⟨k, hk⟩ := hu
  obtain ⟨l, hl⟩ := hv
  refine ⟨max k l + 1, fun x => ?_⟩
  have h1 : 1 ≤ g.base x := by linarith [g.two x]
  have hk' := (hk x).trans (pow_le_pow_right₀ h1 (le_max_left k l))
  have hl' := (hl x).trans (pow_le_pow_right₀ h1 (le_max_right k l))
  calc ‖u x + v x‖ ≤ ‖u x‖ + ‖v x‖ := norm_add_le _ _
    _ ≤ 2 * g.base x ^ max k l := by linarith
    _ ≤ g.base x * g.base x ^ max k l :=
      mul_le_mul_of_nonneg_right (g.two x) (pow_nonneg (by linarith) _)
    _ = g.base x ^ (max k l + 1) := by ring

omit [FiniteDimensional ℚ E] in
lemma Growth.bound_mul {X : Type} (g : Coefficients.Growth X) {u v : X → ℂ} (hu : g.Bound u)
    (hv : g.Bound v) : g.Bound (fun x => u x * v x) := by
  obtain ⟨k, hk⟩ := hu
  obtain ⟨l, hl⟩ := hv
  refine ⟨k + l, fun x => ?_⟩
  rw [norm_mul, pow_add]
  exact mul_le_mul (hk x) (hl x) (norm_nonneg _) (pow_nonneg (by linarith [g.two x]) _)

omit [FiniteDimensional ℚ E] in
lemma norm_le_charge (x : Option ι → ℂ) : ‖x‖ ≤ charge B x := by
  unfold charge mass
  have := inv_nonneg.mpr (norm_nonneg (B.eval x))
  have := inv_nonneg.mpr (norm_nonneg (x none))
  linarith

omit [FiniteDimensional ℚ E] in
lemma inv_norm_eval_le_charge (x : Option ι → ℂ) : ‖B.eval x‖⁻¹ ≤ charge B x := by
  unfold charge mass
  have := inv_nonneg.mpr (norm_nonneg (x none))
  linarith [norm_nonneg x]

omit [FiniteDimensional ℚ E] in
lemma inv_norm_none_le_charge (x : Option ι → ℂ) : ‖x none‖⁻¹ ≤ charge B x := by
  unfold charge mass
  have := inv_nonneg.mpr (norm_nonneg (B.eval x))
  linarith [norm_nonneg x]

/-- Every regular function on the open part `B.U` is bounded by a power of `charge B` along any
marking. -/
lemma chargeGrowth_marks {X : Type} (f : X → B.U.Mark) : (chargeGrowth f).marks f := by
  intro a
  set g := chargeGrowth (B := B) f
  have two (x : X) : 2 ≤ g.base x := g.two x
  refine B.open.induction (C := fun a => g.Bound fun t => B.U.eval (f t) a) a
    (fun k => ?_) (fun i => ?_) (fun b c hb hc => ?_)
    (fun b c hb hc => ?_) ?_
  · obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖(algebraMap E ℂ k)‖ (one_lt_two : (1 : ℝ) < 2)
    refine ⟨m, fun x => ?_⟩
    change ‖(B.U.loc (f x)) (algebraMap E B.open.A k)‖ ≤ _
    rw [(B.U.loc (f x)).commutes k]
    exact hm.le.trans (pow_le_pow_left₀ (by norm_num) (two x) m)
  · refine ⟨1, fun x => ?_⟩
    change ‖B.open.coord (B.U.loc (f x)) i‖ ≤ g.base x ^ 1
    rw [pow_one]
    exact (norm_le_pi_norm _ i).trans (norm_le_charge _)
  · obtain ⟨k, hk⟩ := Growth.bound_add g hb hc
    exact ⟨k, fun x => (congrArg norm (map_add _ b c)).trans_le (hk x)⟩
  · obtain ⟨k, hk⟩ := Growth.bound_mul g hb hc
    exact ⟨k, fun x => (congrArg norm (map_mul _ b c)).trans_le (hk x)⟩
  · refine ⟨2, fun x => ?_⟩
    change ‖(B.U.loc (f x)) B.open.inv‖ ≤ g.base x ^ 2
    rw [B.open.apply_inv, BoundaryPair.eval_open, norm_inv, norm_mul, mul_inv, sq]
    exact mul_le_mul (inv_norm_eval_le_charge _) (inv_norm_none_le_charge _)
      (inv_nonneg.mpr (norm_nonneg _)) (by linarith [two x])

/-- **Moderate growth from the coefficients.** If the period matrix of `V` has moderate growth
in the sense of `Coefficients.Moderate` (as openai/math proves for Legendre panels and their
pullbacks), then the constant family `m ↦ V` is `Moderate` in the sense of the cusp estimates. -/
theorem moderate_of_coefficients {n : Type} [DecidableEq n] [Fintype n] {V : PeriodVariation B n}
    (h : Coefficients.Moderate V.P) : Moderate (n := fun _ => FI.of n) fun _ => V := by
  intro p
  have hp := h p.f p.cont p.sa (chargeGrowth p.f) (chargeGrowth_marks p.f)
  choose k hk using hp.1
  let K := Finset.univ.sup fun ij : n × n => k ij.1 ij.2
  refine ⟨.const K, fun _ x => ?_⟩
  rw [GrowthTerm.eval]
  have two : 2 ≤ (chargeGrowth (B := B) p.f).base x := (chargeGrowth p.f).two x
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  calc ‖(V.P (p.f x)).val i j‖ ≤ (chargeGrowth (B := B) p.f).base x ^ k i j := hk i j x
    _ ≤ (chargeGrowth (B := B) p.f).base x ^ K :=
      pow_le_pow_right₀ (by linarith) (Finset.le_sup (f := fun ij : n × n => k ij.1 ij.2)
        (Finset.mem_univ (i, j)))

end SectionConjecture.LogBound.HodgeBlock
