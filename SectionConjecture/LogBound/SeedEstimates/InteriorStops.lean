import SectionConjecture.LogBound.SeedEstimates.IssuedDepth
import SectionConjecture.LogBound.SeedEstimates.ReserveStops
import SectionConjecture.LogBound.SeedEstimates.ThinEdges

/-!
# Horizontal edges from the original reference walks

Trcal 238–258. The common positive clearance is chosen before issuing
a level. The original lower and upper bounds on the issued cusp exponent
then give both scales for the whole walk, uniformly in both angles.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds SurfaceMetric
open MarkedCharts DiagramBounds FourierGates VolumeComparison Puiseux
open MovingGates MovingGates.Vertical Real Filter Topology

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {B : MarkedBlock P b.n} {Z : Type} {c : ShearRoutes B.gen Z} {y : P.Y}
    {f : Z → ℂ} {o : ExcursionOrder (fun i => (c.line i).n) w.r.n}
    {Ddet : ℕ} {D₀ D r : ℝ}

/-- This cutoff depends on the common clearance and the tariff's
lower bound alone, even if the exponent varies at every address. -/
theorem cusp_threshold {u : ℝ} (hu : 0 < u) (hr : 0 < r) :
    ∀ᶠ k : ℝ in atTop, 0 ≤ k ∧ 4 * exp (-(u * k)) ≤ r := by
  have h := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hu))).const_mul (4 : ℝ)
  rw [mul_zero] at h
  exact (eventually_ge_atTop 0).and (h.eventually (ge_mem_nhds hr))

/-- One use of the issued exponent supplies the horizontal lower bound
and the upper bound needed in the comparison at angle one. -/
theorem Issued.cusp_clearance {k H J u t C : ℝ} {m n₀ C₀ : ℕ}
    (issued : w.Issued k H J u t C m n₀ C₀) (charge : C ≤ D)
    (cut : 0 ≤ k ∧ 4 * exp (-(u * k)) ≤ r) :
    4 * exp (-ℓ.S false) ≤ r ∧ exp (-D*k) ≤ exp (-ℓ.S false) := by
  obtain ⟨v, hv, hc⟩ := issued.cusp
  have depth : 4 * exp (-ℓ.S false) ≤ r := by
    rw [hc]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hv.1 cut.1))) (by norm_num)).trans cut.2
  have room : exp (-D*k) ≤ exp (-ℓ.S false) := by
    rw [hc, neg_mul]
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hv.2.trans charge) cut.1))
  exact ⟨depth, room⟩

/-- The affine estimates hold for the actual stops at any phase. Only
the interior positions are read from the reference walk. -/
theorem ExcursionOrder.AtStops.edges {wet : w.Wet} {x : Circle}
    (atStops : o.AtStops w.S (foot wet x) f y Ddet D₀ r)
    {k H J u t C : ℝ} {m n₀ C₀ : ℕ} (issued : w.Issued k H J u t C m n₀ C₀)
    (large : D₀ ≤ D) (charge : C ≤ D)
    (cut : 0 ≤ k ∧ 4 * exp (-(u * k)) ≤ r)
    (holes : ∀ z : ℂ, z ∈ P.U (P.base y) ↔ ∀ h ∈ w.S.C.holes, z ≠ foot wet x h)
    (start : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1)
    (middle : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0)
    (centres : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n →
      foot wet x (w.r.centre j) = o.coord (P.z y) (P.aux (P.base y)) f j)
    (θ : Circle) :
    ∀ j : Fin w.r.n, Edges (P.U (P.base y)) (Wire.lift wet x θ j.castSucc (Jet.coord w.S.C w.M.F))
      (Wire.lift wet x θ j.succ (Jet.coord w.S.C w.M.F)) D k := by
  obtain ⟨depth, room⟩ := issued.cusp_clearance charge cut
  refine thin_edges wet x θ holes o.long start arc closed middle atStops.margin depth room
    (atStops.size.trans large) ?_ ?_
  · intro j h₁ h₂
    rw [centres j h₁ h₂]
    exact ⟨(atStops.clear j).1.trans large, (atStops.clear j).2⟩
  · intro j h₁ h₂
    rw [centres _ h₁ (Fin.castSucc_ne_last j), centres _ (Fin.succ_ne_zero j) h₂]
    exact atStops.apart j

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
