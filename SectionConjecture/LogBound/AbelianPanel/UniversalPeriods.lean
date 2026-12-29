import SectionConjecture.LogBound.AbelianPanel.Comparison
import OAI.NumberTheory.Transcendence.MixedTate.AV.XDeRham

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.AbelianPanel

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module Matrix

set_option maxHeartbeats 400000 in
/-- In the invariant de Rham basis, the absolute periods are the coordinates of the rational
periods lifted to the universal vector extension. This is the matrix `Ω` of `trperiod.tex`,
lines 78–95. -/
theorem universal_periods {H : Hall} {G : AGp (Sp H.E)}
    (h : G.AbVar) (E : G.VecExt) (he : E.Universal)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : G.Mark (base H) ι) (b : Basis ι H.E E.total.ratLie) :
    letI := AGp.ExpTheory.assembled
    letI := h.toGood.connected (base H)
    ∃ d : Basis ι H.E ((single G.alg).HN 1),
      (∀ j, (single G.alg).fromN 1 (d j) = E.deRham (b.coord j)) ∧
      ∀ Ω : GL ι ℂ, FitsPeriod (base H) m.betti d Ω →
        ∀ i j, Ω.val i j =
          AGp.extendDual (base H) (b.coord j) (E.liftQ (base H) (m.basisRat i)) := by
  have := AGp.ExpTheory.assembled
  have := h.toGood.connected (base H)
  have := Geo.Comparison.assembled
  have := AGp.GeometryTheory.assembled
  have := UVETheory.assembled
  let invariant := LinearEquiv.ofBijective E.deRham
    (he.deRham_bijective (algebraMap H.E ℂ) h.semi)
  let compareN := LinearEquiv.ofBijective ((single G.alg).fromN 1)
    (fromN_bijective (single G.alg) (algebraMap H.E ℂ) (fun _ => by
      change Smooth G.alg.π
      exact h.smooth) 1)
  let d := b.dualBasis.map (invariant.trans compareN.symm)
  have hd (j : ι) : (single G.alg).fromN 1 (d j) = E.deRham (b.coord j) := by
    simp only [d, Basis.map_apply, LinearEquiv.trans_apply, Basis.coe_dualBasis]
    exact compareN.apply_symm_apply (E.deRham (b.coord j))
  refine ⟨d, hd, ?_⟩
  intro Ω hΩ i j
  have read (k : ι) :
      (G.bettiRule (base H)).Q ((single G.alg).castB (base H) 1 ℚ ℂ (m.betti k))
          (m.basisRat i) = if i = k then 1 else 0 := by
    rw [castB_apply, AGp.BettiRule.Q_post, AGp.Q_bettiRule, AGp.Mark.betti_eval,
      Basis.repr_self_apply]
    by_cases hki : i = k <;> simp [hki]
  have period := (FitsPeriod.expresses (s := algebraMap H.E ℂ) hΩ).eq j
  simp only [Function.comp_apply] at period
  have paired := E.Q_period_deRham (algebraMap H.E ℂ) h.toGood (b.coord j) (m.basisRat i)
  rw [← hd j, ← periodN_field, period] at paired
  simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, read,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq] using paired

end SectionConjecture.LogBound.AbelianPanel
