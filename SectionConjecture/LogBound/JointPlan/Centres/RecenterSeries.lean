import Mathlib.RingTheory.MvPowerSeries.Substitution
import OAI.NumberTheory.ShaAV.Analytic.At

/-!
# Recenter the logarithm graph at a complex sample

Trperiod 950–969, 1019–1026 and pocode 74–83. Expand the exact
arc at its sampled time and the chosen branch of the logarithm at
the corresponding endpoint. Subtract the same Lie value on both
sides of the graph identity before passing to jets.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

open MvPowerSeries OAI.NumberTheory.RankCircuits.EC

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

/-- D5. The time variable has one coordinate. The endpoint and Lie
displacements and the shifted logarithm have zero constant term.
The substitution identity holds for the entire series at the sample. -/
theorem recenter_series :
  ∀ {h : ℕ} (U : Set (Unit → ℂ)) (_ : IsOpen U) (t : Unit → ℂ) (_ : t ∈ U)
    (u Z : Fin h → (Unit → ℂ) → ℂ) (log : Fin h → (Fin h → ℂ) → ℂ)
    (_ : ∀ s ∈ U, ∀ i, w∞.AnalyticAt (u i) s)
    (_ : ∀ s ∈ U, ∀ j, w∞.AnalyticAt (Z j) s)
    (_ : ∀ s ∈ U, ∀ j, w∞.AnalyticAt (log j) (fun i => u i s))
    (_ : ∀ s ∈ U, ∀ j, log j (fun i => u i s) = Z j s),
    let x : Fin h → ℂ := fun i => u i t
    let du : Fin h → MvPowerSeries Unit ℂ := fun i => w∞.seriesAt (u i) t - C (x i)
    let dZ : Fin h → MvPowerSeries Unit ℂ := fun j => w∞.seriesAt (Z j) t - C (Z j t)
    let dlog : Fin h → MvPowerSeries (Fin h) ℂ :=
      fun j => w∞.seriesAt (log j) x - C (Z j t)
    (∀ i, constantCoeff (du i) = 0) ∧
      (∀ j, constantCoeff (dZ j) = 0) ∧
      (∀ j, constantCoeff (dlog j) = 0) ∧
      ∀ j, MvPowerSeries.subst du (dlog j) = dZ j := by
  intro h U hU t ht u Z log hu hZ hlog hgraph x du dZ dlog
  have hdu (i : Fin h) : constantCoeff (du i) = 0 := by
    simp [du, x, (hu t ht i).constantCoeff_seriesAt]
  refine ⟨hdu, ?_, ?_, ?_⟩
  · intro j
    simp [dZ, (hZ t ht j).constantCoeff_seriesAt]
  · intro j
    simp [dlog, x, (hlog t ht j).constantCoeff_seriesAt, hgraph t ht j]
  · intro j
    obtain ⟨a, ha, hball⟩ := Metric.isOpen_iff.mp hU t ht
    have hc := (hlog t ht j).comp (hu t ht)
    have he : w∞.seriesAt (fun s => log j (fun i => u i s)) t = w∞.seriesAt (Z j) t := by
      apply hc.seriesAt_congr ha
      intro y hy
      apply hgraph
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (pi_norm_lt_iff ha).mpr fun i => hy i
    rw [(hlog t ht j).seriesAt_comp (hu t ht)] at he
    change MvPowerSeries.subst du (w∞.seriesAt (log j) x - C (Z j t)) = _
    rw [subst_sub (hasSubst_of_constantCoeff_zero hdu), subst_C]
    exact congrArg (fun p => p - C (Z j t)) he

end SectionConjecture.LogBound.JointPlan.Centres
