import SectionConjecture.LogBound.TorusExpansion.ConvergentLog

/-!
# One disc for the chart and its logarithm

Apply the regular-radius estimate just to a finite generating set, then
use the ring operations. The same radius works for all regular elements
and hence all numerators and denominators in the derivative tests.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts

open OAI.NumberTheory.RankCircuits.EC MvPowerSeries RegularForms

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

variable {h : ℕ} {k E : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    [CommRing E] [Algebra k E] [Algebra.FiniteType k E]
    {z : Fin h → E} {χ : E →ₐ[k] k} {F : E →ₐ[k] MvPowerSeries (Fin h) k}

theorem RegularRadius.chart (hr : RegularRadius)
    (het : (MvPolynomial.eval₂Hom (algebraMap k E) z).Etale)
    (hχ : ∀ a, constantCoeff (F a) = χ a)
    (hF : ∀ i, F (z i) = C (χ (z i)) + X i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ψ : k →+* ℂ) a,
      w∞.Converges (fun _ => ε) (MvPowerSeries.map ψ (F a)) := by
  classical
  have aux (s : Finset E) : ∃ ε : ℝ, 0 < ε ∧ ∀ (ψ : k →+* ℂ) a, a ∈ s →
      w∞.Converges (fun _ => ε) (MvPowerSeries.map ψ (F a)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨ε, hε, hs⟩ := ih
      obtain ⟨r, M, hpos, _, hb⟩ := hr z χ F het hχ hF (F a)
        (fun i => pderiv_mem_germs het hχ hF i (image χ F a))
      refine ⟨min ε r, lt_min hε hpos, fun ψ b h => ?_⟩
      rcases Finset.mem_insert.mp h with rfl | h
      · exact (hb ψ).converges.restrict (fun _ => min_le_right ..)
      · exact (hs ψ b h).restrict (fun _ => min_le_left ..)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := E)
  obtain ⟨ε, he, conv⟩ := aux s
  refine ⟨ε, he, fun ψ a => ?_⟩
  have ha : a ∈ Algebra.adjoin k (s : Set E) := by simp [hs]
  induction ha using Algebra.adjoin_induction with
  | mem a h => exact conv ψ a h
  | algebraMap a =>
    rw [F.commutes, ← c_eq_algebraMap, map_C]
    exact w∞.converges_C _ _
  | add a b _ _ ha hb =>
    rw [map_add, map_add]
    exact ha.add hb
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul]
    exact ha.mul hb

theorem RegularRadius.chart_and_log (hr : RegularRadius)
    (het : (MvPolynomial.eval₂Hom (algebraMap k E) z).Etale)
    (hχ : ∀ a, constantCoeff (F a) = χ a)
    (hF : ∀ i, F (z i) = C (χ (z i)) + X i)
    (log : Fin h → MvPowerSeries (Fin h) k)
    (hd : ∀ l i, pderiv i (log l) ∈ germs χ F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : k →+* ℂ,
      (∀ a, w∞.Converges (fun _ => ε) (MvPowerSeries.map ψ (F a))) ∧
      ∀ l, w∞.Converges (fun _ => ε) (MvPowerSeries.map ψ (log l)) := by
  obtain ⟨s, hs, chart⟩ := hr.chart het hχ hF
  obtain ⟨r, hpos, logs⟩ := hr.common het hχ hF log hd
  exact ⟨min s r, lt_min hs hpos, fun ψ => ⟨fun a => (chart ψ a).restrict (fun _ => min_le_left ..),
    fun l => (logs ψ l).restrict (fun _ => min_le_right ..)⟩⟩

end SectionConjecture.LogBound.TorusCharts
