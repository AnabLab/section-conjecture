import SectionConjecture.LogBound.TraceCharts.ArcTransport
import SectionConjecture.LogBound.MovingGates.ChartPrices

/-!
# Common cutoff for the two fitted substitutions

Trperiod 982–1013 and trchoice 6–9, 46–60. Fix the scale, chart bounds,
and a positive power below the depths before choosing the height and
observing any label. Apply the estimate to the two lifts at that label,
using the transported tape on the arc and the free powers on the common
side. The complex embedding need only satisfy the local chart estimates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates.Axes

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open MarkedCharts LocalPrice Radial Ground Filter
open CompositeHeights (Airy)
open Real (log)
open scoped Classical

/-- Both fitted main slopes lie strictly below the common lower depth.
The cutoff is independent of the two markings, their embedding and the
coefficient map on the tape. -/
theorem eventual_pair_price (p : Nat.Primes) (c N : ℕ) {K P₀ D₀ b₀ t₀ : ℝ}
    (hK : 0 ≤ K) (hP : 0 ≤ P₀) (hD : 0 ≤ D₀) (hb : 0 < b₀) (ht₀ : 0 < t₀) :
    ∀ᶠ k : ℝ in atTop,
    ∀ {F V D : Type} [Field F] {φ : F →+* qbar}
      {v : Emb qbar} {b : ℕ} (U : Rule φ v p b)
      [Fintype D] {a : ℕ} {H L : ℝ}
      (w : V → ℕ) (P : Chart φ V D a H L) (y : D → Small φ v U.t b)
      {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
      {d : Axes B} (E : IntermediateField ℚ qbar) (hE : ∀ x, φ x ∈ E)
      (eA : A → ℕ+) (e : B → ℕ+) (t : A) (r : X → A) (n : ℕ) (slot : X → V)
      (δ : Y → B) (hd : ∀ i, δ i ∈ d.free) (g : qbar →+* qbar)
      {S : Bottom} {W : Coords S}
      (f : Increments W (X ⊕ Y)) (f' : Increments W Y)
      (hf : f.Feasible) (hf' : f'.Feasible)
      (M M' : MarkedChart S) (q q' : Ink W.Var)
      (T : Option Nat.Primes → Finset (A ⊕ B)) (T' : Option Nat.Primes → Finset B)
      (τ : qbar →+* ℂ) (hL : 0 ≤ L),
      e d.cusp = M.e → e d.cusp = M'.e → e d.sigma = 1 →
      (∀ l i, Sum.inl (r i) ∉ T l) → (∀ l, Sum.inl t ∈ T l → l = some p) →
      (∀ l i, Sum.inr (δ i) ∉ T l) → (∀ l i, δ i ∉ T' l) →
      (∀ o : Emb qbar, o.base = some p → hf.lowest o + q.s o ≤ c * log p.val) →
      Fintype.card (X ⊕ Y) ≤ N → Fintype.card D ≤ N →
      L + U.D ≤ P₀ → (n : ℝ) ≤ k ^ 2 →
      let o := Emb.ofCompleted none τ
      hf.lowest o ≤ K → hf'.lowest o ≤ K → q.s o ≤ D₀ → q'.s o ≤ D₀ →
      let s := ((arc U w c P y E eA e t r n slot δ hE hd).transport g).plug f
      let s' := (common E e δ hd).plug f'
      let rate := Radial.slope p c (U.rate_nonneg D hL) n
      let z := s.after (X ⊕ Y) q hf.lowest rate n T
      let z' := s'.after Y q' hf'.lowest (Airy.arch 0 le_rfl) n T'
      s.Fits (rootOrders M W) (Sum.elim eA e) none q z ∧
      s'.Fits (rootOrders M' W) e none q' z' ∧
      z.s o < b₀ * k ^ t₀ ∧ z'.s o < b₀ * k ^ t₀ := by
  let H₀ := chartCost p c N K P₀
  have h₀ : 0 ≤ H₀ := chartCost_nonneg hK hP
  filter_upwards [eventually_ge_atTop 1,
    below_power 1 (show 0 ≤ H₀ + D₀ + 3 by positivity) hb ht₀] with k hk hcut
  rw [pow_one] at hcut
  intro F V D _ φ v b U _ a H L w P y A B X Y _ _ _ _ d E hE eA e t r n slot δ hd g
    S W f f' hf hf' M M' q q' T T' τ hL hc hc' hσ hr ht hδ hδ' hsmall hI hN hU hn
    o hC hC' hq hq' s s' rate z z'
  have hY : Fintype.card Y ≤ N :=
    (Fintype.card_le_of_injective (Sum.inr : Y → X ⊕ Y) Sum.inr_injective).trans hI
  have h₁ := arc_cost (τ := τ) U c n 1 hk hI hN hC hL
    (hU.trans (le_mul_of_one_le_right hP (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hk)))))
  have h₂ := common_cost (p := p) (c := c) (τ := τ) 1 hk hY hC' hP
  rw [pow_one] at h₁ h₂
  refine ⟨transported_arc_fits U w c P y E hE eA e t r n slot δ hd g f M q hc hσ
    hf.lowest T hr ht hδ hL hsmall hf.bound,
    common_fits E e δ hd f' M' q' hc' hσ hf'.lowest _ n T' hδ' hf'.bound, ?_, ?_⟩
  · exact (slope_bound (X ⊕ Y) q hf.lowest rate n τ hk hn le_rfl hD hq h₁).trans_lt hcut
  · exact (slope_bound Y q' hf'.lowest _ n τ hk hn le_rfl hD hq' h₂).trans_lt hcut

end SectionConjecture.LogBound.MovingGates.Axes
