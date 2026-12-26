import SectionConjecture.LogBound.MovingGates.ArcChange
import SectionConjecture.LogBound.MovingGates.ChartCost
import SectionConjecture.LogBound.MovingGates.LeastSlope

/-!
# Simultaneous prices for the substitutions on the two charts

Trperiod 982–1013 and trchoice 42–60. Use the least coefficient
slope in the fit, the complex cost and the global estimate. For a
truncation through any degree at most k², the global loss from
integration and summation is at most quadratic in 1 + log k.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MovingGates.Axes

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open MarkedCharts LocalPrice Radial Ground
open CompositeHeights (Airy)
open Real (log)
open scoped Classical

variable {S : Bottom} {W : Coords S} {I J : Type} [Fintype I]
  {τ : qbar →+* ℂ} {k K P : ℝ} {N : ℕ}

private theorem integration_loss (n : ℕ) (hk : 1 ≤ k) (hn : (n : ℝ) ≤ k ^ 2) :
    log n * (1 + log n) + 1 + log ((n : ℝ) + 2) ≤ 4 * (1 + log k) ^ 2 := by
  have h := Real.log_nonneg hk
  have hn' : log n ≤ 2 * log k := by
    rcases n.eq_zero_or_pos with rfl | hp
    · simp [h]
    · simpa only [Real.log_pow, Nat.cast_ofNat] using
        Real.log_le_log (Nat.cast_pos.mpr hp) hn
  have hmul : log n * (1 + log n) ≤ 2 * log k * (1 + 2 * log k) :=
    mul_le_mul hn' (by linarith only [hn']) (by positivity) (by positivity)
  linarith only [h, hmul, truncation n hk hn]

/-- Pass the chart and route budgets to the price used by the fitted
substitution. The same scalar upper bound H pays the local cost. -/
theorem Increments.Feasible.after_budget {f : Increments W I} (h : f.Feasible)
    (s : Subst W.Var J qbar) (q : Ink W.Var) (B : Airy qbar) (n : ℕ)
    (T : Option Nat.Primes → Finset J) (hk : 1 ≤ k) {H : ℝ}
    (hB : Emb.Budget B.val (B (Emb.ofCompleted none τ) + log n * (1 + log n)))
    (hc : B (Emb.ofCompleted none τ) + h.lowest (Emb.ofCompleted none τ) +
      geo (fun _ : I => 1) (fun _ => 1) ≤ H)
    {C : Airy qbar} {γ δ : ℝ} (hq : Emb.Budget q.s.val γ)
    (hf : ∀ o, C o ∈ f.costs o) (hC : Emb.Budget C.val δ) (hn : (n : ℝ) ≤ k ^ 2) :
    Emb.Budget (s.after I q h.lowest B n T).s.val
      (γ + δ + H + 4 * (1 + log k) ^ 2) := by
  apply (newRate_budget I q h.lowest B n hq hB (h.budget hf hC)).mono
  linarith only [hc, h.lowest.nonneg (Emb.ofCompleted none τ), integration_loss n hk hn]

variable {F V D : Type} [Field F] {φ : F →+* qbar} {v : Emb qbar} {p : Nat.Primes}
  {b : ℕ} (U : Rule φ v p b) [Fintype D] {a : ℕ} {H L : ℝ}
  (w : V → ℕ) (c : ℕ) (Q : Chart φ V D a H L) (y : D → Small φ v U.t b)
  {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  {d : Axes B} (E : IntermediateField ℚ qbar) (hE : ∀ x, φ x ∈ E)
  (eA : A → ℕ+) (e : B → ℕ+) (t : A) (r : X → A) (n : ℕ) (slot : X → V)
  (δ : Y → B) (hd : ∀ i, δ i ∈ d.free)

/-- The corrected arc uses the digit rule's slope, including zero
time price at the reserved prime, for every choice of truncation. -/
theorem arc_priced (f : Increments W (X ⊕ Y)) (h : f.Feasible) (M : MarkedChart S)
    (q : Ink W.Var) (hc : e d.cusp = M.e) (hs : e d.sigma = 1)
    (T : Option Nat.Primes → Finset (A ⊕ B))
    (hr : ∀ l i, Sum.inl (r i) ∉ T l) (ht : ∀ l, Sum.inl t ∈ T l → l = some p)
    (hδ : ∀ l i, Sum.inr (δ i) ∉ T l) (hL : 0 ≤ L)
    (hsmall : ∀ o : Emb qbar, o.base = some p → h.lowest o + q.s o ≤ c * log p.val)
    (m : ℕ) (hk : 1 ≤ k) (hI : Fintype.card (X ⊕ Y) ≤ N) (hD : Fintype.card D ≤ N)
    (hK : h.lowest (Emb.ofCompleted none τ) ≤ K) (hP : L + U.D ≤ P * (1 + log k) ^ m) :
    let s := (arc U w c Q y E eA e t r n slot δ hE hd).plug f
    let R := slope p c (U.rate_nonneg D hL) n
    let q' := s.after (X ⊕ Y) q h.lowest R n T
    s.Fits (rootOrders M W) (Sum.elim eA e) none q q' ∧
    R (Emb.ofCompleted none τ) + h.lowest (Emb.ofCompleted none τ) +
      geo (fun _ : X ⊕ Y => 1) (fun _ => 1) ≤ chartCost p c N K P * (1 + log k) ^ m ∧
    ∀ {C : Airy qbar} {γ β : ℝ}, Emb.Budget q.s.val γ → (∀ o, C o ∈ f.costs o) →
      Emb.Budget C.val β → (n : ℝ) ≤ k ^ 2 → Emb.Budget q'.s.val
        (γ + β + chartCost p c N K P * (1 + log k) ^ m + 4 * (1 + log k) ^ 2) := by
  intro s R q'
  have hcost := arc_cost U c n m hk hI hD hK hL hP
  refine ⟨arc_fits U w c Q y E hE eA e t r n slot δ hd f M q hc hs h.lowest T hr ht
    hδ hL hsmall h.bound, hcost, ?_⟩
  intro C γ β hq hf hC hn
  refine h.after_budget s q R n T hk ?_ hcost hq hf hC hn
  unfold R
  rw [radial]
  exact slope_budget p c (U.rate_nonneg D hL) n

/-- At the common centre the independent arguments cost zero, and
the same height and dimension bounds as for the arc suffice. -/
theorem common_priced (f : Increments W Y) (h : f.Feasible) (M : MarkedChart S)
    (q : Ink W.Var) (hc : e d.cusp = M.e) (hs : e d.sigma = 1)
    (T : Option Nat.Primes → Finset B) (hT : ∀ l i, δ i ∉ T l)
    (m : ℕ) (hk : 1 ≤ k) (hI : Fintype.card Y ≤ N)
    (hK : h.lowest (Emb.ofCompleted none τ) ≤ K) (hP : 0 ≤ P) :
    let s := (common E e δ hd).plug f
    let R := (Airy.arch 0 le_rfl : Airy qbar)
    let q' := s.after Y q h.lowest R n T
    s.Fits (rootOrders M W) e none q q' ∧
    R (Emb.ofCompleted none τ) + h.lowest (Emb.ofCompleted none τ) +
      geo (fun _ : Y => 1) (fun _ => 1) ≤ chartCost p c N K P * (1 + log k) ^ m ∧
    ∀ {C : Airy qbar} {γ β : ℝ}, Emb.Budget q.s.val γ → (∀ o, C o ∈ f.costs o) →
      Emb.Budget C.val β → (n : ℝ) ≤ k ^ 2 → Emb.Budget q'.s.val
        (γ + β + chartCost p c N K P * (1 + log k) ^ m + 4 * (1 + log k) ^ 2) := by
  intro s R q'
  have hcost := common_cost (p := p) (c := c) m hk hI hK hP
  refine ⟨common_fits E e δ hd f M q hc hs h.lowest R n T hT h.bound, hcost, ?_⟩
  intro C γ β hq hf hC hn
  refine h.after_budget s q R n T hk ?_ hcost hq hf hC hn
  exact (Emb.budget_arch (le_refl (0 : ℝ))).mono
    (add_nonneg (R.nonneg _) (by positivity))

end SectionConjecture.LogBound.MovingGates.Axes
