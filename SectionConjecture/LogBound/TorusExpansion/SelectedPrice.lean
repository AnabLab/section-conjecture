import SectionConjecture.LogBound.TorusExpansion.Interpolation
import SectionConjecture.LogBound.MovingGates.ChartPrices

/-!
# Pricing the selected interpolation

Trperiod 815–855, 982–1013 and trchoice 46–60. The chart growth and
the bound for the digit alphabet are fixed before the tower level.
Use the same quadratic truncation and designated slots as the corrected
tape. Keep its degree and the cost of the three inputs for the wire.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux
open MovingGates MarkedCharts LocalPrice
open CompositeHeights (Airy)
open Real (log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

section

variable {P : Projector G p} {l : o.Charts P}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c : ℕ}
  (Y : Interpolation A c d)

/-- The local wire cost, the new rate and the global budget of the
substitution at the same truncation. The upper bound N may be shared
with the common substitution. -/
def Priced (n : ℕ) (h : ℝ) : Prop :=
  ∀ {S : Bottom} {W : Coords S} {J B X : Type} [Fintype J] [Fintype B] [Fintype X]
    {b : Axes B} (E : IntermediateField ℚ qbar) (hE : ∀ x, Q.ground.φ x ∈ E)
    (eJ : J → ℕ+) (e : B → ℕ+) (t : J) (err : ν.J → J)
    (δ : X → B) (hd : ∀ i, δ i ∈ b.free)
    (f : Axes.Increments W (ν.J ⊕ X)) (hf : f.Feasible) (M : MarkedChart S) (w : Ink W.Var),
    e b.cusp = M.e → e b.sigma = 1 →
    ∀ T : Option Nat.Primes → Finset (J ⊕ B),
    (∀ l i, Sum.inl (err i) ∉ T l) → (∀ l, Sum.inl t ∈ T l → l = some ⟨p, Fact.out⟩) →
    (∀ l i, Sum.inr (δ i) ∉ T l) →
    (∀ v : Emb qbar, v.base = some ⟨p, Fact.out⟩ → hf.lowest v + w.s v ≤ c * log p) →
    ∀ {N : ℕ} {K D : ℝ} (ξ : qbar →+* ℂ),
    Fintype.card (ν.J ⊕ X) ≤ N → hf.lowest (Emb.ofCompleted none ξ) ≤ K →
    w.s (Emb.ofCompleted none ξ) ≤ D →
    let m := ⌊h ^ 2⌋₊
    let slot : ν.J → Slots σ ρ P.a ⊕ τ := fun j => .inl (.inl (ν.index j))
    let s := (Axes.arc Q.rule (RationalRows.weight Complexity.lie) c A.expansion.chart
      (Y.targets n) E eJ e t err m slot δ hE hd).plug f
    let L := Radial.slope ⟨p, Fact.out⟩ c (Q.rule.rate_nonneg ν.J A.growth_nonneg) m
    let w' := s.after (ν.J ⊕ X) w hf.lowest L m T
    let H := chartCost ⟨p, Fact.out⟩ c N K (A.growth + Q.rule.D)
    let v := Emb.ofCompleted none ξ
    s.Fits (rootOrders M W) (Sum.elim eJ e) none w w' ∧
      (m : ℝ) ≤ h ^ 2 ∧
      L v + hf.lowest v + geo (fun _ : ν.J ⊕ X => 1) (fun _ => 1) ≤ H * (1 + log h) ^ 1 ∧
      w'.s v ≤ (H + D + 3) * (1 + log h) ∧
      ∀ {C : Airy qbar} {γ β : ℝ}, Emb.Budget w.s.val γ → (∀ o, C o ∈ f.costs o) →
        Emb.Budget C.val β → Emb.Budget w'.s.val
          (γ + β + H * (1 + log h) ^ 1 + 4 * (1 + log h) ^ 2)

theorem priced (n : ℕ) {h : ℝ} (hh : 1 ≤ h) : Y.Priced n h := by
  intro S W J B X _ _ _ b E hE eJ e t err δ hd f hf M w hc hs T hr ht hδ hsmall
    N K D ξ hN hK hw m slot s L w' H v
  have hm : (m : ℝ) ≤ h ^ 2 := Nat.floor_le (sq_nonneg _)
  have hν : Fintype.card ν.J ≤ N :=
    (Fintype.card_le_of_injective (Sum.inl : ν.J → ν.J ⊕ X) Sum.inl_injective).trans hN
  have hP : A.growth + Q.rule.D ≤ (A.growth + Q.rule.D) * (1 + log h) ^ 1 :=
    le_mul_of_one_le_right (add_nonneg A.growth_nonneg Q.rule.nonneg)
      (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hh)))
  obtain ⟨hfit, hcost, hbudget⟩ := Axes.arc_priced Q.rule (RationalRows.weight Complexity.lie)
    c A.expansion.chart (Y.targets n) E hE eJ e t err m slot δ hd f hf M w hc hs T hr ht hδ
    A.growth_nonneg hsmall 1 hh hN hν hK hP
  refine ⟨hfit, hm, hcost, ?_, fun h₁ h₂ h₃ => hbudget h₁ h₂ h₃ hm⟩
  rw [pow_one] at hcost
  exact slope_bound (ν.J ⊕ X) w hf.lowest L m ξ hh hm le_rfl ((w.s.nonneg _).trans hw)
    hw hcost

end

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ}
variable {l : o.Charts f.π.toProjector}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c₀ : ℕ}

/-- At the physical levels the estimates only require a positive round. -/
theorem selected_priced (Y : Interpolation A c₀ d) (r : Stages f C₁) :
    ∀ᶠ i in atTop, Y.Priced (r.level i) (r.round.k i) := by
  filter_upwards [r.round.increasing.tendsto_atTop.eventually_ge_atTop 1] with i hi
  exact Y.priced _ (by exact_mod_cast hi)

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
