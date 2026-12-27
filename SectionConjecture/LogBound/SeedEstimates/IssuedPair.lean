import SectionConjecture.LogBound.SeedEstimates.InvoiceFormats
import SectionConjecture.LogBound.CatalogueLevels.FullReference
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ExpressionExpansion
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RatesProofs

/-!
# Both issued preparations and the joint reference on one format

Trcal 153–189, trwindow 118–133. An invoice is identified by its
recipe and width budget. This lets both programs vary their underlying
types and coefficient fields. Only a full job bound uses a cap on its
own probe height. The product register already includes both mode piles.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Construction BoundaryCosts Schanuel.ThermalPrice
open CatalogueLevels.PhysicalLayer
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

/-- The two signatures and capacities needed at one entry. -/
structure HasInvoices {k : ℝ} {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {w : Regime} {α : ℝ}
    (s : Seeds I M w α) (J : ℝ) (r r' : Recipe) (B B' : ℝ) : Prop where
  depth : s.J = J ∧ s.J' = J
  moving : s.d.recipe = r
  scalar : s.d'.recipe = r'
  width₁ : width (s.Y × s.d.W) ≤ B * Real.log k
  width₂ : width (s.Y' × s.d'.W) ≤ B' * Real.log k
  modes₁ : ∀ n, Capacity (counter k M n) n
  modes₂ : ∀ n, Capacity (counter k s.M' n) n

/-- At the chosen pair of labels only the recipe and width charge of
each budget need to be identified. The seating and the two mode bounds
follow from the actual calibrated programs. -/
theorem Paired.hasInvoices {k η J α e : ℝ} {w : Regime} {U : Ultrafilter ℕ}
    {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} (v : Paired a I w η J α e)
    (ha : 0 < α)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    {r r' : Recipe} {B B' : ℝ}
    (hx : v.moving.budget.invoice.recipe = r ∧ v.moving.budget.invoice.budget ≤ B)
    (hy : v.scalar.budget.invoice.recipe = r' ∧ v.scalar.budget.invoice.budget ≤ B') :
    HasInvoices (v.seed ha inner) J r r' B B' := by
  obtain ⟨hm, hw⟩ := v.moving.budget.issued.sign _ _ _ v.move.ready
  obtain ⟨hs, hw'⟩ := v.scalar.budget.issued.sign _ _ _ v.fixed.ready
  have hlog := Real.log_nonneg v.move.ready.one
  exact ⟨⟨rfl, rfl⟩, hm.trans hx.1, hs.trans hy.1,
    hw.trans (mul_le_mul_of_nonneg_right hx.2 hlog),
    hw'.trans (mul_le_mul_of_nonneg_right hy.2 hlog),
    capacity Stave.holds.choir a.c.large η, capacity Stave.holds.choir a.c.large v.η'⟩

/-- Choose the common format before the scale, markings and programs.
The single joint bound includes both mode piles in the product of the
job registers. The last assertion controls the three heated operands
of the joint reference, at every full product reading. -/
theorem uniform_issued_pair {Z : Type} [Finite Z] (r : Z → Recipe) (B : Z → ℝ)
    (S : MarkedWires.Shape) (band ε : ℝ) (t : ℕ) (J cap : ℝ) :
    ∀ᶠ D : ℕ in atTop, ∀ {k : ℝ} {c : GateScale k} [c.fuel.Policy]
      [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
      {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {w : Regime} {α : ℝ}
      (s : Seeds I M w α) (x y : Z),
      HasInvoices s J (r x) (r y) (B x) (B y) →
      let u := job s.ℓ s.g s.d s.q s.J s.t
      let v := job s.ℓ' s.g' s.d' s.q' s.J' s.t'
      s.d.meal.menu = (r x).menu ∧ s.d'.meal.menu = (r y).menu ∧
      movingForm s = (r x).side ∧ scalarForm s = (r y).side ∧
      (∀ n, Crew VolumeComparison.tick atTop k (signal k n) ((D : ℝ) + D)
          ((u n).X.prod (v n).X) ∧
        (s.t ≤ cap → (u n).Form k n D) ∧ (s.t' ≤ cap → (v n).Form k n D)) ∧
      ∀ {η X : ℝ} (q : Physical.CentreTest s η X) (j : Test),
        rayForm q = referenceForm S band ε t s.J j →
        rayForm q = referenceForm S band ε t s.J' j ∧
        ReferenceBound D (.tensor (rayForm q) (.tensor (movingForm s) (scalarForm s))) := by
  let side := fun z => (r z).side
  filter_upwards [eventually_all.mpr fun z => DiagramBounds.eventually_large (r z) J cap (B z),
    uniform_references S band ε t J side side] with D hD hR
  intro k c _ _ I M w α s x y h u v
  have hm := hD x
  have hs := hD y
  rw [← h.moving, ← h.depth.1] at hm
  rw [← h.scalar, ← h.depth.2] at hs
  have hx : movingForm s = (r x).side := congrArg Recipe.side h.moving
  have hy : scalarForm s = (r y).side := congrArg Recipe.side h.scalar
  refine ⟨congrArg Recipe.menu h.moving, congrArg Recipe.menu h.scalar, hx, hy, ?_, ?_⟩
  · intro n
    have hk := zero_lt_one.trans (one_lt_two.trans_le c.large)
    have a : (job s.ℓ s.g s.d s.q s.J cap n).Form k n D :=
      render_form hk (h.modes₁ n) hm h.width₁
    have b : (job s.ℓ' s.g' s.d' s.q' s.J' cap n).Form k n D :=
      render_form hk (h.modes₂ n) hs h.width₂
    exact ⟨a.crew.prod b.crew,
      fun ht => render_form hk (h.modes₁ n) (large_of_probe_le hm ht) h.width₁,
      fun ht => render_form hk (h.modes₂ n) (large_of_probe_le hs ht) h.width₂⟩
  · intro η X q j hq
    exact reference_bound hR q hq h.depth ⟨x, hx⟩ ⟨y, hy⟩

end
end SectionConjecture.LogBound.SeedEstimates
