import SectionConjecture.LogBound.SeedEstimates.IssuedPair
import SectionConjecture.LogBound.LeafTemplates.Board
import SectionConjecture.LogBound.LeafTemplates.Fractions

/-!
# Common digit and rate bounds for the issued references

Trcal 153–189, trwindow 209–221. Choose a single temperature and
bound the padded lists for every pair of invoices and every test.
The two resting mode piles add to the logarithmic dimension, but
supply no heated digits. Neither auxiliary probe height enters.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter Topology
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Construction BoundaryCosts Schanuel.ThermalPrice
open CatalogueLevels.PhysicalLayer LeafPlacement LeafTemplates
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

/-- The two menu slots on the left and one joint reference on the right.
The extra digit at zero is counted separately. -/
def issuedWidths (x y : Recipe) (f : ResidueForm) :
    (Slot (layout x.menu) × Slot (layout y.menu)) ⊕ Unit → List ℝ :=
  Sum.elim (fun l => sites 1 x.menu l.1 ++ sites 1 y.menu l.2) (fun _ => LeafTemplates.heat 1 f)

private theorem heat_size (f : ResidueForm) :
    (LeafTemplates.heat 1 f).length ≤ f.leaves ∧ ∀ x ∈ LeafTemplates.heat 1 f, x ≤ f.temp := by
  induction f with
  | src | seg => simp [LeafTemplates.heat]
  | tile t => simp [LeafTemplates.heat, le_total 0 t]
  | perm _ h => exact h
  | tensor a b ha hb =>
    rw [LeafTemplates.heat, List.length_append, List.forall_mem_append]
    exact ⟨Nat.add_le_add ha.1 hb.1, fun x hx => (ha.2 x hx).trans (le_max_left ..),
      fun x hx => (hb.2 x hx).trans (le_max_right ..)⟩

private def MenuBound (D : ℕ) (x : Recipe) : Prop :=
  DiagramBounds.size x.pile ≤ D ∧
    ∀ l, (sites 1 x.menu l).length ≤ D ∧ ∀ i, (sites 1 x.menu l).get i ≤ (D : ℝ)

private theorem eventually_menuBound (x : Recipe) :
    ∀ᶠ D : ℕ in atTop, MenuBound D x := by
  have bound (a : ℝ) : ∀ᶠ D : ℕ in atTop, a ≤ (D : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)
  unfold MenuBound
  refine (bound (DiagramBounds.size x.pile)).and (eventually_all.mpr fun l => ?_)
  exact (eventually_ge_atTop (sites 1 x.menu l).length).and
    (eventually_all.mpr fun i => bound ((sites 1 x.menu l).get i))

private theorem width_estimate {D : ℕ} {x y : Recipe} {f : ResidueForm}
    (hx : MenuBound D x) (hy : MenuBound D y) (hf : ReferenceBound D f) :
    (∀ l, (issuedWidths x y f l).length + 1 ≤ D + D + 1) ∧
    ∀ T : ℝ, 0 < T → (D : ℝ) ≤ T / 2 → Fits (issuedWidths x y f) T := by
  have hr := heat_size f
  constructor
  · rintro (l | j)
    · change (sites 1 x.menu l.1 ++ sites 1 y.menu l.2).length + 1 ≤ _
      rw [List.length_append]
      exact Nat.succ_le_succ (Nat.add_le_add (hx.2 l.1).1 (hy.2 l.2).1)
    · exact Nat.succ_le_succ ((hr.1.trans hf.1).trans (Nat.le_add_right ..))
  intro T ht hd
  refine ⟨ht, fun l i => ?_⟩
  have hw := List.get_mem (issuedWidths x y f l) i
  generalize (issuedWidths x y f l).get i = v at hw ⊢
  cases l with
  | inl l =>
    change v ∈ sites 1 x.menu l.1 ++ sites 1 y.menu l.2 at hw
    rcases List.mem_append.mp hw with h | h
    · refine ⟨widths_nonneg zero_le_one (entry x.menu l.1) v h, ?_⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp h
      exact ((hx.2 l.1).2 j).trans hd
    · refine ⟨widths_nonneg zero_le_one (entry y.menu l.2) v h, ?_⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp h
      exact ((hy.2 l.2).2 j).trans hd
  | inr j =>
    exact ⟨widths_nonneg zero_le_one (.known .one f) v hw, (hr.2 v hw).trans (hf.2.1.trans hd)⟩

/-- Convert a single crew estimate to the thermal rate on the
original board. A product register can be used directly. -/
theorem issued_post_rate {k : ℝ} (c : GateScale k) {D n : ℕ} {X : Reg ℕ}
    (hs : c.pod.b.step = c.pod.b.eps)
    (h : Crew VolumeComparison.tick atTop k (signal k n) ((D : ℝ) + D) X) :
    (X.safe c.fuel.C.mood).post.rate ≤ (D + D : ℕ) * (signal k n / k) ^ 2 := by
  let Y := X.safe c.fuel.C.mood
  have h' : Crew c.pod.b.step c.pod.b.U k (signal k n) ((D : ℝ) + D) X := by
    rw [c.step]
    exact h.narrow c.free
  have hr : Y.HasRate Y.rate :=
    Safe.hasRate_of_bound (((D : ℝ) + D) * (signal k n / k) ^ 2) h'
  have hp : Y.post.HasRate Y.rate := by
    change Tendsto (fun i => c.pod.b.eps i ^ 2 * Real.log (Y.dim i)) c.pod.b.U (𝓝 Y.rate)
    rw [← hs]
    exact hr
  change Y.post.rate ≤ _
  rw [hp.rate, Nat.cast_add]
  exact le_of_tendsto hr h'

/-- The two unused mode piles of `JointCast.warm` alone. Each
occurrence of a mode contributes one unit of the crew budget. -/
theorem HasInvoices.resting {k : ℝ} {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {w : Regime} {α : ℝ}
    {s : Seeds I M w α} {J B B' : ℝ} {x y : Recipe}
    (h : HasInvoices s J x y B B') (n : ℕ) :
    Crew VolumeComparison.tick atTop k (signal k n)
      (DiagramBounds.size x.pile + DiagramBounds.size y.pile)
      ((((fest I M).K n).modes s.d.pile).prod (((fest I s.M').K n).modes s.d'.pile)) := by
  rw [← h.moving, ← h.scalar]
  have ha := DiagramBounds.crew_modes (counter k M n) (h.modes₁ n).mode s.d.pile
  have hb := DiagramBounds.crew_modes (counter k s.M' n) (h.modes₂ n).mode s.d'.pile
  rw [mul_one] at ha hb
  exact ha.prod hb

/-- Fix the gate allowance, the digit count (including the spare zero)
and the temperature at unit scale before choosing any programs. At the
actual reading identify the two menus and the entire reference list,
and obtain the thermal rate of the two full tables at every replica. -/
theorem uniform_issued_layout {Z : Type} [Finite Z] (r : Z → Recipe) (B : Z → ℝ)
    (S : MarkedWires.Shape) (band ε : ℝ) (t : ℕ) (J : ℝ) :
    ∀ᶠ D : ℕ in atTop,
      (∀ (x y : Z) (j : Test),
        let f := jointReference S band ε t J j (r x).side (r y).side
        2 * DiagramBounds.size (r x).pile + 2 * DiagramBounds.size (r y).pile ≤ 4 * (D : ℝ) ∧
        (∀ l, (issuedWidths (r x) (r y) f l).length + 1 ≤ D + D + 1) ∧
        ∀ T : ℝ, 0 < T → (D : ℝ) ≤ T / 2 → Fits (issuedWidths (r x) (r y) f) T) ∧
      ∀ {k : ℝ} {c : GateScale k} [c.fuel.Policy]
        [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
        {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {w : Regime} {α : ℝ}
        (s : Seeds I M w α) (x y : Z),
        HasInvoices s J (r x) (r y) (B x) (B y) →
        s.d.meal.menu = (r x).menu ∧ s.d'.meal.menu = (r y).menu ∧
        (c.pod.b.step = c.pod.b.eps → ∀ n,
          (((fest I M).table n (s.Y × s.d.W) s.d.pile).post ◇
            ((fest I s.M').table n (s.Y' × s.d'.W) s.d'.pile).post).rate ≤
              (D + D : ℕ) * (signal k n / k) ^ 2) ∧
        ∀ {η X : ℝ} (q : Physical.CentreTest s η X) (j : Test),
          rayForm q = referenceForm S band ε t s.J j →
          LeafTemplates.heat 1 (rayForm q) ++ (LeafTemplates.heat 1 (movingForm s) ++ LeafTemplates.heat 1 (scalarForm s)) =
            LeafTemplates.heat 1 (jointReference S band ε t J j (r x).side (r y).side) := by
  let side := fun z => (r z).side
  filter_upwards [eventually_all.mpr fun z => eventually_menuBound (r z),
    uniform_references S band ε t J side side,
    uniform_issued_pair r B S band ε t J 0] with D hM hR hP
  constructor
  · intro x y j f
    refine ⟨?_, width_estimate (hM x) (hM y) (hR j x y)⟩
    linarith only [(hM x).1, (hM y).1]
  intro k c _ _ I M w α s x y h
  obtain ⟨hl, hr, ha, hb, hc, _⟩ := hP s x y h
  refine ⟨hl, hr, ?_, ?_⟩
  · intro hs n
    exact issued_post_rate c (D := D) (n := n) hs (hc n).1
  · intro η X q j hq
    rw [hq, h.depth.1, ha, hb]
    rfl

end
end SectionConjecture.LogBound.SeedEstimates
