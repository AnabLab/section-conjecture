import SectionConjecture.LogBound.CatalogueLevels.PhysicalOrders
import SectionConjecture.LogBound.CatalogueLevels.JointLayer
import SectionConjecture.LogBound.CatalogueLevels.RealizedGeometry

/-!
# Orders on the retained price board before the receiver permutation

Trlist 45–94, Proof-PrescribedRows §§3 and 8. Fix every raw
length on the original cloud before choosing the alternative for
each request, or the orders in which to read the markings. The only
length hypothesis is the count of markings before taking windows.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open MeasuredFlags OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

local instance rawOrdersSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance rawOrdersDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance rawOrdersArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

open Plant.Readings PriceBounds

variable {u} {N l₀ : ℕ}

local notation "Req" => Request (2 * f.π.a) d
local notation "A" => Req × Test

set_option maxHeartbeats 400000 in
/-- Simultaneous raw lengths and chart orders on the very same layer.
Specialize the alternative type to the packet's active triples with
their refinements, and the exponent to the second coordinate. The
length function under the cloud quantifier is `packetCounts.len`.

The marking hypothesis is exactly the count before taking windows.
For prescriptions it reduces by `Prescriptions.marks` to the lift count
and the one marking degree at the chosen alternative. -/
theorem raw_orders (Y : PhysicalLayer u N l₀) (i : ℕ) :
      let K : ℝ := r.round.k (a.index (u.index (i + 2)) (u.depth (i + 2)))
      let k' : ℝ := (((Register.schedule u r.round).scale i ^ 2 : ℕ) : ℝ)
      ∀ (Z : Type) [Fintype Z] (s : Z → ℝ) (V : ∀ z' : Z, WindowCalendar z K (s z'))
        (T : PriceRows.ProgramTerms (2 * f.π.a) d Z) (m : ℕ),
      let L := fun ν y => (T.marks m ν y : ℕ) * ((Y.packetSample i).priceBoard (V y) m).board.P
      (∀ ν y, 0 < L ν y) ∧
      (∀ᶠ l in (result u i).cloud,
        (fun ν y => (T.marks m ν y : ℕ) *
          (((V y).raw m).window (thin u i ((result u i).index l)) : ℕ)) = L) ∧
      ∀ (Γ : Type) [Fintype Γ] [Nonempty Γ] (alt : Req → Z) (n : Req → Test → ℕ+) (e : Req → Test → ℝ),
        (∀ c : A, s (alt c.1) = e c.1 c.2) →
        (∀ c : A, (T.marks m c.1 (alt c.1) : ℕ) = Plant.Readings.count Γ n c) →
        Nonempty (∀ c : A, WindowCalendar z k' (e c.1 c.2)) ∧
        ∀ W : ∀ c : A, WindowCalendar z k' (e c.1 c.2),
        ∃ o : ∀ c : A, Fin (L c.1 (alt c.1)) ≃ Fin (Plant.Readings.count Γ n c) ×
          Fin ((Y.V i).priceBoard (W c) m).board.P,
        ∀ ν j l, (entry Γ n (ν, j) (o (ν, j) l).1).1 =
          (entry Γ n (ν, .F) (o (ν, .F) l).1).1 := by
  intro K k' Z inst s V T m L
  have hk : K = k' := congrArg (fun n : ℕ => (n : ℝ)) (RowAssembly.Lists.scale u i)
  let len := fun l ν y => (T.marks m ν y : ℕ) *
    (((V y).raw m).window (thin u i ((result u i).index l)) : ℕ)
  have hL : ∀ᶠ l in (result u i).cloud, len l = L := by
    filter_upwards [(Y.packetSample i).all_counts m V] with l hl
    funext ν y
    exact congrArg (fun w : ℕ+ => (T.marks m ν y : ℕ) * (w : ℕ)) (hl y).1
  refine ⟨fun ν y => Nat.mul_pos (T.marks m ν y).pos
    ((Y.packetSample i).priceBoard (V y) m).count.pos, hL, ?_⟩
  intro Γ _ _ alt n e he hm
  refine ⟨⟨fun c => ?_⟩, ?_⟩
  · rw [← hk, ← he c]
    exact V (alt c.1)
  intro W
  let P := fun c => ((Y.V i).priceBoard (W c) m).board.P
  have hlen := (issued_products_iff Γ n (Y.packetSample i) (Y.V i) m T V W
    alt hk he hL (hL.mono fun _ h ν y => congrFun (congrFun h ν) y)).2 hm
  exact (physicalOrders_iff Γ n (fun ν => L ν (alt ν)) P).2 hlen

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
