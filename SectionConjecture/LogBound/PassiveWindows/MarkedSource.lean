import SectionConjecture.LogBound.PassiveWindows.MarkedCalibration
import SectionConjecture.LogBound.PassiveWindows.TemplateCosts

/-!
# The native source at the arithmetic positions

Proof-TemplateProducts §6, Proof-NativePanel §4, trmean 37–109
and trchoice 425–438. Install the terms on the charts of the
actual group. Each scalar and each distance error is charged
once per marking, at the same divisor as the program. The order
at infinity can include the permutation to the arithmetic list.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks
open Schanuel.Pairing WindowErrors FinitePanels Volume OperandTests
open scoped Classical

local instance markedInterpolation : InterpolationSystem := recovery.sky

attribute [local instance] Arch.nonzero
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

open ArchDecay

variable {m d n : ℕ} {r : Regime} {k : ℝ} {Γ : Type}
  {β ε : ℝ} {z : UnitAddTorus (Fin d)} {X : Γ → ℝ} {op : Operands.{1} n}
  {q : Grouped r k d}

/-- One physical source. The unstruck price operand is the one
used in the comparisons of both orders. The recorded errors are
on the full arrays prior to taking individual windows. -/
structure MarkedSource (q : Grouped r k d) (m : ℕ) (z : UnitAddTorus (Fin d))
    (X : Γ → ℝ) (op : Operands.{1} n) (β ε : ℝ) where
  [nz : NeZero q.P]
  α : Type
  u : Term α
  v : Term α
  p : ∀ j, Factors (q.v j)
  a : ∀ j, Terms u v (p j)
  e : Fin n ≃ Fin q.n
  lift : Fin q.m → Γ
  hn : 0 < n
  hr : 0 < signal k m
  same : prices a e hn hr = op
  b : ∀ j, Hall (q.v j).F.C ((q.v j).Y ◇ (p j).q.reg)
  scale : ∀ j, (q.v j).R = signal k (m + 3)
  first : ∑ j, dist ((a j).program.output u) (a j).moving ^ 2 ≤ q.m * (β * signal k m) ^ 2
  second : ∑ j, dist ((a j).program.output v) (a j).target ^ 2 ≤ q.m * (β * signal k m) ^ 2
  cost : ∑ j, ((p j).program.cost z) ^ 2 ≤ q.m * (ε / 8 * signal k m) ^ 2
  scalar : ∑ j, dist (p j).b (b j) ^ 2 ≤ q.m * (ε / 8 * signal k m) ^ 2
  geometric : ∑ j, ((a j).geometric (b j) - X (lift j) * signal k m) ^ 2 ≤
    q.m * (ε / 8 * signal k m) ^ 2

namespace MarkedSource

variable (s : MarkedSource q m z X op β ε)

/-- Marking and window at each physical position. -/
def order : Fin n ≃ Fin q.m × Fin q.P := s.e.trans q.order

/-- The lift of this position, independent of the window within
the marking. -/
def index (l : Fin n) : Γ := s.lift (s.order l).1

/-- Use exactly the array order that witnesses the price equality.
Both calibration terms are still divided by the source signal. -/
def native (he : 0 ≤ ε) : NativeSource q m z (X ∘ s.index) op β ε := by
  letI := s.nz
  have hp : 0 ≤ ε / 8 := by positivity
  exact ⟨s.α, s.u, s.v, s.p, s.a, s.e, s.hn, s.hr, s.same, s.b, s.scale, s.first, s.second,
    s.cost, rms_markings s.order s.hr hp (fun j => dist (s.p j).b (s.b j)) s.scalar,
    rms_calibrated s.order s.hr hp s.lift (fun _ => rfl) X
      (fun j => (s.a j).geometric (s.b j)) s.geometric⟩

/-- Construct the marked source directly from the two gated
templates at infinity. The placement error is absolute and is
divided by the source signal only once. The scalar and geometric
estimates refer to the same list of charts as the template. -/
def ofTemplate [NeZero q.P] {p : ∀ j, Factors (q.v j)} {α : Type}
    {C K ζ η₁ ξ : ℝ} {hC : 0 < C}
    (B : GatedTrees.Pair α hC K ζ) (hR : 0 < signal k m)
    (a : ∀ j, Terms (B.term (signal k m) false) (B.term (signal k m) true) (p j))
    (G : ∀ j, ScanReading.Product (q.v j).F.W (a j).X)
    (hG : ∀ j, Rate (G j) (signal k m * C))
    (V : ∀ j, α → (beltP q.P (q.v j).w.m ◇ (a j).X) ⇝ (beltP q.P (q.v j).w.m ◇ (a j).X))
    (ho : ∀ j, V j B.o = idG) (hv : ∀ j i, Within (V j i) (signal k m * K))
    (hA : ∀ j, (a j).A = GatedTrees.archCode (G := G j) B hR (V j) (ho j))
    {γ : Type} (E : Bool → SignalTerms.Tree γ)
    (U : ∀ j, γ → (beltP q.P (q.v j).w.m ◇ (a j).X) ⇝ (beltP q.P (q.v j).w.m ◇ (a j).X))
    (x₀ : ∀ j, γ → Cell (q.v j).F.W (beltP q.P (q.v j).w.m ◇ (a j).X))
    (hT : ∀ j e, dist ((B.tree e).value fun i =>
        (V j i).enter ((ScanReading.Product.origin _ (beltP q.P (q.v j).w.m)).prod (G j)).x)
      ((E e).value fun l => (U j l).enter (x₀ j l)) ≤ ξ)
    (hη₁ : 0 ≤ η₁)
    (hx : ∑ j, dist (a j).moving ((E false).value fun l => (U j l).enter (x₀ j l)) ^ 2 ≤
      q.m * (η₁ * signal k m) ^ 2)
    (hy : ∑ j, dist (a j).target ((E true).value fun l => (U j l).enter (x₀ j l)) ^ 2 ≤
      q.m * (η₁ * signal k m) ^ 2)
    (hβ : ζ + (η₁ + ξ / signal k m) ≤ β)
    (e : Fin n ≃ Fin q.n) (lift : Fin q.m → Γ) (hn : 0 < n)
    (same : prices a e hn hR = op)
    (b : ∀ j, Hall (q.v j).F.C ((q.v j).Y ◇ (p j).q.reg))
    (scale : ∀ j, (q.v j).R = signal k (m + 3))
    (cost : ∑ j, ((p j).program.cost z) ^ 2 ≤ q.m * (ε / 8 * signal k m) ^ 2)
    (scalar : ∑ j, dist (p j).b (b j) ^ 2 ≤ q.m * (ε / 8 * signal k m) ^ 2)
    (geometric : ∑ j, ((a j).geometric (b j) - X (lift j) * signal k m) ^ 2 ≤
      q.m * (ε / 8 * signal k m) ^ 2) :
    MarkedSource q m z X op β ε :=
  let h := full_costs_of_template B hR a G hG V ho hv hA E U x₀ hT hη₁ hx hy hβ
  ⟨α, B.term _ false, B.term _ true, p, a, e, lift, hn, hR, same, b, scale, h.1, h.2, cost,
    scalar, geometric⟩

end MarkedSource

end
end SectionConjecture.LogBound.PassiveWindows
