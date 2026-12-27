import SectionConjecture.LogBound.TraceCharts.WindowCover
import SectionConjecture.LogBound.TraceCharts.GraphLift
import SectionConjecture.LogBound.TraceCharts.LeafWindow

/-!
# Indexing the continued windows on a marked fibre

Trmean 190–255. The row number records the joint marking and the
window over that marking. At the two endpoints these numberings
are independent. Recover the points and evaluate in their given order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.GraphData

noncomputable section

open Filter Topology Trace InternalSheets
open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Window Schanuel.Pairing
open Schanuel.Circuit Pivot
open FullRows PriceRows SignedSamples RowLaws
open scoped Classical

variable {g n : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)} (G : GraphData g Λ S n)

/-- All the coordinates and the window index of a single fibre point. -/
def liftAt (z : Space g) (a : Sol (G.ρ z) G.D × Fin G.w) : G.Point :=
  G.mkPoint a.2 (z, G.coords a.1) ⟨a.1, rfl⟩

theorem liftAt_injective (z : Space g) : Function.Injective (G.liftAt z) := by
  intro a b h
  exact Prod.ext (G.separates z (congrArg (fun y : G.Point => y.1.2.1) h))
    (congrArg (fun y : G.Point => y.1.2.2) h)

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X}
  {I J : Type} {u v : Term (Atom I J)} {D : Branch (Atom I J)}
  {κ : ℝ} {hk : 2 ≤ κ} {b j : ℕ} {q : ℝ} {c : Parameters} {ι : Type}
  (m : MarkedRows hk b j n q (c.ordinary + c.privateDim))
  (x : Arch c b ι)

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

/-- Give the rows in the original order. The only injectivity needed
is on the pairs of markings and windows before taking coordinates. -/
theorem assigned_on [NeZero n] (hS : IsOpen S)
    {Wc : Space g × (Fin G.m → ℂ) → Fin G.w →
      Stack.Window B (units hk b j).lam (Branch.compile u) D}
    (hper : G.Periodic Wc)
    (hreg : ∀ i, ∀ p ∈ G.graph ∩ S ×ˢ Set.univ, ∃ N ∈ 𝓝 p,
      Regular (fun p => Wc p i) (G.graph ∩ S ×ˢ Set.univ ∩ N))
    (z : Space g) (a : Fin n ↪ Sol (G.ρ z) G.D × Fin G.w)
    (r : Fin n → SheetRow B u v m.L m.K) (hr : ∀ i, m.rows i = (r i).data)
    (he : ∀ i, (r i).Evaluates (Wc (z, G.coords (a i).1) (a i).2)
      m.ι m.e m.S (palette m x) q) :
    (G.coverOn hS hper hreg).Assigned m x v z := by
  refine ⟨G.liftAt z ∘ a, (G.liftAt_injective z).comp a.injective, fun i => rfl,
    fun i => ⟨r i, hr i, ?_⟩⟩
  have hp : (z, G.coords (a i).1) ∈ G.graph := ⟨(a i).1, rfl⟩
  have hw : (G.coverOn hS hper hreg).W ((G.liftAt z ∘ a) i) =
      Wc (z, G.coords (a i).1) (a i).2 := G.window_mk hper _ _ hp
  exact (congrArg (fun T => (r i).Evaluates T m.ι m.e m.S (palette m x) q) hw).mpr (he i)

end

end SectionConjecture.LogBound.TraceCharts.GraphData
