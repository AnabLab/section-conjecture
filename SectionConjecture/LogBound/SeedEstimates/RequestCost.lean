import SectionConjecture.LogBound.SeedEstimates.SelectedAt
import SectionConjecture.LogBound.SeedEstimates.RequestedNotes

/-!
# Read the selected lifts at the ordinary request exponent

Use the same selected label in every factor and in the composite.
Both scale bounds follow from the orientation and the depth inequality.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}

namespace PairRequest

/-- The given selected order bounds both sides, even when the
realization of the marked family uses a smaller certificate. -/
theorem reads_at (r : PairRequest B E) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : r.Data u measured pk L) (c : Ctr) (l : L c)
      {β : ★ℝ} (h : S.Phase β) {b : ★Arena} {k : ℕ} (_o : OrientationData S.k β b k),
      Limited S.C → 2 * ((k + 3 : ℕ) : ★ℝ) ≤ S.C → ∀ (w : β ∈ Set.Icc S.b₀ S.b₁),
      a.leaf.SelectedNote pk k (r.selected.cost + r.selected.cost) c l w h := by
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a c l β h b k o lim depth w
  exact ‡(PairChart.selected_at (H := r.Y) (j := r.mark) (W := r.active) (V := r.idle)
    (L := fun _ : Unit => Unit) (r.selected.cost + r.selected.cost))
    a.lift (a.chart.single c l) () () h o lim depth
    (Nat.add_le_add a.bound a.bound) w

end PairRequest

theorem Requests.Reads.at_lift (read : q.Reads) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ j, (q.ask j).Data u measured pk L) (c : Ctr) (l : L c)
      {β : ★ℝ} (h : S.Phase β) {b : ★Arena} {k : ℕ} (_o : OrientationData S.k β b k),
      Limited S.C → 2 * ((k + 3 : ℕ) : ★ℝ) ≤ S.C → (∀ c, Nonempty (L c)) →
      ∀ (w : β ∈ Set.Icc S.b₀ S.b₁), (q.run a).SelectedNote pk k q.exponent c l w h := by
  have every := Filter.eventually_all.mpr fun j =>
    PairRequest.reads_at.{z,v} (q.ask j)
  unfold Reads at read
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a c l β h b k o lim depth live w
  have := o.giant
  have : Giant (swell S.k β) := ⟨o.jump.upper⟩
  have one : 1 ≤ S.C := le_trans (by push_cast; linarith [Nat.cast_nonneg (α := ★ℝ) k]) depth
  exact ‡read a lim one live k c l w h (fun j => ‡every j (a j) c l h o lim depth w)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
