import SectionConjecture.LogBound.SeedEstimates.CompositeNotes
import SectionConjecture.LogBound.SeedEstimates.RequestedLeaves
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MovingCusp

/-!
# A geometric note for each ordered input request

For #2721 and #3672, trcal 400–403. At each occurrence take the notes of
all the requested pairs at one lift and phase. Use the original evaluation
of the request and its ordinary exponent throughout.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid PadCalculus
open scoped LaurentSeries

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {s t : Input E.1.A (EmbeddingReturn E.1)}

namespace Requests

def Reads (p : Requests.{z,v} B E s) : Prop :=
  ∀ᵂ M, ∀ [AutWorld M] [BandRules M] [IndexWorld M]
    {S : Transport.Scale} [Giant S.k] {u : Stage E.1.A (EmbeddingReturn E.1) S}
    {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
    (a : ∀ i, (p.ask i).Data u measured pk L), Limited S.C → 1 ≤ S.C →
    (∀ c, Nonempty (L c)) → ∀ (m : ℕ) (c : Ctr) (l : L c) {β : ★ℝ} [Giant (swell S.k β)]
    (w : β ∈ Set.Icc S.b₀ S.b₁) (h : S.Phase β),
    (∀ i, (a i).leaf.SelectedNote pk m
      ((p.ask i).selected.cost + (p.ask i).selected.cost) c l w h) →
    (p.run a).SelectedNote pk m p.exponent c l w h

theorem reads_pair (q : PairRequest B E) : (pair.{z,v} q).Reads := by
  unfold Reads
  eventually M =>
  intro _ _ _ S _ u measured Ctr pk L a _ _ _ m c l β _ w h read
  exact read ()

theorem reads_unit (B : Tests N) (E : Subtype P) : (unit.{z,v} B E).Reads := by
  unfold Reads
  eventually M =>
  intro _ _ _ S _ u measured Ctr pk L a _ _ _ m c l β _ w h _
  exact ‡LeafData.selected_unit pk m c l w h

theorem Reads.dual {p : Requests B E s} (r : p.Reads) : p.dual.Reads := by
  have : HodgeMetric.Rules := HodgeMetric.rules
  unfold Reads at *
  eventually M =>
  intro _ _ _ S _ u measured Ctr pk L a lim one live m c l β _ w h read
  have cost := ‡p.bound a lim one live
  exact ‡LeafData.SelectedNote.dual (cost.dormant c) (‡r a lim one live m c l w h read)

theorem Reads.tensor {p : Requests B E s} {q : Requests B E t} (r : p.Reads) (z : q.Reads) :
    (p.tensor q).Reads := by
  have : HodgeMetric.Rules := HodgeMetric.rules
  unfold Reads at *
  eventually M =>
  intro _ _ _ S _ u measured Ctr pk L a lim one live m c l β _ w h read
  let x : ∀ i, (p.ask i).Data u measured pk L := fun i => a (.inl i)
  let y : ∀ i, (q.ask i).Data u measured pk L := fun i => a (.inr i)
  exact ‡LeafData.SelectedNote.tensor
    ((‡p.bound x lim one live).dormant c) ((‡q.bound y lim one live).dormant c)
    (‡r x lim one live m c l w h (fun i => read (.inl i)))
    (‡z y lim one live m c l w h (fun i => read (.inr i)))

private theorem transport_reads (e : s = t) {q : Requests.{z,v} B E t} (h : q.Reads) :
    Reads ((congrArg (Requests.{z,v} B E) e).mpr q) := by
  subst t
  exact h

end Requests

theorem Derivation.reads {s : Input D.1.A (EmbeddingReturn D.1)}
    (g : Derivation d B.selection D s) (r : RefinementChain D E) :
    (g.requests.{z,v} r).Reads := by
  induction g with
  | pair => exact Requests.reads_pair _
  | unit =>
    simp only [Derivation.requests, Derivation.foldAt]
    exact Requests.transport_reads r.pull_unit (Requests.reads_unit B E)
  | pull i _ ih => exact ih (.step i r)
  | dual _ ih =>
    simp only [Derivation.requests, Derivation.foldAt]
    exact Requests.transport_reads (r.pull_dual _) (ih r).dual
  | tensor _ _ ih jh =>
    simp only [Derivation.requests, Derivation.foldAt]
    exact Requests.transport_reads (r.pull_tensor _ _) ((ih r).tensor (jh r))

/-- Read the composite at its own ordinary exponent, using just the
selected pairs of that input in the same order as `requests`. -/
theorem requested_notes {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s) (c : p.tree.Code) :
    (requests.{z,v} p h c).Reads := by
  unfold requests
  exact Derivation.reads _ _

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
