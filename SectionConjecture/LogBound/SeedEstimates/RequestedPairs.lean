import SectionConjecture.LogBound.SeedEstimates.InputOrigins
import SectionConjecture.LogBound.SeedEstimates.SelectedRays
import SectionConjecture.LogBound.SeedEstimates.ReferenceCosts

/-!
# A selected detector after the actual chain of changes of desk

For #2721 and doubt 3 of #3672. Both arms have the same marked
return at the original point. Every subsequent pullback acts on that
return and on both specializations. A request keeps the original
detector order, hence its ordinary certificate cost.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid
open scoped LaurentSeries

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D E : Subtype P}
    [Tangent.Current]

namespace RefinementChain

/-- Follow the same ordered passes as the input pullback. -/
def back (l : RefinementChain D E) : EmbeddingReturn E.1 → EmbeddingReturn D.1 := by
  induction l with
  | nil => exact id
  | @step D E F i _ ih => exact fun p => (ih p).pass (Desk.arrow (show D.1 ≤ E.1 from i))

/-- Restrict the value of every coefficient on the final desk. -/
def restrict (l : RefinementChain D E) {A : Type} [CommRing A] :
    (E.1.A →+* A) → (D.1.A →+* A) := by
  induction l with
  | nil => exact id
  | @step D E F i _ ih =>
    exact fun ψ => (ih ψ).comp (Desk.arrow (show D.1 ≤ E.1 from i)).ψ

theorem pull_pair (l : RefinementChain D E)
    {n : FI} {Y : HodgeEstimate n} (j : EmbeddingReturn D.1 → EmbeddingReturn Y.B.D)
    (W V : ∀ (A : Type) [Field A], (D.1.A →+* A) → FormalTransport A n) :
    l.pull ⟨_, _, _, .pair n Y j W V⟩ =
      ⟨_, _, _, .pair n Y (fun p => j (l.back p))
        (fun A _ ψ => W A (l.restrict ψ)) (fun A _ ψ => V A (l.restrict ψ))⟩ := by
  induction l with
  | nil => rfl
  | @step D E F i _ ih =>
    let f := Desk.arrow (show D.1 ≤ E.1 from i)
    exact ih (fun p => j (p.pass f)) (fun A _ ψ => W A (ψ.comp f.ψ))
      (fun A _ ψ => V A (ψ.comp f.ψ))

end RefinementChain

variable {N : Generators d} {B : Tests N}

/-- Read the bound on the actual selected detector, before choosing a stage. -/
def Tests.Selected.cost {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {w : DetectorData X Y} {f : Pass D.1 X.X.H} {a : Y.ι} {c : D.1.A}
    {r : Detector.Ray w f a c} (h : B.Selected D r) : ℕ := by
  cases h with
  | @mk X f x m => exact (B X f x).t.eval m

/-- One occurrence on the final desk. The chosen witness retains the
generator, its original pass and the order used to compute the bound. -/
structure PairRequest (B : Tests N) (E : Subtype P) where
  D : Subtype P
  X : SystemData
  n : FI
  Y : HodgeEstimate n
  w : DetectorData X Y
  f : Pass D.1 X.X.H
  axis : Y.ι
  slope : D.1.A
  ray : Detector.Ray w f axis slope
  regular : ray.Regular
  selected : B.Selected D ray
  chain : RefinementChain D E

namespace PairRequest

variable (q : PairRequest B E)

/-- The two arms as actually used on the final desk. -/
abbrev input := q.chain.pull q.ray.input

abbrev mark (p : EmbeddingReturn E.1) := q.w.give ((q.chain.back p).pass q.f)

abbrev active (A : Type) [Field A] (ψ : E.1.A →+* A) :=
  q.ray.active A (q.chain.restrict ψ)

abbrev idle (A : Type) [Field A] (ψ : E.1.A →+* A) :=
  Detector.idle q.w q.f A (q.chain.restrict ψ)

theorem input_eq :
    q.input = ⟨_, _, _, .pair q.n q.Y q.mark q.active q.idle⟩ :=
  q.chain.pull_pair (fun p => q.w.give (p.pass q.f)) q.ray.active (Detector.idle q.w q.f)

section

variable [M : World] [Arith M] [BandRules M] [AutWorld M] [IndexWorld M]
    {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
    {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}

/-- The two marked lifts at this occurrence. The same displacement
chart determines the permitted notes and their labelled gauge. -/
structure Data (u : Stage E.1.A (EmbeddingReturn E.1) S) (measured : Set S.Pick)
    (pk : Ctr → S.Pick) (L : Ctr → Type v) where
  i : Ix
  [finite : Finite i.E]
  family : EstimateFamily i
  lift : PairLift u measured family q.Y q.mark q.active q.idle
  chart : PairChart lift pk L
  bound : lift.cost ≤ q.selected.cost

attribute [instance] Data.finite

variable {q}

def Data.leaf (a : q.Data u measured pk L) : LeafData S Ctr L := .pair a.lift a.chart

theorem Data.supplies (a : q.Data u measured pk L) :
    Supplies u measured pk L q.input.seed a.leaf := by
  rw [q.input_eq]
  exact .pair a.lift a.chart

end

/-- The cost is fixed by the request. It applies to every later
realization of that request at its actual reference picks. -/
theorem reference [HodgeMetric.Rules] :
    ∀ᵂ M, ∀ [AutWorld M] [BandRules M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : q.Data u measured pk L),
      S.Good → a.leaf.ReferenceCosts (q.selected.cost + q.selected.cost) := by
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a good
  exact ‡(LeafData.pair_costs (R := E.1.A) (P := EmbeddingReturn E.1) (H := q.Y) (j := q.mark) (W := q.active) (V := q.idle))
    a.lift a.chart q.selected.cost good a.bound

end PairRequest

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
