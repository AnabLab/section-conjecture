import SectionConjecture.LogBound.SeedEstimates.RequestedPairs

/-!
# Issuing the finite list of detector requests before the comparison world

For #2721 and doubt 3 of #3672. The ordinary input derivation specifies
which pass, detector and pair of rays to request at each position. Pullback
is accumulated down to those positions. A tensor uses disjoint positions
for its two children even if the detector repeats. Evaluation uses the
supplied charts literally, so the notes and the cost refer to one leaf.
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

/-- The slots, their requests and the exponent are ordinary data. Only
the interpretation of the requests uses the actual stage and lift charts. -/
structure Requests (B : Tests N) (E : Subtype P) (s : Input E.1.A (EmbeddingReturn E.1)) where
  Slot : Type
  [finite : Finite Slot]
  ask : Slot → PairRequest B E
  exponent : ℕ
  run [M : World] [Arith M] [BandRules M] [AutWorld M] [IndexWorld M]
    {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
    {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v} :
    (∀ i, (ask i).Data u measured pk L) → LeafData S Ctr L
  supplies [M : World] [Arith M] [BandRules M] [AutWorld M] [IndexWorld M]
    {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
    {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
    (a : ∀ i, (ask i).Data u measured pk L) : Supplies u measured pk L s.seed (run a)
  /-- At a good arithmetic scale the certificates already give the costs
  for every pick, before any displaced centres are specified. -/
  allBound [HodgeMetric.Rules] :
    ∀ᵂ M, ∀ [AutWorld M] [BandRules M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ i, (ask i).Data u measured pk L), S.Good → (run a).ReferenceCosts exponent
  bound [HodgeMetric.Rules] :
    ∀ᵂ M, ∀ [AutWorld M] [BandRules M] [IndexWorld M]
      {S : Transport.Scale} [Giant S.k] {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ i, (ask i).Data u measured pk L),
      Limited S.C → 1 ≤ S.C → (∀ c, Nonempty (L c)) → (run a).ReferenceCostsOn exponent pk

attribute [instance] Requests.finite

namespace Requests

variable {s t : Input E.1.A (EmbeddingReturn E.1)}

def pair (q : PairRequest B E) : Requests B E q.input where
  Slot := Unit
  ask := fun _ => q
  exponent := q.selected.cost + q.selected.cost
  run a := (a ()).leaf
  supplies a := (a ()).supplies
  allBound := by
    intro _
    eventually M =>
    intro _ _ _ S u measured Ctr pk L a good
    exact ‡(PairRequest.reference q) (a ()) good
  bound := by
    intro _
    eventually M =>
    intro _ _ _ S _ u measured Ctr pk L a hC hC1 live
    exact ‡(LeafData.pair_costs_at (R := E.1.A) (P := EmbeddingReturn E.1) (H := q.Y) (j := q.mark)
      (W := q.active) (V := q.idle))
      (a ()).lift (a ()).chart q.selected.cost hC hC1 (a ()).bound live

def unit (B : Tests N) (E : Subtype P) : Requests B E (unitInput E) where
  Slot := Empty
  ask := Empty.elim
  exponent := 0
  run _ := .unit _ _
  supplies _ := .unit
  allBound := by
    intro _
    eventually M =>
    intro _ _ _ S u measured Ctr pk L a good
    have := good.giant
    exact LeafData.unit_costs
  bound := by
    intro _
    eventually M =>
    intro _ _ _ S _ u measured Ctr pk L a hC hC1 live
    exact LeafData.unit_costs

def dual (p : Requests B E s) : Requests B E s.dual where
  Slot := p.Slot
  ask := p.ask
  exponent := p.exponent
  run a := (p.run a).dual
  supplies a := .dual (p.supplies a)
  allBound := by
    intro _
    eventually M =>
    intro _ _ _ S u measured Ctr pk L a good
    exact (‡p.allBound a good).dual
  bound := by
    intro _
    eventually M =>
    intro _ _ _ S _ u measured Ctr pk L a hC hC1 live
    exact (‡p.bound a hC hC1 live).dual

def tensor (p : Requests B E s) (q : Requests B E t) : Requests B E (s.tensor t) where
  Slot := p.Slot ⊕ q.Slot
  ask := Sum.elim p.ask q.ask
  exponent := p.exponent + q.exponent
  run a := (p.run (fun i => a (.inl i))).tensor (q.run (fun i => a (.inr i)))
  supplies a := .tensor (p.supplies (fun i => a (.inl i))) (q.supplies (fun i => a (.inr i)))
  allBound := by
    intro _
    eventually M =>
    intro _ _ _ S u measured Ctr pk L a good
    have := good.giant
    exact (‡p.allBound (fun i => a (.inl i)) good).tensor (‡q.allBound (fun i => a (.inr i)) good)
  bound := by
    intro _
    eventually M =>
    intro _ _ _ S _ u measured Ctr pk L a hC hC1 live
    exact (‡p.bound (fun i => a (.inl i)) hC hC1 live).tensor (‡q.bound (fun i => a (.inr i)) hC hC1 live)

end Requests

/-- One finite list on the terminal desk, with all charts still to be supplied. -/
def Derivation.requests {s : Input D.1.A (EmbeddingReturn D.1)}
    (h : Derivation d B.selection D s) (l : RefinementChain D E) :
    Requests B E (l.pull s) :=
  h.foldAt (Requests B E)
    (fun {_ _ _ _ _ _ _ _} _ r _ regular chosen chain =>
      Requests.pair ⟨_, _, _, _, _, _, _, _, r, regular, Classical.choice chosen, chain⟩)
    (Requests.unit B E) (fun _ => Requests.dual) (fun _ _ => Requests.tensor) l

variable {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (A : Type) [Field A], (E.1.A →+* A) → ModuleFlag A⸨X⸩ i}
    {p : Plan (Plan.evaluations E.1) i Y F}

/-- Apply the actual ordered origins proof, before any sampling. -/
def requests (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s) (c : p.tree.Code) :
    Requests B E (p.tree.input c).2 :=
  (Classical.choice ((origins_iff p).mp h) c).requests .nil

/-- A single ordinary maximum works for all later evaluations of the
requested pairs. The very same outputs give the prescribed supplies
and the bounds, including when several slots use the same detector. -/
theorem request_bound [HodgeMetric.Rules] (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s) :
    let q := requests.{z,v} p h
    ∃ n : ℕ, ∀ᵂ M, ∀ [AutWorld M] [BandRules M] [IndexWorld M]
      {S : Transport.Scale} [Giant S.k] {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ c j, ((q c).ask j).Data u measured pk L), Limited S.C → 1 ≤ S.C →
      (∀ c, Nonempty (L c)) → let b := fun c => (q c).run (a c)
      (∀ c, Supplies u measured pk L (p.tree.input c).2.seed (b c)) ∧
      (∀ c, (b c).ReferenceCostsOn n pk) := by
  intro q
  let n := Finset.univ.sup (fun c => (q c).exponent)
  have all := Filter.eventually_all.mpr fun c => (q c).bound
  refine ⟨n, ?_⟩
  eventually M =>
  intro _ _ _ S _ u measured Ctr pk L a hC hC1 live b
  refine ⟨fun c => (q c).supplies (a c), fun c => ?_⟩
  exact (‡all c (a c) hC hC1 live).mono (Finset.le_sup (f := fun c => (q c).exponent) (Finset.mem_univ c))

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
