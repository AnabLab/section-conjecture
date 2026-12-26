import SectionConjecture.LogBound.JointPlan.Centres.Lift
import SectionConjecture.LogBound.OrdinarySamples.Frames

/-!
# Ordinary estimates for the chosen lifts of Lemma 17.1

The test of §17.3 bounds entries and minors of the cleared list on the marked
tuple. Read the same list in the labels of each lift, with its own embedding.
Transporting to the common Hodge record preserves this certificate. The last
section identifies the generators and columns of the list in Lemma 12.2
with those used to define the lift chart.
-/

noncomputable section

namespace SectionConjecture.LogBound.MarkedPivots

open JetHeight

/-- The arithmetic test of §17.3 is preserved by relabelling rows.
Every tested minor on the new list is already a minor on the original list. -/
theorem Read.comp_rows {k σ τ τ' : Type} [Field k]
    {x : σ → k} {p : τ → MvPolynomial σ k} {e : k →+* ℂ}
    {R : ℕ} {T : ℝ} (h : Read x p e R T) (ρ : τ' → τ)
    (hρ : Nat.card τ' ≤ Nat.card τ) : Read x (p ∘ ρ) e R T := by
  refine ⟨h.centre, ?_⟩
  rintro ⟨a, j | ⟨n, rs, cs⟩⟩
  · exact h.logs ⟨a, .inl (ρ j.1, j.2)⟩
  · let m : Fin (Nat.card τ + 1) := ⟨n.val, n.isLt.trans_le (Nat.succ_le_succ hρ)⟩
    exact h.logs ⟨a, .inr ⟨m, ρ ∘ rs, cs⟩⟩

end SectionConjecture.LogBound.MarkedPivots

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence.Groups Equations.Jet
open Filter
attribute [local instance] Place.field

variable {S : MarkedWires.Shape} {h d R : ℕ}

/-- The actual algebraic list underlying a lift, before identifying its common and arc jets
with a reference Hodge record. The test of §17.3 uses all multiples of the cleared generators. -/
abbrev LiftChart.ReadOrdinary {v : Place} (a : LiftChart S h R v) (B : Scales.Band)
    (k : ℝ) : Prop :=
  OrdinaryAt B k R a.ordinary (Equations.Jet.equations R a.generators) v.embedding

/-- The §17.3 bounds for the original list are the bounds for the marked equation columns of
Lemma 17.1. The Hodge coordinate maps leave the ordinary centre and the embedding fixed. -/
theorem LiftChart.ordinaryAt_toJetDataOf {v : Place} (a : LiftChart S h R v)
    (H : Ranks.Hodge h d R) (c : LiftChart.Coordinates H.jets a.slices)
    {B : Scales.Band} {k : ℝ} (ha : a.ReadOrdinary B k) :
    let j := a.toJetDataOf H c
    OrdinaryAt B k R j.ordinary j.ordinaryEquationColumn j.embedding := by
  exact MarkedPivots.Read.comp_rows ha a.equationColumns (Nat.card_congr a.equationColumns).le

/-- Identify the retained lift with the common Hodge record of Lemma 17.1 at its own place.
Its ordinary certificate is unchanged apart from relabelling the equations. -/
theorem LiftGeometry.retained_data {e : Even h} {v w : Place}
    (a : LiftGeometry S e R v) (b : LiftGeometry S e R w)
    (l base eqs X out : ℝ)
    (hr : a.chart.SameRanks b.chart) (ho : b.omitted d = a.omitted d) (hR : 0 < R)
    {B : Scales.Band} {k : ℝ} (hb : b.chart.ReadOrdinary B k) :
    let data := a.data b d l base eqs X out hr ho hR
    data.jets.atPlace w ∧
      OrdinaryAt B k R data.jets.ordinary data.jets.ordinaryEquationColumn data.jets.embedding :=
  ⟨a.atPlace_data b d l base eqs X out hr ho hR, b.chart.ordinaryAt_toJetDataOf _ _ hb⟩

/-- Fix the Hodge record and read the arithmetic test on the good lifts before any choice of
sample. A single eventual condition gives the ordinary bound at the active size and at each
lift's own place in Lemma 17.1 and §23.8. -/
theorem LiftGeometry.exists_common_retained_data {e : Even h} {v : Place}
    (a : LiftGeometry S e R v) (l base eqs X out : ℝ)
    {J : ℕ → Type} (place : ∀ i, J i → Place)
    (lift : ∀ i j, LiftGeometry S e R (place i j))
    (hr : ∀ i j, a.chart.SameRanks (lift i j).chart)
    (ho : ∀ i j, (lift i j).omitted d = a.omitted d) (hR : 0 < R)
    {L : Filter ℕ} (G : ∀ i, Set (J i)) {B : Scales.Band} (u : ℕ → ℕ)
    (hg : ∀ᶠ i in L, ∀ j ∈ G i, (lift i j).chart.ReadOrdinary B (u i)) :
    ∃ data : ∀ i, J i → HodgeData S (a.hodge d l base eqs X out),
      (∀ i j, (data i j).jets.atPlace (place i j)) ∧
      ∀ᶠ i in L, ∀ j ∈ G i,
        let jet := (data i j).jets
        OrdinaryAt B (u i) R jet.ordinary jet.ordinaryEquationColumn jet.embedding := by
  refine ⟨fun i j => a.data (lift i j) d l base eqs X out (hr i j) (ho i j) hR,
    fun i j => a.atPlace_data (lift i j) d l base eqs X out (hr i j) (ho i j) hR, ?_⟩
  filter_upwards [hg] with i hi j hj
  exact (a.retained_data (lift i j) l base eqs X out (hr i j) (ho i j) hR (hi j hj)).2

end SectionConjecture.LogBound.JointPlan.Centres

namespace SectionConjecture.LogBound.JointPlan.Centres

open SAV Filter Topology OAI.NumberTheory.Transcendence
  OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations Equations.Jet
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry MarkedDraws MarkedCentres MarkedAgreement
open OAI.NumberTheory.Transcendence.Groups

attribute [local instance] Counterexample.Coordinates.completedAlgebra Packet.ground Packet.tower

/-- The receiving place of an algebraic field of coordinates (§17.3). -/
def Place.ofEmbedding {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (e : k →+* ℂ) : Place where
  K := k
  embedding := e
  algebraic x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom e.toRatAlgHom

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i q : ℕ}
  {P : Packet r E D B W t i q} {a : P.Label}
  {S : MarkedWires.Shape} {h R : ℕ}

open PeriodBounds PeriodBounds.ExactCosts Arith

/-- The cleared generators of (12.5) on the marked divided tuple. The same clearing factor
is used as in the priced list of all multiples at this cutoff. -/
def markedGenerators (H : D.ListOnOpen z α K e) (n R : ℕ) :
    (Fin T.chart.count ⊕ ↥(H.system.freeᶜ)) → MvPolynomial (Slots σ ρ f.π.a) k :=
  H.list.ground.clear (H.list.order n R) ∘ (T.level n).equations H.forms T.chart (2 ^ n)

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The cleared generators vanish at the very centre whose minors are priced in §17.3.
This is the monomial-one part of the list in Lemma 12.2. -/
theorem markedGenerators_vanish (C : Centre P a H) (hR : 0 < R)
    (j : Fin T.chart.count ⊕ ↥(H.system.freeᶜ)) :
    MvPolynomial.aeval (MarkedJets.entries C.g (r.level i))
      (markedGenerators H (r.level i) R j) = 0 := by
  have hc := MarkedJets.vanish C.g (r.level i) R (⟨⟨0, by simpa using hR⟩, j⟩)
  rw [Complexity.IntegralRows.multiples] at hc
  simpa [markedGenerators, Equations.Jet.equations] using hc

variable [Finite σ] [Finite ρ]

/-- At the actual complex embedding of a marked centre, combine its cleared algebraic equations
with a supplied smooth change and an arc as in Lemmas 12.2 and 17.1. The ordinary data are exactly
those of the arithmetic row, at every order. -/
def LiftChart.ofMarkedCentre (C : Centre P a H) (w : qbar →+* ℂ) (hR : 0 < R)
    (torusAndLie : (Fin h ⊕ Fin h) ↪ Slots σ ρ f.π.a)
    (equationColumns : S.equations.α ≃ MarkedAgreement.Labels H R)
    (inputColumns : S.inputs.α ≃ ScalarInputs (Slots σ ρ f.π.a) R)
    (displacement : Slots σ ρ f.π.a → PowerSeries ℂ)
    (displacement_zero : ∀ j, PowerSeries.constantCoeff (displacement j) = 0)
    (smoothVariables : FI)
    (smoothSystem : Relations.System ℂ smoothVariables.α h)
    (smoothCentre : smoothVariables.α → ℂ) (smoothAt : smoothSystem.At smoothCentre)
    (change : ∀ j : Fin R, Ambient.Change (j.val + 1)
      ((w.comp C.ext.toQ) ∘ MarkedJets.entries C.g (r.level i))
      (MvPolynomial.map (w.comp C.ext.toQ) ∘ markedGenerators H (r.level i) R)
      smoothSystem smoothCentre) :
    LiftChart S h R (Place.ofEmbedding (w.comp C.ext.toQ)) := by
  classical
  letI := Fintype.ofFinite (Slots σ ρ f.π.a)
  letI := Fintype.ofFinite (Fin T.chart.count ⊕ ↥(H.system.freeᶜ))
  exact {
    pointVariables := FI.of (Slots σ ρ f.π.a)
    equationGenerators := FI.of (Fin T.chart.count ⊕ ↥(H.system.freeᶜ))
    torusAndLie := torusAndLie
    ordinary := MarkedJets.entries C.g (r.level i)
    generators := markedGenerators H (r.level i) R
    vanish := markedGenerators_vanish C hR
    equationColumns := equationColumns
    inputColumns := inputColumns
    displacement := displacement
    displacement_zero := displacement_zero
    smoothVariables := smoothVariables
    smoothSystem := smoothSystem
    smoothCentre := smoothCentre
    smoothAt := smoothAt
    change := change }

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Finite σ] [Finite ρ] in
/-- At the marked embedding, the arithmetic row certifies exactly the ordinary generators used
by `LiftChart.ofMarkedCentre` at each order of Lemma 17.1. -/
theorem ordinaryAt_markedGenerators (C : Centre P a H) (w : qbar →+* ℂ)
    (hp : OrdinarySamples.Passed C R w) :
    OrdinaryAt r.window.toBand (r.round.k i) R (MarkedJets.entries C.g (r.level i))
      (Equations.Jet.equations R (markedGenerators H (r.level i) R)) (w.comp C.ext.toQ) := by
  have hrows : H.list.rows (r.level i) R =
      Equations.Jet.equations R (markedGenerators H (r.level i) R) :=
    H.list.multiples (r.level i) R
  exact (congrArg (fun rows => OrdinaryAt r.window.toBand (r.round.k i) R
    (MarkedJets.entries C.g (r.level i)) rows (w.comp C.ext.toQ)) hrows).mp hp

end SectionConjecture.LogBound.JointPlan.Centres

end
