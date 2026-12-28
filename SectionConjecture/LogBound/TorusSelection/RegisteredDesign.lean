import SectionConjecture.LogBound.TorusExpansion.SeedLedger
import SectionConjecture.LogBound.MarkedCharts.SeedOrders
import SectionConjecture.LogBound.TorusLevels.OrdinaryOrigin
import SectionConjecture.LogBound.TorusSelection.SeedMatch

/-!
# Register both sets of banks on the original event lists

Trmark 188–219 and trmean 190–268. The same common design supplies the
actual sequence and each seed receipt. Keep the pair together on the
receiver side, even if two choices of design have the same sequence.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}
variable {a : StageAt e} {u : RegisterAt a}
variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
open MarkedTransfer TorusCharts TraceCharts TorusExpansion TorusExpansion.Interpolation
open MovingGates MarkedCharts Projection.Geometry MarkedSystems InverseChart
open OAI.NumberTheory.Transcendence.Arith Puiseux TorusLevels LocalSplitting
open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback TorusSamples
attribute [local instance] PairPatch.ring PairPatch.alg

variable [IsAlgClosed k]
  {q : WorkingAt z} {v : BudgetAt z}


open OAI.AlgebraicGeometry.ZilberPink.Nonstandard
attribute [local instance] TraceCharts.SpreadSheets.domain

set_option maxHeartbeats 400000 in
/-- The spread, all banks and the receiver data producing a sequence.
The lower marking level is one on every seed, as in the site estimates. -/
inductive RegisteredDesign (q : WorkingAt z) (v : BudgetAt z) : Type 1 where
  | mk
      {nᵣ N : ℕ} {Vᵣ : Universal (target f.π.toProjector) nᵣ} {Uᵣ : ScalarOpen Vᵣ.family}
      {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
      [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ Lᵣ}
      {Sd : Type} {Jᵣ Iᵣ Hᵣ : Sd → Type} {D : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
      {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ι : Type} {zᵣ : ι → l.T.R}
      {C : (Centre.Paths.jointPaths D).OnCover sᵣ zᵣ σᵣ}
      [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
      {lines : SeedLines C} [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]
      [IsDomain Bᵣ.ring] [Nontrivial (C.P.Cover Bᵣ.ring)]
      [Module.Free (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
      [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
      [Fintype Sd] {K₀ : IntermediateField ℚ k} {ν : Parameters l.T.origin (fun y : e.Y => y.val)}
      {m₀ c₀ : ℕ}
      {Q : ArcInput (Reserved.points (Slots e.Y e.Y f.π.a) (Fin (2 * f.π.a))) K₀ z.J a.R₀}
      {A : OnTower Q.ground z.hv z.hw (fun y : e.Y => y.val) ν m₀}
      {B : PairPatch l.T C.P.d ((fun y : e.Y => y.val) ∘ ν.index) ν.coord}
      {H₀ : B.RightData} {Y : Interpolation A c₀ z.data}
      {R₀ ε δ : ℝ} {F : ∀ t, SeedFrames (lines.line t).cage.W}
      {lifts : ℕ+} {r₀ : ℕ} {charge : ℝ}
      {V₀ : IntermediateField ℚ qbar} [FiniteDimensional ℚ V₀]
      (design : GateSequence.CommonDesign a.r q.E z.B q.t a.d e.g.roof q.Hl q.w v.regime
        (SpreadSheets.Base (C.P.fromSpread Bᵣ.ring)) lifts (Division.Slots e.Y e.Y f.π.a)
        r₀ charge V₀)
      (origin : design.Origins)
      (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
      (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring))
      (ledger : ∀ n i hi ha P Ce,
        SeedLedger lines B H₀ Y a.r (design.lists n) hi P Ce R₀ ε δ F
          (fun _ => 1) (fun _ => le_rfl) (SeedFrames.bottomProduct F 1).val lifts
          (design.common n i hi ha P Ce))

namespace RegisteredDesign

set_option maxHeartbeats 400000 in
/-- Issue the framed design and read its receipts on exactly those entries. -/
def issue (d : RegisteredDesign q v) : Σ b : SequenceAt q v, Registration b := by
  cases d
  rename_i design origin hopen hlifts ledger
  exact ⟨design.direct.framed.issue, .seeds ⟨hopen, hlifts, fun n i hi ha P Ce =>
    (ledger n i hi ha P Ce).receipt (design.ordinary n i hi ha P Ce)
      (design.blocks n i hi ha P Ce) (design.slices n i hi ha P Ce)⟩⟩

variable (ok : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
  {q : WorkingAt z} {v : BudgetAt z}, RegisteredDesign q v → Prop)

/-- Packet production supplies a design and its agreement with the booked data. -/
def issued (b : SequenceAt q v) : Prop :=
  ∃ d : RegisteredDesign q v, ok d ∧ d.issue.1 = b

/-- The condition belongs to the very registration used to test the receiver.
One equality transports the sequence and its dependent registration. -/
def keep (b : SequenceAt q v) (r : Registration b) : Prop :=
  ∃ d : RegisteredDesign q v, ok d ∧ d.issue = ⟨b, r⟩

/-- Derive the original framing obligation from a design. -/
theorem packets (d : RegisteredDesign q v) (hd : ok d) : Packets q v (issued ok) := by
  cases d
  rename_i design origin hopen hlifts ledger
  exact ⟨_, inferInstance, inferInstance, _, design.direct.framed,
    .mk design origin hopen hlifts ledger, hd, rfl⟩

/-- No change of registration is permitted between issuance and acceptance. -/
theorem registration {b : SequenceAt q v} (h : issued ok b) :
    ∃ r : Registration b, keep ok b r := by
  obtain ⟨d, hd, rfl⟩ := h
  exact ⟨d.issue.2, d, hd, rfl⟩

end RegisteredDesign

namespace Certificates
variable (K : Certificates e) (ok : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
  {q : WorkingAt z} {v : BudgetAt z}, RegisteredDesign q v → Prop)

/-- Use the given chart, site, model and budget predicates. The final two
fields record the design and the realized lists of that design. -/
def withDesigns : Certificates e where
  chart := K.chart
  site := K.site
  model := K.model
  prices := K.prices
  blocks := RegisteredDesign.issued ok
  accepted := onEvents (seedTests (RegisteredDesign.keep ok))

/-- With the registered designs in hand, use their own framed family
for the packet task. No further choice of window order is needed. -/
theorem registered_packets
    (make : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      (q : WorkingAt z) (v : BudgetAt z), K.prices q v → ∃ d : RegisteredDesign q v, ok d) :
    (K.withDesigns ok).packetsTask := by
  intro a u z q v hp
  obtain ⟨d, hd⟩ := make q v hp
  exact RegisteredDesign.packets ok d hd

/-- Each issued sequence has the registration of its originating design. -/
theorem registered_match : (K.withDesigns ok).matchTask := by
  refine (K.withDesigns ok).match_of_seeds (RegisteredDesign.keep ok) ?_ ?_
  · intro a u z q v b h
    exact RegisteredDesign.registration ok h.blocks
  · intro a u z q v b φ lists h
    exact h

/-- Recover the order, the receiver pin and the geometry of the same
registered choice, before taking a restriction to any single entry. -/
theorem registered_receiver {b : SequenceAt q v} {φ : Rule b}
    (h : (K.withDesigns ok).receiver b φ) :
    ∃ (d : RegisteredDesign q v) (r : Registration b) (x : b.EventChoices),
      ok d ∧ d.issue = ⟨b, r⟩ ∧ x.Pinned ∧ r.tests.Holds x ∧
      ∀ n i hi ha P C,
        let _ := e.g.place.valuation
        (x.lists q.L z.hv e.g.place e.pair le_rfl n i hi ha P C).Realizes
          (φ n i hi ha P C) := by
  obtain ⟨T, x, ⟨r, ⟨d, hd, he⟩, rfl⟩, hx, ht, hu⟩ :=
    (K.withDesigns ok).events_of_receiver (seedTests (RegisteredDesign.keep ok))
      (fun _ _ _ h => h) h
  exact ⟨d, r, x, hd, he, hx, ht, hu⟩

end Certificates
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
