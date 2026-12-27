import SectionConjecture.LogBound.SignedSamples.PhysicalCover
import SectionConjecture.LogBound.InternalSheets.ObservationDisk
import SectionConjecture.LogBound.PeriodBoxes.DivisorMetric
import SectionConjecture.LogBound.MarkedCatalogue.GateEntries

/-!
# The trace of an H entry on its actual paths

Trmean 190–268 and 316–323. Fix the period chart and the working
box before the key, then use the palette of each internal row to
choose its path. The lead and internal assignments refer to the
same cover and use the same recover map and raw strike.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

open TraceRows

open CostedLists Volume

namespace SignedSamples

open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot
open InternalSheets Scored Trace MarkedCatalogue Metric
attribute [local instance] TraceRows.Slots.outer_prob

variable {ι : Type} [Fintype ι] (o₀ : Origin f.π.A f.π.a)
  (cuts : ι → Cut f.π.A) (hg : 0 < f.π.a)

local notation "D₀" => Cut.divisors o₀ cuts hg
local notation "zone" => SectionChart.region (Divisors.sections D₀ w.c)

set_option maxHeartbeats 400000 in
/-- The same two lower thresholds apply at all H entries.
The internal input is assignment along the observed ray from
a representative of the division point. -/
theorem covered_at_entry (hU : U₀ ⊆ TraceRows.good (D₀).M) :
    ∃ L₀ K₀ : ℝ, ∀ {n j h : ℕ} {K L M q A₀ : ℝ}
      (a : ArcGates w P v n j h M q A₀) (price : ℝ)
      (axes : CommonAxes (a.internal price) f.π.a K),
      L₀ ≤ L → K₀ ≤ K → (zone).ContainsBoth K L →
    ∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {bank : Scored.Bank X}
      {I J : Type} {u v₀ : Term (FullRows.Atom I J)} {C c₀ N D₁ A : ℝ}
      (hC : 0 < C) (hc : 0 < c₀) {m₀ : ℕ},
      bank.Heated (units (P.two w) n j) N → BankSize (r.round.k i) n j D₁ X →
      8 * D₁ + 2 ≤ N → u.size + v₀.size ≤ m₀ → (m₀ : ℝ) + 2 ≤ N → 0 ≤ A →
    let level := units (P.two w) n j
    let cost := A * level.R / level.lam
    let δ := SignalTerms.scores 1 (-(level.R * q)) (Branch.compile v₀)
    (∀ᵐ x ∂axes.slots.outerLaw R n,
      (∃ l : P.Label, accepted (W := U₀) P.point.Z.points P.point.C.sample.s
        P.readings.shift l (x.1.1.comp (subq P.point.C.sample.s.L))) →
      ∀ φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ,
        φ.toRingHom = x.1.1.comp (subq P.point.C.sample.s.L) →
      ∃ (Z : Type) (top : TopologicalSpace Z),
        letI := top
        T2Space Z ∧
        ∃ F : Cover Z h (zone).B ((zone).domain L) bank level.lam (Branch.compile u) δ,
          (∀ z ∈ (zone).domain L, ∀ y, F.π y = TraceRows.project (zone).B z →
            Bounds (F.W y) (Real.exp cost) (Real.exp cost) cost) ∧
          ∀ᵐ z ∂(tags P.Label).prod (Flags.PhaseTests.law f.π.a),
            accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift
              z.1 φ.toRingHom →
          let obs := axes.slots.recover n (x, z)
          (∃ y ∈ (zone).C, F.Assigned (a.lead price z.1) obs v₀ y) ∧
          ∀ t ∈ (zone).D, TraceRows.project (zone).B t =
            w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift φ z.1 →
          let path := fun l => t + o₀.κ (axes.ray x z.2 z.1 l)
          ∀ ρ > 1, DifferentiableOn ℂ path (ball 0 ρ) →
            Set.MapsTo path (ball 0 ρ) ((zone).domain L) →
            F.Assigned (a.internal price z.1) obs v₀ (path 1)) →
      Covered (R := R) (w := w) (a.lead price) (a.internal price) axes.slots zone K L
        (TraceBounds.ofControl zone hC hc (rowControl N (rowRate m₀ A))).cost := by
  refine (CommonAxes.observation_disk zone o₀).elim fun L₀ h₀ => ?_
  refine h₀.elim fun K₀ hdisc => ?_
  refine ⟨L₀, K₀, ?_⟩
  intro n j h K L M q A₀ a price axes hL hK hr X _ _ _ bank I J u v₀ C c₀ N D₁ A
    hC hc m₀ ht hX hD hm hm' hA level cost δ hsheet
  refine covered_of_physical_rows (v := v) (bank := bank) (u := u) (v₀ := v₀)
    (a.lead price) (a.internal price) D₀ axes hU hr
    hC hc ht hX hD hm hm' hA ?_
  dsimp only
  filter_upwards [hsheet] with x hx active φ he
  refine (hx active φ he).elim fun Z hZ => ?_
  refine hZ.elim fun top htop => ?_
  let : TopologicalSpace Z := top
  have hT := htop.1
  refine htop.2.elim fun F hF => ?_
  refine ⟨Z, top, hT, F, _, _, _, (Real.exp_pos _).le, (Real.exp_pos _).le, le_rfl, le_rfl,
    le_rfl, hF.1, ?_⟩
  refine (exists_common_lifts w P D₀ hU φ).elim fun p₀ hp => ?_
  filter_upwards [hF.2] with z hz ha
  obtain ⟨hfirst, hsecond⟩ := hz ha
  obtain ⟨⟨hd, heq⟩, hdisp⟩ := hp z.1 ha
  obtain ⟨ρ, hρ, hdisk⟩ := hdisc axes hK z.1
  obtain ⟨hdiff, hmap, _, hend⟩ := hdisk L hL _ hd x z.2
  refine ⟨hfirst, _, hsecond _ hd heq ρ hρ hdiff hmap, ?_⟩
  rw [hend]
  exact hdisp _

end SignedSamples
end
end SectionConjecture.LogBound
