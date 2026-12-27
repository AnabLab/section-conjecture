import SectionConjecture.LogBound.SignedSamples.PhysicalCover
import SectionConjecture.LogBound.TorusLevels.PacketBlocks

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists
namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

open Construction ProgramModes

variable (hi : g.threshold ≤ i) {z : Regime}
  (V : Calendars r.window.toBand g.depth (r.round.k i) z)
  (T : ProgramTerms (2 * f.π.a) d g.Active)

open SignedSamples
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

open TraceRows Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot InternalSheets Scored Trace
attribute [local instance] TraceRows.Slots.outer_prob

namespace PacketBlocks

variable {g P hi V T} (b : g.PacketBlocks P hi V T)

/-- Supply the slice field of the packet from one physical sheet per active
outer observation, with a single trace bound for the whole packet. -/
theorem covers_of_sheet {ι : Type} [Fintype ι] (D₀ : Divisors f.π.A f.π.a ι)
    (hU : w.U ⊆ TraceRows.good D₀.M)
    {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀)
    (hr : ∀ α σ, r.window.admits α σ → (D₀.sections w.w.c).region.ContainsBoth
      (C * r.round.k i) (c₀ * (r.round.k i : ℝ) ^ σ))
    {N A : ℝ} (hA : 0 ≤ A) (m₀ : ℕ) (hm' : (m₀ : ℝ) + 2 ≤ N)
    (hsheet : ∀ n j (hn : (g.packetCounts P hi V T).start j ≤ n)
      (e : (g.packetCounts P hi V T).Key P j) (he : e.test = .H),
      let a := b.arc hn e he
      let W := ((g.packetCounts P hi V T).price n j e.ν e.alt e.test : ℝ)
      let h := (g.packetCounts P hi V T).len n j e.ν e.alt
      let level := units (P.two w.w) n j
      let cost := A * level.R / level.lam
      let depth := c₀ * (r.round.k i : ℝ) ^ e.alt.1.exponent
      let region := (D₀.sections w.w.c).region
      ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nonempty X)
        (bank : Scored.Bank X) (I J : Type) (u v : Term (FullRows.Atom I J)) (D₁ : ℝ)
        (axes : CommonAxes (a.internal W) f.π.a (C * r.round.k i)),
        let δ := SignalTerms.scores 1 (-(level.R * e.strike)) (Branch.compile v)
        bank.Heated level N ∧ BankSize (r.round.k i) n j D₁ X ∧
        8 * D₁ + 2 ≤ N ∧ u.size + v.size ≤ m₀ ∧
        ∀ᵐ o₀ ∂axes.slots.outerLaw Y n,
          (∃ j : P.Label, accepted (W := w.U) P.point.Z.points P.point.C.sample.s
            P.readings.shift j (o₀.1.1.comp (subq P.point.C.sample.s.L))) →
          ∀ τ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ,
            τ.toRingHom = o₀.1.1.comp (subq P.point.C.sample.s.L) →
          ∃ (Z : Type) (top : TopologicalSpace Z),
            letI := top
            T2Space Z ∧
            ∃ F : Cover Z h region.B (region.domain depth) bank level.lam (Branch.compile u) δ,
              (∀ z ∈ region.domain depth, ∀ y, F.π y = TraceRows.project region.B z →
                Bounds (F.W y) (Real.exp cost) (Real.exp cost) cost) ∧
              ∀ᵐ z ∂(tags P.Label).prod (Flags.PhaseTests.law f.π.a),
                accepted (W := w.U) P.point.Z.points P.point.C.sample.s P.readings.shift
                  z.1 τ.toRingHom →
              (∃ y ∈ region.C,
                F.Assigned (a.lead W z.1) (axes.slots.recover n (o₀, z)) v y) ∧
              ∃ y, F.Assigned (a.internal W z.1) (axes.slots.recover n (o₀, z)) v y ∧
                w.w.c.point (TraceRows.project region.B y) =
                  displaced w.w P D₀ τ z.1 (axes.vector o₀ z.2 z.1)) :
    b.Covers Y (TraceBounds.ofControl (D₀.sections w.w.c).region hC hc
      (rowControl N (rowRate m₀ A))) := by
  intro n j hn e he
  have hs := hsheet n j hn e he
  dsimp only at hs ⊢
  obtain ⟨X, _, _, _, bank, I, J, u, v, D₁, axes, hheat, hX, hD, hm, hrows⟩ := hs
  refine ⟨axes.slots, ?_⟩
  refine SignedSamples.covered_of_physical_rows _ _ D₀ axes hU
    (hr _ _ (b.arc hn e he).admits) hC hc hheat hX hD hm hm' hA ?_
  dsimp only
  filter_upwards [hrows] with o₀ h₀ active τ hτ
  obtain ⟨Z, top, hT, F, hF, hrest⟩ := h₀ active τ hτ
  exact ⟨Z, top, hT, F, _, _, _, (Real.exp_pos _).le, (Real.exp_pos _).le, le_rfl, le_rfl,
    le_rfl, hF, hrest⟩

end PacketBlocks
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
