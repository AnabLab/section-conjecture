import SectionConjecture.LogBound.InternalSheets.GateEndpoints
import SectionConjecture.LogBound.SignedSamples.Covered

/-!
# The two endpoint checks on a slice of the marked sample

Lemma 22.4 and Proof-InternalTrace. To supply a slice of the cover,
identify the two families of actual point gates on their respective
fibres. The same price is read from the remaining complex variables.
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

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows

open CostedLists Volume

namespace SignedSamples
variable {w P v R} {h : ℕ} {q : ℝ}
  (lead internal : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim))

attribute [local instance] TraceRows.Slots.outer_prob

open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot
open InternalSheets Scored Trace

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {bank : Scored.Bank X}
  {I J : Type} {u v₀ : Term (FullRows.Atom I J)}
  {δ : Branch (FullRows.Atom I J)} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  {region : Region f.π.a} {K L M : ℝ}
  (slots : Slots v f.π.a) (o₀ : slots.Outer n)
  (F : Cover Y h region.B (region.domain L) bank (units (P.two w) n j).lam
    (Branch.compile u) δ)

omit [NumberField f.π.F] in
/-- Construct the exact slice requested by `Covered`. No equality
of log volumes is assumed. The active hypothesis is just the original
working event on the label and the restricted embedding. -/
theorem fibre_of_gates (hδ : δ = SignalTerms.scores 1 (-q) (Branch.compile v₀))
    (hr : region.ContainsBoth K L) (a : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
    (ha : a.toRingHom = o₀.1.1.comp (subq P.point.C.sample.s.L))
    (x : P.Label → Space f.π.a) (wind : Winding f.π.a)
    (he : ∀ᵐ z ∂(tags P.Label).prod (Flags.PhaseTests.law f.π.a),
      accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift z.1 a.toRingHom →
      (x z.1 ∈ region.D ∧ TraceRows.project region.B (x z.1) =
        w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift a z.1) ∧
      (∃ y ∈ region.C, F.Assigned (lead z.1) (slots.recover n (o₀, z)) v₀ y) ∧
      F.Assigned (internal z.1) (slots.recover n (o₀, z)) v₀
        (x z.1 + region.κ (Trace.angle K (wind.radians z.2))))
    (k₀ E₀ Γ ω σ : ℝ)
    (hf : Format bank (Stack.Window.Rows (Branch.compile u) δ)
      (Stack.Window.Cols (Branch.compile u) δ) (Cover.outerPrice (P.two w) j slots o₀)
      k₀ (units (P.two w) n j).R E₀)
    (hb : ∀ z ∈ region.domain L, ∀ y, F.π y = TraceRows.project region.B z → Bounds (F.W y) Γ ω σ)
    (hs : coef (Branch.compile u) δ * Γ ^ 2 * (Real.exp σ * ω) ≤
      Real.exp ((units (P.two w) n j).R * E₀ / (units (P.two w) n j).lam))
    (hp : (units (P.two w) n j).lam * σ ≤ (units (P.two w) n j).R * E₀)
    (hc : 3 * E₀ + E₀ ^ 3 ≤ M) :
    Nonempty (FibreSlice region K L (units (P.two w) n j).R M
      (w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift a)
      ((traceReadings w P v lead internal).pull fun y => slots.recover n (o₀, y))) := by
  refine ⟨{ X := X, α := FullRows.Atom I J, B := bank, t := (units (P.two w) n j).lam
            A := Branch.compile u, C := δ, Y := Y, F := F, price := Cover.outerPrice (P.two w) j slots o₀
            k := k₀, E := E₀, Γ := Γ, ω := ω, σ := σ, format := hf, bounds := hb, size := hs
            score := hp, cost := hc, x := x, w := wind, meets := ?_ }⟩
  filter_upwards [he] with z hz ha'
  obtain ⟨hx, hl, hi⟩ := hz (by rw [ha]; exact ha')
  exact ⟨hx, F.both (lead z.1) (internal z.1) slots o₀ z.1 z.2 wind hδ hr hx.1 hl hi⟩

end SignedSamples
end
end SectionConjecture.LogBound
