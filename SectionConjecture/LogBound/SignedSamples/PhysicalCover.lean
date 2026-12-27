import SectionConjecture.LogBound.SignedSamples.PhysicalEndpoints
import SectionConjecture.LogBound.InternalSheets.RowControl

/-!
# The physical trace slice at the common depths

Lemma 22.4(d), addendum Proposition 42 and trmean 277–323. The ordinary slots
are fixed on the whole sample before decomposing the angle law. At an active
outer observation it suffices to realize the two families of sheet assignments
on the group for each extension of the restricted embedding.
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
  {K L : ℝ}

open MarkedCatalogue

variable {ι : Type} [Fintype ι] (D₀ : Divisors f.π.A f.π.a ι)
    (axes : CommonAxes internal f.π.a K)

set_option maxHeartbeats 400000 in
omit [NumberField f.π.F] in
/-- Build the cover condition with slots and winding from the actual internal axes.
The geometric input for a common point is its value on the group. The chosen lifts,
the depth and price estimates, and the matching of observations are supplied here.
An inactive outer observation requires no sheet assignment. -/
theorem covered_of_physical_rows (hU : U₀ ⊆ TraceRows.good D₀.M)
    (hr : (D₀.sections w.c).region.ContainsBoth K L)
    {C c₀ N D₁ A : ℝ} (hC : 0 < C) (hc : 0 < c₀)
    (ht : bank.Heated (units (P.two w) n j) N)
    (hX : BankSize (r.round.k i) n j D₁ X)
    (hD : 8 * D₁ + 2 ≤ N) {m₀ : ℕ} (hm : u.size + v₀.size ≤ m₀)
    (hm' : (m₀ : ℝ) + 2 ≤ N) (hA : 0 ≤ A)
    (hsheet :
      let region := (D₀.sections w.c).region
      let level := units (P.two w) n j
      let δ := SignalTerms.scores 1 (-q) (Branch.compile v₀)
      ∀ᵐ o₀ ∂axes.slots.outerLaw R n,
        (∃ i : P.Label, accepted (W := U₀) P.point.Z.points P.point.C.sample.s
          P.readings.shift i (o₀.1.1.comp (subq P.point.C.sample.s.L))) →
        ∀ a : P.point.C.sample.s.L →ₐ[f.π.F] ℂ,
          a.toRingHom = o₀.1.1.comp (subq P.point.C.sample.s.L) →
        ∃ (Z : Type) (τ : TopologicalSpace Z),
          letI := τ
          T2Space Z ∧
          ∃ (F : Cover Z h region.B (region.domain L) bank level.lam (Branch.compile u) δ)
            (Γ ω σ : ℝ),
            0 ≤ Γ ∧ 0 ≤ ω ∧
            Γ ≤ Real.exp (A * level.R / level.lam) ∧
            ω ≤ Real.exp (A * level.R / level.lam) ∧
            σ ≤ A * level.R / level.lam ∧
            (∀ z ∈ region.domain L, ∀ y, F.π y = TraceRows.project region.B z →
              Bounds (F.W y) Γ ω σ) ∧
            ∀ᵐ z ∂(tags P.Label).prod (Flags.PhaseTests.law f.π.a),
              accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift
                z.1 a.toRingHom →
            (∃ y ∈ region.C,
              F.Assigned (lead z.1) (axes.slots.recover n (o₀, z)) v₀ y) ∧
            ∃ y, F.Assigned (internal z.1) (axes.slots.recover n (o₀, z)) v₀ y ∧
              w.c.point (TraceRows.project region.B y) =
                displaced w P D₀ a z.1 (axes.vector o₀ z.2 z.1)) :
    Covered (R := R) (w := w) lead internal axes.slots (D₀.sections w.c).region K L
      (TraceBounds.ofControl (D₀.sections w.c).region hC hc
        (rowControl N (rowRate m₀ A))).cost := by
  dsimp only at hsheet
  filter_upwards [hsheet] with o₀ h₀ active a ha
  obtain ⟨z, hz⟩ := active
  obtain ⟨Z, τ, hZ⟩ := h₀ ⟨z.1, hz⟩ a ha
  let : TopologicalSpace Z := τ
  obtain ⟨hT, F, Γ, ω, σ, hΓ, hω, hg, hw, hs, hb, hrows⟩ := hZ
  let : T2Space Z := hT
  obtain ⟨x, he⟩ := physical_endpoints lead internal D₀ axes o₀ F hU a hrows
  obtain ⟨hf, hsize, hscore, hcost⟩ := fit_of_heated (D₀.sections w.c).region hC hc
    u v₀ q (Cover.outerPrice (P.two w) j axes.slots o₀) rfl ht hX hD hm hm'
    hA hΓ hω hg hw hs
  exact fibre_of_gates lead internal axes.slots o₀ F rfl hr a ha x axes.winding he
    _ _ Γ ω σ hf hb hsize hscore hcost

end SignedSamples
end
end SectionConjecture.LogBound
