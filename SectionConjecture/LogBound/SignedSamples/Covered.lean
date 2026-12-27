import SectionConjecture.LogBound.MarkedCatalogue.TraceEntries
import SectionConjecture.LogBound.InternalSheets.FibreSlice

/-!
# One bound for the trace entries of the catalogue

Lemma 22.4 and (23.3). Fix the region and a common bound on
the negative sheets. Choose the numerical envelope threshold and
the start before the packet, the marked rows, the exponents and
the two finite lists in each slice.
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

/-- The two raw lists on the marked cover, after freezing the
variables outside the label and the perturbation angles. -/
def Covered (slots : Slots v f.π.a) (region : Region f.π.a) (K L M : ℝ) : Prop :=
  ∀ᵐ x ∂slots.outerLaw R n,
    (∃ y : P.Label × UnitAddTorus (Fin f.π.a),
      slots.recover n (x, y) ∈ (traceReadings w P v lead internal).active) →
    ∀ a : P.point.C.sample.s.L →ₐ[f.π.F] ℂ,
    a.toRingHom = x.1.1.comp (subq P.point.C.sample.s.L) →
    Nonempty (InternalSheets.FibreSlice region K L (units (P.two w) n j).R M
      (w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift a)
      ((traceReadings w P v lead internal).pull fun y => slots.recover n (x, y)))

variable {lead internal}

omit [NumberField f.π.F] in
/-- A single marked cover at each active slice suffices for
the internal witness. -/
theorem Covered.slices [NeZero h] {slots : Slots v f.π.a}
    {region : Region f.π.a} {K L M : ℝ}
    (g : Covered (R := R) (w := w) lead internal slots region K L M)
    (hb : region.ContainsBoth K L) :
    TraceSlices w P v R lead internal slots region K L M := by
  filter_upwards [g] with x hx ha a he
  obtain ⟨s⟩ := hx ha a he
  exact s.slice hb

/-- Choose the threshold for the envelope independently of the size
of the fibre. Every later packet gives the actual row with its fit
and both identities whenever the two readings cover the fibre. -/
theorem entries_of_cover (r : Stages f C₁)
    (region : Region f.π.a) {C c₀ M : ℝ} (hC : 0 < C) (hc : 0 < c₀) (hM : 0 < M) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ i in atTop,
      ∀ (P : Packet r E D B W t i w.q) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)
        (slots : Slots v f.π.a) (n j h : ℕ) [NeZero h] (q : ℝ)
        (lead internal : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim))
        (a σ : ℝ), r.window.admits a σ →
        Covered (R := R) (w := w) lead internal slots region (C * r.round.k i)
          (c₀ * (r.round.k i : ℝ) ^ σ) M →
        ∀ env : Envelope, C₀ ≤ env.C → ∀ Z : ℝ, 0 ≤ Z →
        Z ≤ env.F * ((r.round.k i : ℝ) / (r.round.k i : ℝ) ^ σ) ^ 2 →
        ∃ T : Loss w P v R n, T.OnRows lead internal ∧ T.Z = Z ∧ T.Fits env σ := by
  obtain ⟨A, hA, hu⟩ := region.admitted r.window.toBand hC hc
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  let fee : ℝ := Module.finrank ℚ f.π.F * (M * (A / c₀ * (1 + C)))
  refine ⟨√fee, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hk.eventually hu] with i hi P v R slots n j h hn q lead internal a σ had
    g env he Z hZ hw
  have hsq : fee ≤ env.C ^ 2 := (Real.sq_sqrt (show 0 ≤ fee by unfold fee; positivity)).ge.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2)
  have s := g.slices (hi.2 a σ had)
  exact ⟨s.loss hM.le hZ, s.onRows hM.le hZ, rfl,
    s.fits hM hZ hi.1 had hA.le hc hC.le hw hsq⟩

end SignedSamples
end
end SectionConjecture.LogBound
