import SectionConjecture.LogBound.MovingGates.CorrectedTuple
import SectionConjecture.LogBound.TorusExpansion.CorrectedRecords
import SectionConjecture.LogBound.TorusExpansion.SelectedPrice

/-!
# Simultaneous price and root correction for marked records

Choose the time scale before the multiple and the interpolation.
On every sufficiently late round the price and correction estimates
then hold together for every packet on that round.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds LocalSplitting.Receiver
open Real (exp log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

open PeriodBounds.ExactCosts MarkedDraws MarkedCentres MarkedTransfer MarkedAgreement
open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
attribute [local instance] Packet.ground Packet.tower

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ}
variable {l : o.Charts f.π.toProjector}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}

/-- The scale is uniform in the multiple, the interpolation and the marked plan. -/
theorem priced_records (Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R)
    (hR : 1 < R) (R₀ L ε δ : ℝ) (hε : ε < 1) (hδ : 0 < δ) (hlt : δ < ε) :
    ∃ c₀ : ℕ, ∀ c' ≥ c₀, L ≤ c' * log p ∧
      ∀ {s : l.Multiple} {d : LocalData A₀ z I s} {A : OnTower Q.ground hv hw z ν m₀}
        (Y : Interpolation A c' d) (r : Stages f C₁),
        ε < r.window.γ / 8 → (∀ a, u (ν.index a) ∈ B₀.s) →
        ∀ {E : IntermediateField f.π.F ℂ_[p]} {D : s.Ring c} {W : Set (D.S → ℂ_[p])}
          {Z : MarkedJets.Preparation T z} {H : D.ListOnOpen z Z.rate Z.field Z.exponent}
          (X : Plan s c Z),
          X.Included E → W ⊆ X.guard D → TorusCharts.Contains E Q.ground.F →
          ∀ᶠ i in atTop, Y.Priced (r.level i) (r.round.k i) ∧
            ∀ {t q : ℕ} (P : Packet r E D B₀ W t i q) (C : ∀ a : P.Label, Centre P a H),
              Y.CorrectsRecords (P := P) (H := H) R₀ δ C := by
  obtain ⟨c₀, hc₀⟩ := corrected (l := l) (z := z) (hv := hv) (hw := hw)
    (ν := ν) (m₀ := m₀) MovingGates.Radial.correctedTuple Q hR R₀ L ε δ hε hδ hlt
  refine ⟨c₀, fun c' hc => ⟨(hc₀ c' hc).1, ?_⟩⟩
  intro s d A Y r hγ hu E D W Z H X hi hg hF
  have ht : ∀ᶠ h : ℝ in atTop, ∀ n, Y.CorrectsAt n R₀ h ε δ :=
    (hc₀ c' hc).2.mono fun h hh => hh Y
  exact (Y.selected_priced r).and (Y.records (H := H) r hγ hu ht X hi hg hF)

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
