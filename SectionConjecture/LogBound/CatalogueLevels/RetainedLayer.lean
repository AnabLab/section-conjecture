import SectionConjecture.LogBound.JointPlan.Centres.Measured
import SectionConjecture.LogBound.Scales.RetainedPair
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# One measured layer at the retained arithmetic exponents

Erratum A-6, Proof-Selection §4 and Proof-GridProfiles §5. The limiting
active exponent is chosen for the supplied grids. Only then do we choose
the pair in the available arithmetic lists. The actual active sequence
prices the displays and is used on both sheets.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags JointPlan JointPlan.Centres

attribute [local instance] Frame.finite Lifts.finite Wires.mainA Wires.mainB Wires.arcA Wires.arcB

namespace GridInputs.Layer

variable {V : Flags.Survey} {sch : V.Schedule} {Q : Input sch} {N : ℕ} {vr : Grid.Rates}
  (G : Layer Q N vr) {K : ℕ → ℕ} {x : ℝ} {P : ℕ → Prop}
  (u : Scales.Rounded K x P) (B : Scales.Band) (S : MarkedWires.Shape)
  (h d R t : ℕ) (width ε : ℝ)

/-- The distances determined before taking any sample. The very products
that realize the probes on the two sheets remain available for the native
comparison. One raw sheet works at every later radius and rate, by
Proof-GridProfiles §5. Only the wire fits are needed for the two order estimates. -/
def Readings (σ : ℕ → ℝ) : Prop :=
  (∃ W, Q.Represents W ∧ G.OnGrid u.k u.depth B σ W) ∧
  ∀ (f : Frame S h d) {M : ℕ}, M + 1 ≤ N →
    f.Displayed sch.scale u.k M Q.Z.U →
    f.common.Room sch.scale u.k M Q.Z.U → f.arc.Room sch.scale u.k M Q.Z.U →
    f.ArcOrders sch.scale width ε Q.Z.U → f.ActiveCosts u.k σ Q.Z.U →
    (f.wires sch.scale width ε).Fits u.k Q.Z.U →
    let A := f.wires sch.scale width ε
    ∃ L : f.LayerDistances Q G width ε σ t,
      (∃ C : ℝ, ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, L.distance i a j ≤ C) ∧
      ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Active.Stage u.k u.depth c))
        (hU : Tendsto Active.Stage.world U.toFilter World.good),
        indices hU = Q.Z.U → PreservesZero U Q.Z.U →
        ∀ z : ((f.withDistances L.distance).lifts sch.scale width ε t).Sample,
          ((f.withDistances L.distance).lifts sch.scale width ε t).Good z Q.Z.U →
          ∀ H : Ranks.Hodge h d R,
            ∃ p : (f.withDistances L.distance).Sampled sch.scale width ε B U R t z,
              p.H = H ∧ OnProfile f.mainFlags z p.main ∧ OnProfile f.arcFlags z p.arc ∧
              MeasuredPoints A.b Q f.mainFlags z G.sheet (N - 1) σ U p.X ∧
              MeasuredPoints A.e Q f.arcFlags z G.sheet (N - 1) σ U p.Y

/-- Avoid countably many exceptions in each interior, allowing the receiver
exceptions to be given after the active limit. No rate of exhaustion of
the prescribed pairs and modes is assumed. -/
theorem retained (hu : ∀ i, u.k i = sch.scale i ^ 2) (he : 0 < ε)
    {E : Set ℝ} (hE : E.Countable) {A : ℝ → Set ℝ} (hA : ∀ s, (A s).Countable)
    {ready : ℕ → ℚ → ℚ → ℕ → Prop}
    (hr : ∀ α σ : ℚ, B.admits α σ → ∀ n, ∀ᶠ i in (Q.Z.U : Filter ℕ), ready i α σ n) :
    ∃ s ∈ Active.interval B, s ∉ E ∧ ∃ a ∈ Set.Ioo B.lower B.upper, a ∉ A s ∧
      ∃ p : u.RetainedPair B Q.Z.U ready a s,
        G.Readings u B S h d R t width ε (fun i => (p.σ i : ℝ)) := by
  obtain ⟨W, rep, s, hs, hse, hgen⟩ := Frame.sampled_with_grid (B := B) (v := u.depth)
    (S := S) (h := h) (d := d) (R := R) (t := t) (width := width) (ε := ε) Q hu G hE
  have hlt : B.lower < B.upper := by
    unfold Scales.Band.lower Scales.Band.upper
    linarith only [B.gamma.1]
  obtain ⟨a, ha, hae⟩ := ((hA s).dense_compl ℝ).inter_open_nonempty
    _ isOpen_Ioo (Set.nonempty_Ioo.mpr hlt)
  obtain ⟨p⟩ := u.retained_pair Q.free ha hs hr
  obtain ⟨grid, measured⟩ := hgen _ p.active
  refine ⟨s, hs, hse, a, ha, hae, p, ⟨W, rep, grid⟩, ?_⟩
  intro f M hM hd hc ha hH hact hf
  have hw := sch.strictMono.tendsto_atTop.mono_left Q.free
  obtain ⟨_, _, om, oa, _⟩ := (f.wires sch.scale width ε).bounds he hf hu hw
  exact measured f hM hd hc ha hH hact om oa

end GridInputs.Layer

end
end SectionConjecture.LogBound
