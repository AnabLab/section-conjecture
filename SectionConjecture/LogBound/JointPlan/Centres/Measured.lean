import SectionConjecture.LogBound.JointPlan.Centres.GenericExponent
import SectionConjecture.LogBound.JointPlan.Centres.LayerAgreement
import SectionConjecture.LogBound.JointPlan.Centres.Readings

/-!
# The measured sample at the centres

Lemma 17.1 (`lem:table`), `trrank.tex` 262–360, with the geometric choices of §23.8, `trsync.tex`
112–131: points, profiles and probes for the measured sample at the centres (#2118), without
`Frame.Readable` and without `Frame.Probed`. The grids come from a supplied marked layer
(`GridInputs.Layer.sound`) at every rate (`GridInputs.Input.exists_sound_grids`), the exponent from
`GridInputs.Input.exists_generic` and the probes from `Frame.probes_of_measured`.

The remaining inputs are hypotheses:
* the algebraic displays: `Frame.Displayed`, the two `MarkedWires.Family.Room` and
  `Frame.ArcOrders`;
* the costs at the actual exponent: `Frame.ActiveCosts`;
* the order bounds `MeasuredFlags.Orders` of both registers, as in `Frame.Samples` and `Tables`;
* the rank tests: the hypothesis `ranks` of `Tables.of_centres`, unchanged.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags

namespace JointPlan

open Centres

attribute [local instance] Frame.finite Lifts.finite
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {S : MarkedWires.Shape} {V : Flags.Survey} {sch : V.Schedule} {u v : ℕ → ℕ}
  {h d R t : ℕ} {width ε : ℝ} {B : Scales.Band}

/-- Lemma 17.1, `trrank.tex` 268 and 293–360, with (14.6), `trperiod.tex` 1160–1210: the
algebraic displays of the good lifts, as the profiles use them. The ranges of `Frame.Ranged`; the
dormant frames cost a fixed power of `u`; the uncharged lengths return the active length, agree at
the two centres and grow at most linearly in the right end of the band; the two bands have the
same right end. These are the fields of `Frame.Readable` other than `activeBound`, for every good
lift instead of the slots of one sample. -/
structure Frame.Displayed (f : Frame S h d) (w u : ℕ → ℕ) (P : ℕ) (l : Filter ℕ) : Prop
    extends f.Ranged P l where
  dormantBound : ∃ N : ℕ, ∀ᶠ i in l, ∀ a ∈ f.good i,
    (f.mainFlags i a).dormantBound ≤ (u i : ℝ) ^ N ∧ (f.arcFlags i a).dormantBound ≤ (u i : ℝ) ^ N
  eta : ∀ᶠ i in l, ∀ a ∈ f.good i, ∀ r η, (f.mainFlags i a).lengths r η .eta = η
  same : ∀ᶠ i in l, ∀ a ∈ f.good i, ∀ r η,
    (f.mainFlags i a).lengths r η = (f.arcFlags i a).lengths r η
  growth : ∃ C : ℝ, ∀ᶠ i in l, ∀ a ∈ f.good i, ∀ r η, η ∈ Set.Icc (0 : ℝ) 1 → ∀ s,
    |(f.mainFlags i a).lengths r η s| ≤ C * (1 + |r|)
  endpoint : ∀ᶠ i in l, (f.common.band (w i)).hi = (f.arc.band (w i)).hi

/-- The costs at the actual exponent: #2332, `Proof-GridProfiles` §§1–4, the bound `exp (O(k ^ s))`
on the active frames in the table of §14, `trperiod.tex` 1199–1205, charged in the proof of
Lemma 17.1, `trrank.tex` 346–355, at the exponent of the grid. At almost every index the active
bounds of both displays of every good lift are at most `exp (C u_i ^ σ_i)`, for the actual sequence
`σ` of retained exponents. -/
def Frame.ActiveCosts (f : Frame S h d) (u : ℕ → ℕ) (σ : ℕ → ℝ) (l : Filter ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l, ∀ a ∈ f.good i,
    (f.mainFlags i a).activeBound ≤ Real.exp (C * (u i : ℝ) ^ σ i) ∧
      (f.arcFlags i a).activeBound ≤ Real.exp (C * (u i : ℝ) ^ σ i)

/-- **The measured sample at the centres** (#2118): Lemma 17.1, `trrank.tex` 262–360, with the
geometric choices of §23.8, `trsync.tex` 112–131 (thermal data, Hodge grids, generic exponents,
geometric tests), in terms of `GridInputs.Input.exists_sound_grids` (every rate),
`GridInputs.Layer.sound` (the supplied layer), `GridInputs.Input.exists_generic` (genericity) and
`Frame.probes_of_measured` (the readings). Let `G` be a marked layer of radius `N` on the thermal
input, with the active size the height. Outside any countable set, the interval of the band
contains a limit `s` such that for every exponent sequence `σ → s` and every frame with algebraic
displays of ranges at most `P < N` (`Frame.Displayed`, both `Room`, `Frame.ArcOrders`) costing
`exp (C u ^ σ)` (`Frame.ActiveCosts`), whose registers satisfy the order bounds of
`Frame.Samples`, there are nonnegative, eventually bounded distances `D` with the following
property. For every rate `c ≥ 1`, stage ultrafilter with good worlds, index filter the ultrafilter
of the thermal input and `PreservesZero`, every good sample and all Hodge data `H`, the frame with
the distances `D` is sampled at the centres with `H`, by profiles that read the displays.

This needs further decomposition. -/
theorem Frame.sampled_of_layer (Q : GridInputs.Input sch) (hu : ∀ i, u i = sch.scale i ^ 2)
    {N : ℕ} {vr : Grid.Rates} (G : GridInputs.Layer Q N vr) {E : Set ℝ} (hE : E.Countable) :
    ∃ s ∈ Active.interval B, s ∉ E ∧ ∀ σ : ℕ → ℝ, Tendsto σ Q.Z.U (𝓝 s) →
      ∀ (f : Frame S h d) {P : ℕ}, P + 1 ≤ N → f.Displayed sch.scale u P Q.Z.U →
        f.common.Room sch.scale u P Q.Z.U → f.arc.Room sch.scale u P Q.Z.U →
        f.ArcOrders sch.scale width ε Q.Z.U → f.ActiveCosts u σ Q.Z.U →
        let F : Bands := ⟨S.format width, S.format width⟩
        let K := f.wires sch.scale width ε
        MeasuredFlags.Orders (F.diagram ε K.P).A (F.diagram ε K.P).B sch.scale Q.Z.U
          F.exponent →
        MeasuredFlags.Orders (fun k => (K.a k).A) (fun k => (K.a k).B) sch.scale Q.Z.U
          F.exponent →
        ∃ D : ∀ i, f.Γ i → Reference h d → ℝ, (∀ i a j, 0 ≤ D i a j) ∧
          (∃ C : ℝ, ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, D i a j ≤ C) ∧
          ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Active.Stage u v c))
            (hU : Tendsto Active.Stage.world U.toFilter World.good),
            indices hU = Q.Z.U → PreservesZero U Q.Z.U →
            ∀ z : ((f.withDistances D).lifts sch.scale width ε t).Sample,
              ((f.withDistances D).lifts sch.scale width ε t).Good z Q.Z.U →
              ∀ H : Ranks.Hodge h d R,
                ∃ p : (f.withDistances D).Sampled sch.scale width ε B U R t z,
                  p.H = H ∧ OnProfile f.mainFlags z p.main ∧ OnProfile f.arcFlags z p.arc := by
  sorry

end JointPlan

end
end SectionConjecture.LogBound
