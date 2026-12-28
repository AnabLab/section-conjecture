import SectionConjecture.LogBound.MarkedCentres.GraphBelts
import SectionConjecture.LogBound.TraceCharts.SeedSheetFamily
import SectionConjecture.LogBound.TraceCharts.SeedField

/-!
# Graph comparison with one change of constants for every seed

Trmean 190–268. Use the field of all seed lines on the translated cover.
The induced change of constants preserves the base of each line and every
reading of the room at its own vertex.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCentres

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking AGp.Mark JointPlan PeriodBoxes Sampling

variable [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  {P : Packet r E D B W t i w.q} (C : ∀ a : P.Label, Centre P a H)

open CategoryTheory AlgebraicGeometry Limits TraceCharts Trace TraceRows
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {n N : ℕ} {V : Universal (target f.π.toProjector) n}
  {Uᵣ : ScalarOpen V.family} {Kᵣ L : Type} [Field Kᵣ] [Field L]
  [Algebra (MvPolynomial (Fin n) Uᵣ.C.R) Kᵣ] [Algebra Kᵣ L]
  {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ L}
  {Seed : Type} {J I Hᵣ : Seed → Type} {Dᵣ : ∀ t, Bᵣ.Paths (J t) (I t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : V.family.Normalized l.T}
  {ι : Type} {zᵣ : ι → l.T.R}
  {Cᵣ : (TorusCharts.Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport SeedLines

variable (R : SeedLines Cᵣ) (frames : ∀ t, SeedFrames (R.line t).cage.W)
    [Fintype Seed] (levels : Seed → ℕ) (pitch : ℕ+)
    (hpitch : ∀ t, Nat.card (GL (frames t).I (ZMod (2 ^ levels t))) ∣ pitch.val)
    [DecidableEq Seed] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "N₁" => Cᵣ.P.Cover Bᵣ.ring
local notation "R₁" => Localization.Away Cᵣ.P.d

open OAI.Analysis.Harmonic MeasureTheory Arith ReceiverCost RowLaws PriceRows
open scoped OAI.Analysis.Harmonic EmbeddingLaw
open CostedLists Volume SignedSamples Scored Trace MarkedCatalogue
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot FullRows
attribute [local instance] Packet.positive TraceRows.Slots.outer_prob

open Presentation Circuit CAT Window HodgeBounds.FourierGates
open HodgeBounds.DiagramBounds BoundaryCosts LeafTemplates LeafPlacement
open Seating Arena SeedCompilation Adapter ShiftedLattice Construction
open OperandSheets OperandLetters PriceChange SeedEstimates.ArchSlice
open scoped Grid Alphabet
local instance seedGraphSky : InterpolationSystem := recovery.sky

local notation "Towers" => SeedLines.AtOrder.joint R frames levels pitch hpitch
local notation "xb" => SeedLines.AtOrder.base R frames levels pitch hpitch

variable (org : Origin f.π.A f.π.a)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < f.π.a)
    (i₀ : ι₀) (hT : (targetCart f.π.toProjector).hom ⁻¹ᵁ (cuts i₀).locus ≤
      (principalEmb l.T Cᵣ.P.d).opensRange)

    {L₀ : ℝ}

include hT in
set_option maxHeartbeats 400000 in
/-- Fix all seed bases and their rooms at once on the original outer law. -/
theorem seed_graph_comparisons [Algebra.IsAlgebraic ℚ k]
    {b₁ : ℕ} (K' : IntermediateField ℚ k) [FiniteDimensional ℚ K']
    (hK : TorusCharts.Contains (f := f) E (R.joint_field f.π.toProjector K').choose)
    (roof : Roof qbar Set.univ) {c₁ : RowLaws.Parameters} (slots : Slots c₁ f.π.a) :
    GraphComparisons (Cᵣ := Cᵣ) (L₀ := L₀) (b₁ := b₁) w C
      (R.sheets frames levels pitch hpitch) org cuts hg roof slots := by
  obtain ⟨_, _, _, ht, _, htest, _, fix⟩ := (R.joint_field f.π.toProjector K').choose_spec
  refine outer_graphs_of_transport (A₀ := Towers) (Cᵣ := Cᵣ) C hK
    (fun j => ∀ t, j.toRingHom.comp (R.coverBase t) = R.coverBase t)
    (R.SameReadings frames levels pitch hpitch) (R.transport_levels frames levels pitch hpitch)
    org cuts hg i₀ w.c L₀ hT slots roof b₁ ht ?_ htest
  intro γ hγ
  obtain ⟨d, j, hd, hs, _, hb, he⟩ := fix γ hγ
  exact ⟨d, j, hd, hs, hb, he⟩

end SectionConjecture.LogBound.MarkedCentres
end
