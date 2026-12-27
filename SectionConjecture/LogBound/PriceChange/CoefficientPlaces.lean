import SectionConjecture.LogBound.PriceChange.ArrayField
import SectionConjecture.LogBound.RowAssembly.Outcome
import SectionConjecture.LogBound.MarkedDraws.Payments
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Coefficient embeddings for paired markings

Use the complex embedding of the retained base point when issuing
the moving wires. For a scalar program only the restriction to its
coefficient field matters. One algebraic number per marking tests
this restriction, independently of replicas and private rotations.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.Program

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds

variable {k η J ε : ℝ} (v : Program k η J ε)

/-- A primitive generator in the actual image of the scalar field. -/
def placeTag : qbar := v.φ (Field.powerBasisOfFiniteOfSeparable ℚ v.K).gen

/-- The scalar restriction needs just one equality in the algebraic closure. -/
theorem comp_eq_iff (σ τ : qbar →+* ℂ) :
    σ.comp v.φ = τ.comp v.φ ↔ σ v.placeTag = τ v.placeTag := by
  let p := Field.powerBasisOfFiniteOfSeparable ℚ v.K
  constructor
  · exact fun h => DFunLike.congr_fun h p.gen
  · intro h
    have hh : (σ.comp v.φ).toRatAlgHom = (τ.comp v.φ).toRatAlgHom := p.algHom_ext h
    exact RingHom.ext fun x => DFunLike.congr_fun hh x

end
end SectionConjecture.LogBound.SeedEstimates.Program

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit CAT VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts BoundaryCosts.Physical Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink
open JointPlan LeafLinks RowLaws
open scoped Grid Alphabet Classical

local instance coefficientSky : InterpolationSystem := recovery.sky
local instance coefficientRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry) (i : Request h d × Test)

open Plant.Readings (count)

/-- Enlarge the field test by one scalar generator per marking. Any
two extensions of the same place of the covering field then agree
on the entire scalar coefficient field of each marked program. -/
theorem fieldTest_places (hf : ∀ j t, ((v.pairAt i j).moving.r t).FiniteInputs) :
    ∃ s : Finset qbar, ∀ {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      ↑s ⊆ Set.range φ → v.FieldCover i φ ∧
        ∀ σ τ : qbar →+* ℂ, σ.comp φ = τ.comp φ → ∀ j,
          σ.comp (v.pairAt i j).scalar.φ = τ.comp (v.pairAt i j).scalar.φ := by
  obtain ⟨s, hs⟩ := (v.fieldTest_iff i).mp hf
  refine ⟨s ∪ Finset.univ.image (fun j => (v.pairAt i j).scalar.placeTag), ?_⟩
  intro K _ _ φ cover
  refine ⟨hs φ (fun _ hx => cover (Finset.mem_union_left _ hx)), ?_⟩
  intro σ τ he j
  apply ((v.pairAt i j).scalar.comp_eq_iff σ τ).mpr
  obtain ⟨x, hx⟩ := cover (Finset.mem_union_right s
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  rw [← hx]
  exact DFunLike.congr_fun he x

/-- One list for all requests and five readings, suitable for the
extra coefficient list of `branchField`. Agreement at the resulting
finite place supplies the scalar hypothesis of both charts. -/
theorem arrayFieldTest (hf : ∀ i j t, ((v.pairAt i j).moving.r t).FiniteInputs) :
    ∃ s : Finset qbar, ∀ {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      ↑s ⊆ Set.range φ → ∀ i, v.FieldCover i φ ∧
        ∀ σ : qbar →+* ℂ, (∀ j, (v.pairAt i j).scalar.σ.comp φ = σ.comp φ) →
          ∀ j, (v.pairAt i j).scalar.place = σ.comp (v.pairAt i j).scalar.φ := by
  choose t ht using fun i => v.fieldTest_places i (hf i)
  refine ⟨Finset.univ.biUnion t, ?_⟩
  intro K _ _ φ cover i
  obtain ⟨hc, hp⟩ := ht i φ fun _ hx =>
    cover (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  exact ⟨hc, fun σ hσ j => hp _ σ (hσ j) j⟩

/-- For an array built directly by `Paired.assemble`, the two port
hypotheses on the row numbers are equivalent to the place conditions
on the chosen programs at each lift and marking. -/
theorem places_iff (σ : qbar →+* ℂ) :
    (∀ i : Request h d × Test, (∀ j, (v.pairAt i j).moving.σ = σ) ∧
      (∀ j, (v.pairAt i j).scalar.place = σ.comp (v.pairAt i j).scalar.φ)) ↔
    ∀ ν t g b, let p := v.paired ν t g b
      p.moving.σ = σ ∧ p.scalar.σ p.scalar.placeTag = σ p.scalar.placeTag := by
  constructor
  · intro hp ν t g b
    let i : Request h d × Test := (ν, t)
    obtain ⟨j, hj⟩ := (Plant.Readings.entry Γ m i).surjective (g, b)
    have H : let p := v.pairAt i j
             p.moving.σ = σ ∧ p.scalar.σ p.scalar.placeTag = σ p.scalar.placeTag :=
      ⟨(hp i).1 j, ((v.pairAt i j).scalar.comp_eq_iff _ σ).mp ((hp i).2 j)⟩
    unfold pairAt at H
    rw [hj] at H
    exact H
  · intro h i
    have hh (j : Fin (count Γ m i)) := h i.1 i.2 (Plant.Readings.entry Γ m i j).1
      (Plant.Readings.entry Γ m i j).2
    exact ⟨fun j => (hh j).1,
      fun j => ((v.pairAt i j).scalar.comp_eq_iff _ σ).mpr (hh j).2⟩

/-- Choose the programs once at the specified complex place, keeping
the sampling data and any further constraints on the pairs. The two
place equations are in the order of the issued arithmetic rows. -/
theorem select_at (ha : 0 < α)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (σ : qbar →+* ℂ)
    (D : ∀ ν t (g : Γ) (b : Fin (m ν t)), Paired a (ι (entry ν t g b))
      a.c.fuel.ink w η J α (e ν t) G (M (entry ν t g b)) → Prop)
    (hD : ∀ ν t g b, ∃ p, D ν t g b p ∧ p.moving.σ = σ ∧
      p.scalar.σ p.scalar.placeTag = σ p.scalar.placeTag) :
    ∃ v : MarkedArray a ι w η J α e G M entry,
      (∀ ν t g b, D ν t g b (v.paired ν t g b) ∧
        Physical.SamplingData (a := a) ((v.issue ha inner).seed ν t g b) (e ν t)) ∧
      ∀ i : Request h d × Test, (∀ j, (v.pairAt i j).moving.σ = σ) ∧
        (∀ j, (v.pairAt i j).scalar.place = σ.comp (v.pairAt i j).scalar.φ) := by
  obtain ⟨v, hv⟩ := select (entry := entry) (ι := ι) (M := M) ha inner
    (fun ν t g b p _ => D ν t g b p ∧ p.moving.σ = σ ∧
      p.scalar.σ p.scalar.placeTag = σ p.scalar.placeTag) hD
  refine ⟨v, fun ν t g b => ⟨(hv ν t g b).1.1, (hv ν t g b).2⟩, ?_⟩
  exact (v.places_iff σ).mpr fun ν t g b => (hv ν t g b).1.2

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray

namespace SectionConjecture.LogBound.RowAssembly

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

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling Construction
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection

namespace Level

variable {F : Prescription D} (e : Level r E B t d R F i)
  (sel : ℕ → ℕ) (u : (e.stage.T.retain sel).experiment.Outcome)

/-- Each issued row uses the complex embedding and ordinary angles
chosen at the base point, for all retained days and private translates. -/
theorem atArch_inputs (n j : ℕ) :
    let z := e.pkt.atArch F.w d e.params (e.point sel u n j)
    (z.1.1.2 : qbar →+* ℂ) = (e.basePoint sel u).2.2.1 ∧
      z.1.2.1 = (e.basePoint sel u).1 := ⟨rfl, rfl⟩

end Level
end
end SectionConjecture.LogBound.RowAssembly
