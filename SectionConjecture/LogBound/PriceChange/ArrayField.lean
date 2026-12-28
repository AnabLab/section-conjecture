import SectionConjecture.LogBound.PriceChange.ArrayGroup
import SectionConjecture.LogBound.PriceChange.MovingBudget
import SectionConjecture.LogBound.PriceChange.ScalarBudget
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Coefficient tests for the marked array

Trchoice 6–28 and trwindow 209–221. The marking tests of all routes
and the scalar mesh coefficients give a finite list before the replica
and the day are selected. The substituted series may have infinite
support. They admit a finite field test exactly when the coefficients
on each wire lie in a finite extension of the rationals.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open VolumeComparison Puiseux Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter
open FullRows LeafPlacement LeafGates
open scoped Grid Alphabet Classical

local instance arrayFieldSky : InterpolationSystem := recovery.sky

variable {F : Type} [Field F] [NumberField F]

namespace Wire

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (p : Wire L ℓ σ)

/-- The hypothesis returned by `Axes.Inputs.plug_numberField` or
`LocalSplitting.Receiver.Control.plug_field` for a chart substitution.
Only the series in the moved coordinates matter. -/
def FiniteInputs : Prop :=
  ∃ E : IntermediateField ℚ qbar, FiniteDimensional ℚ E ∧
    ∀ j ∈ p.s.moved, ∀ a, (p.s.U j).coeff a ∈ E

omit [NumberField F] in
/-- Descending each moved series as a whole supplies exactly its
coefficient requirement in the chosen embedding. -/
theorem inputsOver_iff (φ : F →+* qbar) :
    p.InputsOver φ ↔ ∀ j ∈ p.s.moved, p.s.U j ∈ Set.range (up φ) := by
  simp only [InputsOver, mem_range_up_iff]

end Wire

namespace MarkedArray

local instance fieldRecentering : GlobalRecentering := GlobalRecentering.holds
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

/-- The unconditionally finite part of the field requirement. -/
def programTest : Finset qbar :=
  Finset.univ.biUnion fun j =>
    (v.pairAt i j).moving.routeTest ∪ (v.pairAt i j).scalar.o.2.1

/-- One embedding covers the two preparations at every marking. -/
structure FieldCover (φ : F →+* qbar) : Prop where
  program : ↑(v.programTest i) ⊆ Set.range φ
  inputs : ∀ j t, ((v.pairAt i j).moving.r t).InputsOver φ

/-- A single finite test for every larger number field is possible
exactly under the per-wire field condition. Take generators of the
compositum in one direction, and adjoin the test list in the other. -/
theorem fieldTest_iff :
    (∀ j t, ((v.pairAt i j).moving.r t).FiniteInputs) ↔
    ∃ s : Finset qbar, ∀ {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      ↑s ⊆ Set.range φ → v.FieldCover i φ := by
  constructor
  · intro h
    unfold Wire.FiniteInputs at h
    choose E hE hc using h
    have hg : (⨆ j, ⨆ t, E j t).FG := by
      refine IntermediateField.fg_iSup fun j => IntermediateField.fg_iSup fun t => ?_
      have := hE j t
      exact IntermediateField.essFiniteType_iff.mp inferInstance
    obtain ⟨s, hs⟩ := hg
    refine ⟨v.programTest i ∪ s, ?_⟩
    intro K _ _ φ cover
    have sub : (⨆ j, ⨆ t, E j t) ≤ φ.toRatAlgHom.fieldRange := by
      rw [← hs]
      exact IntermediateField.adjoin_le_iff.mpr fun x hx =>
        cover (Finset.mem_union_right _ hx)
    refine ⟨fun x hx => cover (Finset.mem_union_left _ hx), ?_⟩
    intro j t z hz a
    exact sub (le_iSup₂ (f := E) j t (hc j t z hz a))
  · rintro ⟨s, hs⟩ j t
    let K := IntermediateField.adjoin ℚ (s : Set qbar)
    have hK : FiniteDimensional ℚ K :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    have : NumberField K := {}
    have h := hs K.val.toRingHom fun x hx =>
      ⟨⟨x, IntermediateField.subset_adjoin ℚ _ hx⟩, rfl⟩
    refine ⟨K, hK, fun z hz a => ?_⟩
    obtain ⟨y, hy⟩ := h.inputs j t z hz a
    rw [← hy]
    exact y.property

/-- The two storage hypotheses of `pairedUnits_paid` for the exact
leaves of `array_readings`. The same cover works at every replica
and day, including before the retained-sample restrictions. -/
theorem array_stored (φ : F →+* qbar) (cover : v.FieldCover i φ)
    {m₀ m₁ : Menu} (hm : ∀ j, (v.pairAt i j).moving.prep.meal.menu = m₀)
    (hm' : ∀ j, (v.pairAt i j).scalar.prep.meal.menu = m₁) (n b : ℕ) :
    ∀ j, let p := v.pairAt i j
      (∀ l, Stored φ (p.movingBudget φ n b)
        (upU (RingHom.id qbar) (p.fullUnit p.moving.wireEmbedding n b
          (atSlot p.moving.prep.meal (LeafTemplates.same p.moving.prep.meal (hm j)) l)))) ∧
      (∀ l, Stored φ (p.scalarBudget φ n b)
        (upU p.scalar.φ (collect (counter k (melodies k p.η') n) b
          (fun t => p.scalar.gates n t b)
          (atSlot p.scalar.prep.meal (LeafTemplates.same p.scalar.prep.meal (hm' j)) l)))) := by
  intro j
  let p := v.pairAt i j
  have h : ↑(p.moving.routeTest ∪ p.scalar.o.2.1 : Finset qbar) ⊆ Set.range φ :=
    fun x hx => cover.program (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩)
  exact ⟨p.moving_stored φ n b (fun _ hx => h (Finset.mem_union_left _ hx))
    (cover.inputs j) (hm j),
    p.scalar_stored φ n b (fun _ hx => h (Finset.mem_union_right _ hx)) (hm' j)⟩

end MarkedArray
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
