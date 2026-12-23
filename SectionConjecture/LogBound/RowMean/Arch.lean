import SectionConjecture.LogBound.RowMean.Projection
import OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables.Archimedean
import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.DeckInvarianceProofs

/-!
# Archimedean row averages with a common cutoff

Equations (23.1)–(23.2) and [S] `prop:comparison-volume`,
lines 6836–7006. Use the full circles of the root cover.
-/

namespace SectionConjecture.LogBound.RowMean

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison MeasureTheory
open Filter Topology
open SectionConjecture.LogBound.Volume

open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open VolumeComparison.Puiseux
open scoped EmbeddingLaw

open Schanuel.Presentation
open scoped OAI.Analysis.Harmonic

variable {J K F : Type} [Fintype J] [Field K] [NumberField K]
  {e : J → ℕ+} {s : GrowthBudget K e} {d : Level} {N Z : ℝ} {S : J → ℝ}
  [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {V : Set RPlace}
  (i : K →+* F) (r : Roof F V)
  {n : ℕ} {M : Fin n → PortLayout} {Y : Fin n → Finset ℝ} {Q C : Fin n → Type}
  [∀ j, Fintype (Q j)] [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
  (T : ∀ j, VolumeComparison.Test (M j) (Y j) (Q j) (C j) J K)
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The original observations over the whole field. Each mark
can see a different permutation of the angles or prices. -/
theorem arch (hn : 0 < n) (hr : ∀ j, (T j).TestBound d N S s)
    (roots : ∀ j, ∃ ζ : F, IsPrimitiveRoot ζ (e j : ℕ))
    {w : ∀ j, C j → ℂ} (hw : ∀ j, (T j).Scored .arch d.lam (d.R / d.k) (w j))
    {σ : Ω → (K →+* ℂ)} {π : Fin n → Ω → Palette F d.lam J}
    (hp : ∀ j, MeasurePreserving (π j) μ
      (((r.sheet _ d.lam_pos).joint none (r.sheet _ d.lam_pos).arch).prod (hue J)))
    (he : ∀ j z, (π j z).1.1.comp i = σ z)
    (hz : 1 ≤ Z) :
    Fund μ (cost {z | safe s d S 1 none (σ z)}
      (fun z => |score d.R (fun j => (T j).picture i e S (w j) (π j z)) -
        score d.R (fun j => (T j).target r.bench i e d.lam S)|) Z)
      (5 * Z * s.rate d N S 1) := by
  let _ : TensorSeries.Breeze := TensorSeries.Breeze.holds
  let D := r.sheet _ d.lam_pos
  have hσ := (sky_pull none i).comp (D.joint_fst none D.arch)
  have hS := (hr ⟨0,hn⟩).depth
  have hm := measurable s d S 1 hσ.measurable
  refine joint (s := s) (d := d) (v := none)
    (f := fun j => (T j).picture i e S (w j))
    (a := fun j => (T j).target r.bench i e d.lam S)
    (hσ.comp measurePreserving_fst) hS zero_le_one hn hp he ?_ hz
  intro j
  exact ScoreVariables.arch i (hr j) r _ (hw j) _ hm
    (fun _ hz => (valid hS zero_le_one hz).1) (.inl roots)


end
end SectionConjecture.LogBound.RowMean
