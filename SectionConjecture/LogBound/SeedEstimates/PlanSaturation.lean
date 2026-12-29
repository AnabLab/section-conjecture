import SectionConjecture.LogBound.SeedEstimates.SaturatedCentre
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# The active flag from a window of an ordered plan

For the moving system (M3–M4). The punctured reading and the specialization
of the Laurent flag are compared in the original Betti coordinates. A fixed
further change to table coordinates acts on the entire disk. No value of the
punctured reading at zero is used.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation (Tape push pull std Shows push_mul)
open Transport OrientationData
open Active.Stage (test)
open ScalarCopy.Labels (columns)
open Filter Topology
open scoped LaurentSeries

variable {α I : Type} [Fintype I] {m : ℕ} {W : Set α} {d : Fin m → ℤ}
    {Ψ : α → ℂ → Matrix (Fin m) (Fin m) ℂ} {r C : ℝ}

/-- Pull the original reading back to the numbered coordinates. -/
theorem FrameFamilyBounds.window_shows (hΨ : FrameFamilyBounds W d Ψ r C)
    (e : Fin m ≃ I) (read : α → ℂ → Tape ℂ I)
    (hread : ∀ y ∈ W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      read y z = push (basisMap ℂ e) (push (Ψ y z) (std d))) :
    ∀ y ∈ W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      Shows (pull (basisMap ℂ e) (read y z)) d (Ψ y z) := by
  intro y hy z hz hl
  refine ⟨(hΨ y hy z hl).2.1, ?_⟩
  rw [hread y hy z hz hl]
  funext j
  have hi : Function.Injective (basisMap ℂ e).mulVecLin := (mbij_basisMap e).injective
  exact (Submodule.comap_map_eq_of_injective hi _).symm

/-- The section test on the original punctured reading after a fixed
Betti change. The value at zero specializes before changing coordinates. -/
theorem FrameFamilyBounds.window_sections {J : Type} (hr : 0 < r)
    (hΨ : FrameFamilyBounds W d Ψ r C) (e : Fin m ≃ I)
    (read : α → ℂ → Tape ℂ I) (B : α → Matrix I I ℂ) (Y : α → ModuleFlag ℂ⸨X⸩ I)
    (hshow : ∀ y ∈ W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      Shows (pull (basisMap ℂ e) (read y z)) d (Ψ y z))
    (hzero : ∀ y ∈ W, push (B y) (Y y).sp = push (basisMap ℂ e) (push (Ψ y 0) (std d)))
    (T : Matrix J I ℂ) (hT : Function.Bijective T.mulVecLin)
    (y : α) (hy : y ∈ W) (j : ℤ) (x : Fin m → ℂ) :
    x ∈ pull (T * basisMap ℂ e) (push (T * B y) (Y y).sp) j ↔
      ∃ u : ℂ → Fin m → ℂ, AnalyticAt ℂ u 0 ∧
        (∀ᶠ z in 𝓝[≠] (0 : ℂ), u z ∈ pull (basisMap ℂ e) (read y z) j) ∧ u 0 = x := by
  have hi : Function.Injective (T * basisMap ℂ e).mulVecLin :=
    (mbij_mul hT (mbij_basisMap e)).injective
  have hu := (hΨ y hy 0 (by simpa using hr)).2.1
  have h0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [push_mul, hzero y hy, ← push_mul, pull, push, Submodule.comap_map_eq_of_injective hi]
  exact NodeFrame.saturation_iff hr (fun z hz => (hΨ y hy z hz).1) h0 (hshow y hy) j x

variable {Z : FI}

/-- From the two window equations alone, obtain one small-disk realization
whose active flag at every retained index is the prescribed specialization
in table coordinates. Take the identity change for the original coordinates. -/
theorem AnalyticFrame.of_plan_window (hr : 0 < r) (hC : 0 ≤ C)
    (hΨ : FrameFamilyBounds W d Ψ r C) (e : Fin m ≃ I)
    (read : α → ℂ → Tape ℂ I) (B : α → Matrix I I ℂ) (Y : α → ModuleFlag ℂ⸨X⸩ I)
    (hread : ∀ y ∈ W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      read y z = push (basisMap ℂ e) (push (Ψ y z) (std d)))
    (hzero : ∀ y ∈ W, push (B y) (Y y).sp = push (basisMap ℂ e) (push (Ψ y 0) (std d)))
    (T : Matrix Z.α I ℂ) (hT : Function.Bijective T.mulVecLin)
    (yc : ℕ → α) (retained : Set ℕ) (hy : ∀ n ∈ retained, yc n ∈ W) :
    letI : Nonempty α := ⟨yc 0⟩
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [Fintype (columns Z).E]
      {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ i : ★ℕ, test retained i →
        ∃ A : AnalyticFrame p (Fin m), A.d = d ∧
          (∀ z, InSmallDisc p z → A.F z = asFlt ℂ (Fin m)
            ✧(push (⬡(famGerm Ψ ✧(yc i)) z) (std fun j => natDegrees d (Fin.val j)))) ∧
          push (asMat ℂ (columns Z).E (Fin m) (tableChange (Z := Z) (T * basisMap ℂ e)))
            (A.F 0) = asFlt ℂ (columns Z).E ✧(push (T * B (yc i)) (Y (yc i)).sp) := by
  have hs := hΨ.window_shows e read hread
  exact AnalyticFrame.of_saturated_family (Z := Z) hr hC hΨ
    (fun y z => pull (basisMap ℂ e) (read y z)) hs yc retained hy
    (fun n => push (T * B (yc n)) (Y (yc n)).sp) (T * basisMap ℂ e)
    (mbij_mul hT (mbij_basisMap e))
    (fun n hn => hΨ.window_sections hr e read B Y hs hzero T hT (yc n) (hy n hn))

end SectionConjecture.LogBound.SeedEstimates
