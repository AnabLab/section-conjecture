import SectionConjecture.LogBound.SeedEstimates.WindowFrame
import SectionConjecture.LogBound.SeedEstimates.RenameImage
import SectionConjecture.LogBound.SeedEstimates.LiftWindow
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames

/-!
# Read the specialization on a compact window

The ordered frame over the single open works for the whole family of
evaluations. The same analytic frame gives the punctured values and,
via its Taylor series, the specialized flag at zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open SeedCategory Pivot
open scoped LaurentSeries PowerSeries

variable {R S T I P A : Type} [CommRing R] [CommRing S] [CommRing T]
    [Fintype I] [DecidableEq I] [TopologicalSpace P]

variable {φ : P → R →+* ℂ} {ok : A → Set P → Prop} {F : FlagFamily R I}
    {G : A → P → ℂ → ModuleFlag ℂ I} {ρ : R →+* S}

open MatrixApprox FlagInterpolation

/-- The analytic bounds apply in the fixed numbering of the frame. At zero, specialization
of the lattice frame agrees with the constant coefficients of the same Taylor series. -/
theorem OnOpen.window (h : OnOpen φ ok F G) :
    ∃ x : R, x ≠ 0 ∧ ∃ (m : ℕ) (e : Fin m ≃ I) (w : Fin m → ℤ),
      ∀ (W : Set P), W.Nonempty → IsCompact W →
        (∀ x, ContinuousOn (fun p => φ p x) W) → (∀ p ∈ W, φ p x ≠ 0) →
        ∀ a, ok a W →
        ∃ (r C : ℝ) (Ψ : P → ℂ → Matrix (Fin m) (Fin m) ℂ),
          0 < r ∧ 0 < C ∧ FrameFamilyBounds W w Ψ r C ∧
          ∀ p ∈ W, (∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
            G a p z = push (basisMap ℂ e) (push (Ψ p z) (std w))) ∧
            Antitone (F ℂ (φ p)).sp ∧
            (F ℂ (φ p)).sp = push (basisMap ℂ e) (push (Ψ p 0) (std w)) := by
  obtain ⟨x, hx, b, hf, ha⟩ := h
  refine ⟨x, hx, b.m, b.order, b.deg ∘ b.order, ?_⟩
  intro W hw hW hc hne a hok
  obtain ⟨ψ, hψ, hcψ⟩ := lift_window φ x hw hc hne
  obtain ⟨U, r, C, hr, hC, hb, ht, hg⟩ := ha W hw hW ψ hψ hcψ a hok
  refine ⟨r, C, fun p z => (U p z).submatrix b.order b.order, hr, hC, hb, ?_⟩
  intro p hp
  refine ⟨fun z hz hzr => (hg p hp z hz hzr).trans (framed_coordinates b.order _ _).symm, ?_⟩
  have hs : (F ℂ (φ p)).sp = framed (U p 0) b.deg := by
    rw [← hψ p hp, hf]
    let V := GeneralLinearGroup.map (PowerSeries.map (ψ p)) b.series
    refine (ModuleFlag.sp_framed V b.deg).trans ?_
    apply congrArg (fun M => framed M b.deg)
    ext i j
    change PowerSeries.constantCoeff (PowerSeries.map (ψ p) (b.series.val i j)) = _
    rw [← ht p hp i j, constantCoeff_taylorSeries]
  rw [hs]
  exact ⟨fun _ _ hle => Submodule.map_mono (anti_std hle),
    (framed_coordinates b.order (U p 0) b.deg).symm⟩

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
