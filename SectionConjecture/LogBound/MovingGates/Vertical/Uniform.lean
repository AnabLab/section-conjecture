import SectionConjecture.LogBound.MovingGates.Vertical.Disk
import SectionConjecture.LogBound.MovingGates.Vertical.Ends
import SectionConjecture.LogBound.MovingGates.Vertical.Complete

/-!
# Uniform vertical slices on sampled marked paths

For trcal 289–312, [M] 8121–8227 and Proof-SeedSquare §4, the
arithmetic signal is read only at sampled page lengths and mode counts.
At each such entry we use the actual doubled gate at the centre and on
the rim. We need an approximation to the ideal shear only at the centre.
The same completed signal works for all vertical slices.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open AnnularComparison Rect DiagramBounds MarkedCharts
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open Exterior Matrix Real
open scoped Alphabet Matrix.Norms.L2Operator Classical
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid

variable {S : Bottom}

/-- A sampled centre matrix and the corresponding rim values arise
from one marked path. The lifts at the two moving ends coincide. The
interior vertices are constant on the slice. -/
def OnPage (P : MarkedChart S) (a : S.A →+* ℂ) (c p : ℂ) (halo : CircleQuotient)
    (σ : qbar →+* ℂ) (C₁ : ℕ) (X : Type) [Fintype X] [DecidableEq X] (D : ℕ)
    (u : GL (Ax X X (Bool × Fin D)) ℂ)
    (w : Circle → Matrix (Ax X X (Bool × Fin D)) (Ax X X (Bool × Fin D)) ℂ) : Prop :=
  ∃ (ρ : P.G →* Equiv.Perm (X × X)) (n : ℕ)
    (shear : Fin (n + 3) → Equiv.Perm (X × X)) (v : Fin (n + 1) → P.F.A →+* ℂ)
    (γ : Fin (n + 3) → P.F.A →+* ℂ) (δ : Circle → Fin (n + 3) → P.F.A →+* ℂ),
    (∀ g, ∃ q : Equiv.Perm X, ρ g = q.prodCongr (.refl X)) ∧
    (∀ i, (v i).comp (Jet.origin S.C P.F) = a) ∧
    shear 0 = 1 ∧ shear (Fin.last (n + 2)) = 1 ∧
    fixedMiddle v γ ∧ (∀ θ, fixedMiddle v (δ θ)) ∧
    fibreLit P a c 1 (γ 0) ∧ (∀ θ, fibreLit P a c (p / (halo.turn θ : ℂ)) (δ θ 0)) ∧
    u = gate σ ρ D (C₁ * D) shear γ ∧
    w = fun θ => (gate σ ρ D (C₁ * D) shear (δ θ)).val

/-- Uniform slices with slope `6 * (100 * C₁)` and at most one more
deleted point than the number of punctures. Both bounds precede the
choice of repetition. The additive pole cost and the exponential
accuracy constants may depend on the horizontal angle. -/
theorem uniform_of_marked {L : TensorBand} (k η : ℝ) (w : L.Signal)
    (P : MarkedChart S) (a : Circle → S.A →+* ℂ) (c p : Circle → ℂ)
    (halo : CircleQuotient) (σ : qbar →+* ℂ) (C₁ : ℕ) (hC₁ : 0 < C₁)
    (A : Matrix L.n L.n ℤ) (r : ℕ) (hdet : A.det ≠ 0)
    (hsize : ∀ i j, (A i j).natAbs ≤ r)
    (R : Bool → ℝ) (hp : ∀ x, ‖p x‖ = exp (-R false)) (hs : 4 * exp (-R false) ≤ 1)
    (hc : ∀ x, ∀ i ∈ S.C.holes, a x i = c x ∨ 4 * ‖p x‖ ≤ ‖a x i - c x‖)
    (hu : ∀ x, ∀ i ∈ S.C.holes, 4 * ‖p x‖ ≤ ‖a x i - c x - 1‖)
    (h : ∀ x, ∃ t H : ℝ, 0 < t ∧ ∀ n i,
      let l := TensorBand.span n
      let d := TensorBand.tone k η n i
      ∃ u : GL (L.box l i d) ℂ,
        OnPage P (a x) (c x) (p x) halo σ C₁ (L.row l i) d u
          (fun θ => w (pair x θ) l i d) ∧
        ‖u.val - (pm ℂ (pageSector l (Fin d) (PeriodCalibration.pocket L A) i)).val‖ ≤
          exp (H - d / t)) :
    Transit.UniformSlices S.C.holes.card (100 * C₁) r R
      (complete k η (PeriodCalibration.pocket L A) w) := by
  intro x
  obtain ⟨B, he, hh, dark, nz, free⟩ :=
    exists_disk S.C (a x) (c x) (p x) halo (R false) (hp x)
      (by rw [hp x]; exact hs) (hc x) (hu x)
  obtain ⟨t, H, ht, samples⟩ := h x
  obtain ⟨W, ends⟩ := exists_ends P (a x) C₁ hC₁
  refine ⟨B, he ▸ hp x, dark, slice_of_selected k η w A r hdet hsize
    (W := 6 * W + 3) (by omega) (H := H) ht ?_⟩
  intro n i
  obtain ⟨u, page, sharp⟩ := samples n i
  refine ⟨u, ?_, sharp⟩
  obtain ⟨ρ, m, shear, v, γ, δ, hρ, hv, first, last, hγ, hδ, h0, hr, hcp, hrim⟩ := page
  rw [hcp, hrim]
  exact sky_gate σ ρ _ _ v shear first last
    (ends σ ρ _ v B (c x) hρ hv nz free) γ δ hγ hδ h0 (by rw [he, hh]; exact hr)

end
end SectionConjecture.LogBound.MovingGates.Vertical
