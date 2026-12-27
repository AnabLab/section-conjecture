import SectionConjecture.LogBound.MovingGates.Vertical.Patches
import SectionConjecture.LogBound.MovingGates.Vertical.Trail
import SectionConjecture.LogBound.MovingGates.Vertical.Accuracy

/-!
# Vertical slices from short marked paths

For trcal 289–312, [M] 7186–7279 and 8121–8227, take short steps on
a compact family of disks at the centre of each vertical slice. The
word in the deck transformations and shears gives the ideal action.
This supplies the exponential accuracy used by `uniform_of_marked`.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open AnnularComparison Rect DiagramBounds MarkedCharts
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open Exterior Matrix Real Filter
open scoped Alphabet Matrix.Norms.L2Operator Classical
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid

variable {S : Bottom}

/-- A sampled path with short steps at its centre. Both directions
of each step use the same local alignment. Its ideal permutation is
specified on the finite labels and modes, before estimating any matrix. -/
def ShortPage {P : MarkedChart S} {a : S.A →+* ℂ}
    (F : Patches P a) (N : ℕ) (c p : ℂ) (halo : CircleQuotient)
    (σ : qbar →+* ℂ) (C₁ : ℕ) (X : Type) [Fintype X] [DecidableEq X] (D : ℕ)
    (ideal : Equiv.Perm ((X × X) × Fin D))
    (w : Circle → Matrix (Ax X X (Bool × Fin D)) (Ax X X (Bool × Fin D)) ℂ) : Prop :=
  ∃ (ρ : P.G →* Equiv.Perm (X × X)) (n : ℕ)
    (shear : Fin (n + 3) → Equiv.Perm (X × X)) (v : Fin (n + 1) → P.F.A →+* ℂ)
    (γ : Fin (n + 3) → P.F.A →+* ℂ) (δ : Circle → Fin (n + 3) → P.F.A →+* ℂ)
    (g : Fin (n + 2) → P.G),
    (∀ g, ∃ q : Equiv.Perm X, ρ g = q.prodCongr (.refl X)) ∧
    (∀ i, (v i).comp (Jet.origin S.C P.F) = a) ∧
    shear 0 = 1 ∧ shear (Fin.last (n + 2)) = 1 ∧
    fixedMiddle v γ ∧ (∀ θ, fixedMiddle v (δ θ)) ∧
    fibreLit P a c 1 (γ 0) ∧ (∀ θ, fibreLit P a c (p / (halo.turn θ : ℂ)) (δ θ 0)) ∧
    n + 2 ≤ N ∧ (∀ j, F.Along (γ j.castSucc) (γ j.succ) (g j)) ∧
    idealPermutation D shear (fun j => modeAction ρ D (g j)) = ideal ∧
    w = fun θ => (gate σ ρ D (C₁ * D) shear (δ θ)).val

/-- Choose the jet length factor before the marked chart and all sampling
data. It suffices to realize the signal on the sampled entries by the
short marked paths with the prescribed ideal shear. No additional
per-entry norm estimate is required. -/
theorem uniform_of_short : ∀ᶠ C₁ : ℕ in atTop,
    ∀ {S : Bottom} {L : TensorBand} (k η : ℝ) (w : L.Signal)
    (P : MarkedChart S) (a : Circle → S.A →+* ℂ) (c p : Circle → ℂ)
    (halo : CircleQuotient) (σ : qbar →+* ℂ)
    (A : Matrix L.n L.n ℤ) (r : ℕ) (_ : A.det ≠ 0)
    (_ : ∀ i j, (A i j).natAbs ≤ r)
    (R : Bool → ℝ) (_ : ∀ x, ‖p x‖ = exp (-R false)) (_ : 4 * exp (-R false) ≤ 1)
    (_ : ∀ x, ∀ i ∈ S.C.holes, a x i = c x ∨ 4 * ‖p x‖ ≤ ‖a x i - c x‖)
    (_ : ∀ x, ∀ i ∈ S.C.holes, 4 * ‖p x‖ ≤ ‖a x i - c x - 1‖)
    (_ : ∀ x, ∃ (F : Patches P (a x)) (N : ℕ), ∀ n i,
      let l := TensorBand.span n
      let d := TensorBand.tone k η n i
      ShortPage F N (c x) (p x) halo σ C₁ (L.row l i) d
        (Transit.stamp L l i d (PeriodCalibration.pocket L A false))
        (fun θ => w (pair x θ) l i d)),
    Transit.UniformSlices S.C.holes.card (100 * C₁) r R
      (complete k η (PeriodCalibration.pocket L A) w) := by
  filter_upwards [exists_marked_step_close, eventually_ge_atTop 1] with C₁ estimate hC₁
  intro S L k η w P a c p halo σ A r hdet hsize R hp hs hc hu h
  apply uniform_of_marked k η w P a c p halo σ C₁ hC₁ A r hdet hsize R hp hs hc hu
  intro x
  obtain ⟨F, N, samples⟩ := h x
  obtain ⟨K, hK, bound⟩ := estimate F σ
  obtain ⟨H, accurate⟩ := page_accuracy K hK (N + (N + 1))
  refine ⟨1, H, one_pos, fun n i => ?_⟩
  let l := TensorBand.span n
  let d := TensorBand.tone k η n i
  obtain ⟨ρ, m, shear, v, γ, δ, g, hρ, hv, h0, hl, hγ, hδ, he, hr, len, along,
    perm, rim⟩ := samples n i
  refine ⟨gate σ ρ d (C₁ * d) shear γ,
    ⟨ρ, m, shear, v, γ, δ, hρ, hv, h0, hl, hγ, hδ, he, hr, rfl, rim⟩, ?_⟩
  have E j := bound ρ d (along j)
  obtain ⟨f, b⟩ := forward_backward_trail σ ρ d (C₁ * d) shear γ
    (fun j => modeAction ρ d (g j)) hK (fun j => (E j).1) (fun j => (E j).2)
  rw [div_one]
  exact accurate A l i d perm (f.mono (by omega)) (b.mono (by omega))

end
end SectionConjecture.LogBound.MovingGates.Vertical
