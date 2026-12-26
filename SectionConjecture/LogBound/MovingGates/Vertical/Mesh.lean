import SectionConjecture.LogBound.MovingGates.Vertical.Rim
import SectionConjecture.LogBound.MovingGates.Vertical.ShortGate
import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.FixedMesh

/-!
# Vertical slices of the arithmetic mesh

Combine the evaluation of the two-variable series in trmark 163–184,
222–256 with the short-path criterion for the annular comparison in
trcal 289–312, [M] 7140–7179 and 8121–8227. The input identifies
the arithmetic gate over the series ring, before the sampling angle
is chosen. There is no comparison of complex matrices to assume.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds MarkedCharts
open VolumeComparison Puiseux CompositeHeights DiagramBounds
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open Adapter Matrix Filter
open scoped Alphabet Classical
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid

variable {S : Bottom} {P : MarkedChart S} {a : S.A →+* ℂ}

/-- A sampled matrix over the Puiseux series ring is the arithmetic
gate of the short path. At the centre, only the interior markings
must match their series evaluations at the reference angle. -/
def SeriesPage (F : Patches P a) (N : ℕ) (p : Pool) (R : Bool → ℝ) (x : Circle)
    (σ : qbar →+* ℂ) (C₁ : ℕ) (X : Type) [Fintype X] [DecidableEq X] (D : ℕ)
    (ideal : Equiv.Perm ((X × X) × Fin D))
    (M : Matrix ((X × X) × Bool × Fin D) ((X × X) × Bool × Fin D) (Puiseux Bool qbar)) :
    Prop :=
  ∃ (ρ : P.G →* Equiv.Perm (X × X)) (n : ℕ)
    (shear : Fin (n + 3) → Equiv.Perm (X × X))
    (γ : Fin (n + 3) → P.F.A →+* ℂ) (β : Fin (n + 3) → P.F.A →+* Puiseux Bool qbar)
    (g : Fin (n + 2) → P.G),
    (∀ g, ∃ q : Equiv.Perm X, ρ g = q.prodCongr (.refl X)) ∧
    shear 0 = 1 ∧ shear (Fin.last (n + 2)) = 1 ∧
    RimMarkings p.e β ∧
    (∀ (θ : Circle) i f, Absolute σ (p.tint R (pair x θ)) (β i f)) ∧
    γ (Fin.last (n + 2)) = γ 0 ∧ fibreLit P a (a S.c) 1 (γ 0) ∧
    (∀ (j : Fin (n + 1)) f,
      γ j.castSucc.succ f = eval σ (p.tint R (pair x 1)) (β j.castSucc.succ f)) ∧
    n + 2 ≤ N ∧ (∀ j, F.Along (γ j.castSucc) (γ j.succ) (g j)) ∧
    idealPermutation D shear (fun j => modeAction ρ D (g j)) = ideal ∧
    M = (gate HahnSeries.C ρ D (C₁ * D) shear β).val

/-- A series page with the given base movement realizes the complex
signal on the full vertical circle, with the powered root quotient. -/
theorem SeriesPage.short {F : Patches P a} {N : ℕ} {p : Pool} {R : Bool → ℝ} {x : Circle}
    {σ : qbar →+* ℂ} {C₁ : ℕ} {X : Type} [Fintype X] [DecidableEq X] {D : ℕ}
    {ideal : Equiv.Perm ((X × X) × Fin D)} {M}
    (h : SeriesPage F N p R x σ C₁ X D ideal M)
    (ha : Tuning S.m P.q σ (horizontal R x) a) :
    ShortPage F N (a S.c) (Real.exp (-R false)) (rootHalo p.e) σ C₁ X D ideal
      (fun θ => evalM σ (p.tint R (pair x θ)) M) := by
  obtain ⟨ρ, n, shear, γ, β, g, hρ, h0, hl, markings, conv, hc, lit, mid, len, along,
    perm, rfl⟩ := h
  obtain ⟨v, δ, hv, base, fixed, rim, agree⟩ := markings.sampled (p := p) R x ha conv
    ρ D (C₁ * D) shear
  exact ⟨ρ, n, shear, v, γ, δ, g, hρ, base, h0, hl,
    ⟨hc, fun j => RingHom.ext fun f => (mid j f).trans (hv j f).symm⟩,
    fixed, lit, rim, len, along, perm, funext agree⟩

/-- The arithmetic mesh has uniform vertical slices on its completed
signal. Series and short path data are required only on the samples.
All nonsampled entries are filled by the same doubled ideal shear. -/
theorem uniform_of_mesh : ∀ᶠ C₁ : ℕ in atTop,
    ∀ {S : Bottom} {L : TensorBand} (k η : ℝ) {p : Pool} {o : Extras} {b : ℕ}
      (v : MeshData p o b L) (P : MarkedChart S) (a : Circle → S.A →+* ℂ)
      (σ : qbar →+* ℂ) (A : Matrix L.n L.n ℤ) (r : ℕ) (_ : A.det ≠ 0)
      (_ : ∀ i j, (A i j).natAbs ≤ r) (R : Bool → ℝ) (_ : 4 * Real.exp (-R false) ≤ 1)
      (_ : ∀ x, Tuning S.m P.q σ (horizontal R x) (a x))
      (_ : ∀ x, ∀ i ∈ S.C.holes, a x i = a x S.c ∨
        4 * Real.exp (-R false) ≤ ‖a x i - a x S.c‖)
      (_ : ∀ x, ∀ i ∈ S.C.holes, 4 * Real.exp (-R false) ≤ ‖a x i - a x S.c - 1‖)
      (_ : ∀ x, ∃ (F : Patches P (a x)) (N : ℕ), ∀ n i,
        let l := TensorBand.span n
        let d := TensorBand.tone k η n i
        SeriesPage F N p R x σ C₁ (L.row l i) d
          (Transit.stamp L l i d (PeriodCalibration.pocket L A false)) (v.g l i d).val),
    Transit.UniformSlices S.C.holes.card (100 * C₁) r R
      (complete k η (PeriodCalibration.pocket L A) (v.signalAt σ R)) := by
  filter_upwards [uniform_of_short] with C₁ short
  intro S L k η p o b v P a σ A r hdet hsize R hs ha hc hu h
  have hp : ‖(Real.exp (-R false) : ℂ)‖ = Real.exp (-R false) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine short k η (v.signalAt σ R) P a (fun x => a x S.c) (fun _ => Real.exp (-R false))
    (rootHalo p.e) σ A r hdet hsize R (fun _ => hp) hs ?_ ?_ ?_
  · simpa only [hp] using hc
  · simpa only [hp] using hu
  · intro x
    obtain ⟨F, N, samples⟩ := h x
    exact ⟨F, N, fun n i => (samples n i).short (ha x)⟩

end
end SectionConjecture.LogBound.MovingGates.Vertical
