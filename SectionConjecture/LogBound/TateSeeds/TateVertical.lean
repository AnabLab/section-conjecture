import SectionConjecture.LogBound.SeedEstimates.WireVertical
import SectionConjecture.LogBound.TateSeeds.Install

/-!
# The annular comparison on the installed scalar signal

Trcal 289–312. Compare the actual restricted route on the cusp circle.
Both the marked sheets and the shear word come from the original route
with the labels supplied to `install_cusps`. The unused phase never
changes the matrix.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open AnnularComparison Rect DiagramBounds HodgeBounds.FourierGates MarkedCharts
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open Exterior Matrix Real Filter MovingGates MovingGates.Vertical
open scoped Alphabet Matrix.Norms.L2Operator Classical
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid

open Adapter ArchSlice VolumeComparison Puiseux BoundaryCosts.Physical

variable {L : TensorBand} (v : CuspRoute Unit) {P : Pool} {o : Extras} {d : ℕ}
    {σ : qbar →+* ℂ} {S : Bool → ℝ}
    {ρ : ∀ l i, v.M.G →* Equiv.Perm (L.area l i)}
    {s : ∀ l i, Fin (v.r.n + 1) → Equiv.Perm (L.area l i)}
    {paths : CuspPath.Family P o d L}


/-- The cusp circle does not depend on the horizontal
phase. The convergence follows from any installed page. -/
theorem wet_of_labels
    (labels : ∀ l i, (paths l i).toCuspRoute = v.labels (ρ l i) (s l i))
    (wet : MarkedPath.Converges (CuspPath.paths paths) σ S) (θ : Circle) :
    ∀ j f, Absolute σ (P.tint S (pair 1 θ) ∘ cuspSlot) (v.fibre j f) := by
  have h : ∀ j f, Absolute σ (P.tint S (pair 1 θ) ∘ cuspSlot) ((paths 0 0).toCuspRoute.fibre j f) :=
    CuspPath.converges wet (pair 1 θ) 0 0
  rw [labels] at h
  exact h

/-- Evaluation of the original restricted markings, independent of the
chosen width, page and the other angle. -/
theorem labelled_gate
    (labels : ∀ l i, (paths l i).toCuspRoute = v.labels (ρ l i) (s l i))
    (wet : MarkedPath.Converges (CuspPath.paths paths) σ S) (x θ : Circle)
    (l : ℕ → ℕ) (i m : ℕ) :
    CuspPath.signal paths σ S (pair x θ) l i m =
      (gate σ (ρ l i) m (v.C * m) (s l i)
        (evalMarkings σ (P.tint S (pair 1 θ) ∘ cuspSlot) (v.wet_of_labels labels wet θ))).val := by
  rw [CuspPath.private_signal paths σ S (θ := pair x θ) (θ' := pair 1 θ) rfl]
  change evalM σ (P.tint S (pair 1 θ) ∘ cuspSlot) ((paths l i).toCuspRoute.seed m).val = _
  rw [labels]
  exact evalM_gate σ _ (ρ l i) m (v.C * m) (s l i) (v.wet_of_labels labels wet θ)

/-- A single alignment on the unlabelled chart for all pages, with
the actual label actions at the issued widths. -/
structure Rim (P : Pool) (S : Bool → ℝ) (σ : qbar →+* ℂ)
    (ρ : ∀ l i, v.M.G →* Equiv.Perm (L.area l i))
    (s : ∀ l i, Fin (v.r.n + 1) → Equiv.Perm (L.area l i)) (r : ℕ) where
  a : v.S.A →+* ℂ
  c : ℂ
  p : ℂ
  halo : CircleQuotient
  radius : ‖p‖ = exp (-S false)
  small : 4 * exp (-S false) ≤ 1
  clear : ∀ i ∈ v.S.C.holes, a i = c ∨ 4 * ‖p‖ ≤ ‖a i - c‖
  apart : ∀ i ∈ v.S.C.holes, 4 * ‖p‖ ≤ ‖a i - c - 1‖
  A : Matrix L.n L.n ℤ
  τ : Equiv.Perm L.X
  det : A.det ≠ 0
  size : ∀ i j, (A i j).natAbs ≤ r
  patch : Patches v.M a
  read : ∀ (wet : ∀ (θ : Circle) j f, Absolute σ (P.tint S (pair 1 θ) ∘ cuspSlot)
    (v.fibre j f)) l i,
    VerticalRead patch c p halo (ρ l i)
      (fun m => Transit.stamp L l i m (Wire.placedIdeal L A τ false)) (s l i)
      (fun θ => evalMarkings σ (P.tint S (pair 1 θ) ∘ cuspSlot) (wet θ))

/-- The jet threshold is chosen before the pool or the marking. -/
def firstJets : ℕ := (eventually_atTop.1 Wire.slices_of_pages).choose

theorem slices {r : ℕ} (hj : firstJets ≤ v.C)
    (labels : ∀ l i, (paths l i).toCuspRoute = v.labels (ρ l i) (s l i))
    (wet : MarkedPath.Converges (CuspPath.paths paths) σ S)
    (h : v.Rim P S σ ρ s r) :
    Transit.UniformSlices v.S.C.holes.card (100 * v.C) r S
      (CuspPath.signal paths σ S) := by
  refine (eventually_atTop.1 Wire.slices_of_pages).choose_spec _ hj v.M σ S _ r
    (fun _ => h.a) (fun _ => h.c) (fun _ => h.p) h.halo
    (fun _ => h.radius) h.small (fun _ => h.clear) (fun _ => h.apart) ?_
  intro x
  refine ⟨h.A, h.τ, h.det, h.size, h.patch, v.r.n, fun l i m => ?_⟩
  simp_rw [v.labelled_gate labels wet]
  exact (h.read (v.wet_of_labels labels wet) l i).short σ v.C m

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
