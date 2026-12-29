import SectionConjecture.LogBound.TateSeeds.RimCrossing
import SectionConjecture.LogBound.SeedEstimates.ReferenceSheets

/-!
# The scalar annular comparison from one reference crossing

The comparison uses the original monodromy and the shears on the
active register. The same integral row reduction works on all pages.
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


open ArchSlice.Wire PeriodCalibration ShearCalibration
open scoped UpperHalfPlane

variable {L : TensorBand} (v : CuspRoute Unit) {P : Pool}
    {σ : qbar →+* ℂ} {S : Bool → ℝ}
    (wet : ∀ (θ : Circle) j f, Absolute σ (P.tint S (pair 1 θ) ∘ cuspSlot) (v.fibre j f))

local notation "foot₀" => v.centre wet
local notation "point" θ => evalMarkings σ (P.tint S (pair 1 θ) ∘ cuspSlot) (wet θ)

/-- At a zero arc the issuing coordinates are sufficient for all angles. -/
theorem rim_of_stops
    (fixed : ∀ θ j,
      ((point θ) j).comp (Jet.origin v.S.C v.M.F) = (foot₀) ∧
      (v.r.arc j = 0 → (point θ) j = (point 1) j))
    (radius : ∀ θ,
      (point θ) 0 (Jet.coord v.S.C v.M.F) =
        (point θ) 0 (Jet.origin v.S.C v.M.F v.S.c) +
          (Real.exp (-S false) : ℂ) / ((rootHalo P.e).turn θ : ℂ))
    (mid : ∀ j, j ≠ 0 → j ≠ Fin.last v.r.n → v.r.arc j = 0)
    (loop : (v.γ (Fin.last v.r.n)).1 = (v.γ 0).1)
    (small : 4 * exp (-S false) ≤ 1)
    (clear : ∀ i ∈ v.S.C.holes, (foot₀) i = (foot₀) v.S.c ∨
      4 * exp (-S false) ≤ ‖(foot₀) i - (foot₀) v.S.c‖)
    (apart : ∀ i ∈ v.S.C.holes, 4 * exp (-S false) ≤ ‖(foot₀) i - (foot₀) v.S.c - 1‖)
    (a : v.M.G →* Equiv.Perm L.X) (row : Fin (v.r.n+1) → Token L)
    (ρ : ∀ l i, v.M.G →* Equiv.Perm (L.area l i))
    (action : ∀ l i g, ρ l i g = pageBoth l (left L (a g)) i)
    (A : Matrix L.n L.n ℤ) (τ : Equiv.Perm L.X)
    (det : A.det ≠ 0) {D d : ℕ} (size : A.det.natAbs ≤ D) (rows : Reduces L.n D d)
    {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}
    (m : MarkedLine v.M p L) (hm : m.base = (foot₀))
    (y : Fin (v.r.n + 1) → ℍ) (pos : L.n ↪ Fin v.r.n)
    (long : 2 ≤ v.r.n) (back : y (Fin.last v.r.n) = y 0)
    (start : (p (y 0)).val = (foot₀) v.S.c + 1)
    (short : ∀ j : Fin v.r.n,
      Jump p (y j.castSucc) (y j.succ) ∨ Jump p (y j.succ) (y j.castSucc))
    (coords : ∀ j, j ≠ 0 → j ≠ Fin.last v.r.n → (foot₀) (v.r.centre j) = (p (y j)).val)
    (first : row 0 = 1) (last : row (Fin.last v.r.n) = 1)
    (inside : ∀ i, (pos i).succ ≠ Fin.last v.r.n)
    (skip : ∀ j : Fin v.r.n, j ∉ Set.range pos → row j.succ = 1)
    (read : ∀ i, Letters.Reads m a τ (y (pos i).succ) ((point 1) (pos i).succ)
      (row (pos i).succ) i (A.col i)) :
    Nonempty (v.Rim P S σ ρ (fun l i j => pageBoth l (row j) i) d) := by
  have matchAt (j) (h : j ≠ 0) (hj : j ≠ Fin.last v.r.n) :
      (point 1) j (Jet.coord v.S.C v.M.F) = (p (y j)).val := by
    rw [← coords j h hj, ← (fixed 1 j).1, RingHom.comp_apply]
    let u := P.tint S (pair 1 1) ∘ cuspSlot
    change eval σ u ((TateSeeds.fibre v.U).run ((v.γ j).1
        (algebraMap v.S.C.B v.M.F.A v.S.C.w))) =
      eval σ u ((TateSeeds.fibre v.U).run ((v.γ j).1 (algebraMap v.S.C.B v.M.F.A
        (algebraMap v.S.A v.S.C.B (v.r.centre j)))))
    rw [(v.γ j).2.line, (v.γ j).2.base, vertexLine, mid j h hj,
      Polynomial.eval₂_zero, add_zero]
  have cross := Letters.crossing m a τ ((foot₀) v.S.c) y (point 1) row pos A
    long back start short (fun j => (fixed 1 j).1.trans hm.symm)
    matchAt first last inside skip read
  rw [hm] at cross
  obtain ⟨F, crossing⟩ := cross
  exact v.rim_of_crossing wet fixed radius mid loop small clear apart a row ρ action
    A τ det size rows F crossing

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
