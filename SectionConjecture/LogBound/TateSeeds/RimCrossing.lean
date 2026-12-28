import SectionConjecture.LogBound.TateSeeds.TateVertical
import SectionConjecture.LogBound.SeedEstimates.VerticalPath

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


open ArchSlice.Wire PeriodCalibration

variable {L : TensorBand} (v : CuspRoute Unit) {P : Pool}
    {σ : qbar →+* ℂ} {S : Bool → ℝ}
    (wet : ∀ (θ : Circle) j f, Absolute σ (P.tint S (pair 1 θ) ∘ cuspSlot) (v.fibre j f))

/-- Specialize the chart at the first vertex and angle one. -/
def centre : v.S.A →+* ℂ :=
  (evalMarkings σ (P.tint S (pair 1 1) ∘ cuspSlot) (wet 1) 0).comp
    (Jet.origin v.S.C v.M.F)

local notation "base" => v.centre wet
local notation "point" θ => evalMarkings σ (P.tint S (pair 1 θ) ∘ cuspSlot) (wet θ)

/-- A reference crossing accounts for all labels, including the passive slots. -/
theorem rim_of_crossing
    (fixed : ∀ θ j,
      ((point θ) j).comp (Jet.origin v.S.C v.M.F) = (base) ∧
      (v.r.arc j = 0 → (point θ) j = (point 1) j))
    (radius : ∀ θ,
      (point θ) 0 (Jet.coord v.S.C v.M.F) =
        (point θ) 0 (Jet.origin v.S.C v.M.F v.S.c) +
          (Real.exp (-S false) : ℂ) / ((rootHalo P.e).turn θ : ℂ))
    (mid : ∀ j, j ≠ 0 → j ≠ Fin.last v.r.n → v.r.arc j = 0)
    (loop : (v.γ (Fin.last v.r.n)).1 = (v.γ 0).1)
    (small : 4 * exp (-S false) ≤ 1)
    (clear : ∀ i ∈ v.S.C.holes, (base) i = (base) v.S.c ∨
      4 * exp (-S false) ≤ ‖(base) i - (base) v.S.c‖)
    (apart : ∀ i ∈ v.S.C.holes, 4 * exp (-S false) ≤ ‖(base) i - (base) v.S.c - 1‖)
    (a : v.M.G →* Equiv.Perm L.X) (row : Fin (v.r.n+1) → Token L)
    (ρ : ∀ l i, v.M.G →* Equiv.Perm (L.area l i))
    (action : ∀ l i g, ρ l i g = pageBoth l (left L (a g)) i)
    (A : Matrix L.n L.n ℤ) (τ : Equiv.Perm L.X)
    (det : A.det ≠ 0) {D d : ℕ} (size : A.det.natAbs ≤ D) (rows : Reduces L.n D d)
    (F : Patches v.M (base))
    (cross : Letters.Crossing F ((base) v.S.c) a (placedIdeal L A τ false) row (point 1)) :
    Nonempty (v.Rim P S σ ρ (fun l i j => pageBoth l (row j) i) d) := by
  have norm : ‖(exp (-S false) : ℂ)‖ = exp (-S false) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  obtain ⟨g, eq, bound⟩ := rows A det size
  refine ⟨⟨(base), (base) v.S.c, exp (-S false), rootHalo P.e,
    norm, small, ?_, ?_, g.val * A, PeriodCalibration.labels L g * τ, eq.trans_ne det,
    bound, F, ?_⟩⟩
  · simpa only [norm] using clear
  · simpa only [norm] using apart
  intro _ l i
  simp only [placedIdeal_mul]
  refine cross.read (δ := fun θ => point θ) (fun j => (fixed 1 j).1) ?_
    (fun θ j h k => (fixed θ j).2 (mid j h k)) ?_ l i _ (action l i)
  · intro θ
    ext f
    simp only [evalMarkings_apply, fibre, substMarking_apply, loop]
  · intro θ
    refine ⟨(fixed θ 0).1, ?_⟩
    rw [radius]
    exact congrArg (· + _) (RingHom.congr_fun (fixed θ 0).1 v.S.c)

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
