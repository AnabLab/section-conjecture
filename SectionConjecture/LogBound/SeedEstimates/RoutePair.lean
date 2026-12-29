import SectionConjecture.LogBound.MovingGates.PairedKnot
import SectionConjecture.LogBound.SeedEstimates.StepDisplacement
import SectionConjecture.LogBound.MovingGates.ScriptPair
import SectionConjecture.LogBound.MovingGates.RouteSplice

/-!
# A moving route at two phases

Take the product of the two evaluation homomorphisms at each
vertex. The gate over the product ring has exactly the two prescribed
projections, so both orientations inherit the same recipe.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter MatrixApprox
open Presentation CAT Circuit VolumeComparison HodgeBounds CompositeHeights
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter Puiseux MarkedCharts MovingGates ArchTransfer
open scoped Grid Alphabet Matrix.Norms.L2Operator

namespace Wire

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (p : Wire L ℓ σ)
    {X : Type} [Fintype X] [DecidableEq X]

/-- Read a step from the evaluated markings. -/
theorem atRoots_tint (wet : p.Wet) (θ : Spin) (ρ : p.M.G →* Equiv.Perm X)
    (d : ℕ) (i j : Fin (p.r.n + 1)) :
    p.atRoots ρ d i j (Puiseux.tint ℓ.e ℓ.S θ) =
      step σ ρ d (p.C * d) (evalMarkings σ (p.palette θ) (wet θ) i)
        (evalMarkings σ (p.palette θ) (wet θ) j) := by
  rw [atRoots, p.extend_tint]
  let U := absoluteRing σ (p.palette θ)
  let c := constAt σ (p.palette θ)
  let a (i : Fin (p.r.n + 1)) := (p.marks i).codRestrict U (wet θ i)
  let M := step c ρ d (p.C * d) (a i) (a j)
  have he : M.map U.subtype = step HahnSeries.C ρ d (p.C * d) (p.marks i) (p.marks j) :=
    step_map ..
  rw [← he]
  change M.map (evalRingHom σ (p.palette θ)) = _
  rw [show M = step c ρ d (p.C * d) (a i) (a j) from rfl, step_map,
    evalRingHom_comp_constAt]
  rfl

def joint (wet : p.Wet) (θ φ : Spin) (i : Fin (p.r.n + 1)) : p.M.F.A →+* ℂ × ℂ :=
  (evalMarkings σ (p.palette θ) (wet θ) i).prod (evalMarkings σ (p.palette φ) (wet φ) i)

variable {H D s K : ℝ} {d : ℕ} {θ φ : Spin}

/-- Both directions of all elementary steps satisfy the same leaf test. -/
theorem joint_step (wet : p.Wet)
    (h : p.StepBound H D s K d θ φ) (ρ : p.M.G →* Equiv.Perm X) (i j : Fin (p.r.n + 1)) :
    pairedLeaves H D s K (step (σ.prod σ) ρ d (p.C * d) (p.joint wet θ φ i) (p.joint wet θ φ j)) := by
  have m := h ρ i j
  dsimp only at m
  rw [p.atRoots_tint wet, p.atRoots_tint wet] at m
  unfold pairedLeaves
  rw [step_map, step_map]
  exact m

/-- The doubled gate and its inverse fit at the route depth. On
either projection use the matching on the torus of the original slice. -/
theorem paired_gate (g : p.Slice) (wet : p.Wet)
    (h : p.StepBound H D s K d θ φ) (l : ℕ → ℕ) (i : ℕ) :
    Paired (pairedLeaves H D s K) (1 + p.r.n + 1 + 8) (ℓ.port (RingHom.id ℂ) θ) (ℓ.port (RingHom.id ℂ) φ)
      (g.g l i d) := by
  let U := gate (σ.prod σ) (p.ρ l i) d (p.C * d) (p.shear l i) (p.joint wet θ φ)
  refine ⟨U, splice_gate (fun _ => p.joint_step wet h (p.ρ l i) _ _)
    (fun _ => p.joint_step wet h (p.ρ l i) _ _), ?_, ?_⟩
  · apply Port.Traces.of_val (g.ok θ l i d)
    change U.val.map (RingHom.fst ℂ ℂ) = _
    rw [g.fwd, p.reads wet, gate_map]
    rfl
  · apply Port.Traces.of_val (g.ok φ l i d)
    change U.val.map (RingHom.snd ℂ ℂ) = _
    rw [g.fwd, p.reads wet, gate_map]
    rfl

end Wire
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
