import SectionConjecture.LogBound.TateSeeds.CuspDescent
import SectionConjecture.LogBound.TateSeeds.Gate
import SectionConjecture.LogBound.SeedEstimates.MarkedPath
import SectionConjecture.LogBound.BoundaryCosts.ScalarSlot

/-!
# From a fitted Tate route to the scalar path

Trchoice §23.1, item 4, and [S] lines 8502–8543. Restrict all
vertices at the centre of the same chart. Keep the cusp root as
the only variable, even after insertion in the common pool.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds VolumeComparison Puiseux
open Transport Adapter MarkedCharts MovingGates FullRows
open BoundaryCosts.Physical

/-- The marked route before restriction to the centre. -/
structure CuspRoute (X : Type) where
  S : Bottom
  U : Coords S
  M : MarkedChart S
  ρ : M.G → Equiv.Perm X
  r : Route S X
  fit : r.Fit M
  γ : r.Markings M U
  C : ℕ

variable {X : Type}

namespace CuspRoute

variable (v : CuspRoute X)

/-- The chart fit suffices to restrict all the markings. -/
theorem rooted (i : Fin (v.r.n + 1)) (y : v.M.F.A) :
    (v.γ i).1 y ∈ (TateSeeds.fibre v.U).Rooted := by
  classical
  obtain ⟨_, _, _, h⟩ := lit_route v.U v.r
  obtain ⟨_, _, _, hl⟩ := h v.M v.fit
  exact TateSeeds.rooted_of_lit (hl v.γ) i y

/-- Markings in the cusp root alone. -/
def fibre (i : Fin (v.r.n + 1)) : v.M.F.A →+* Puiseux Unit qbar :=
  substMarking (TateSeeds.fibre v.U) (v.γ i).1 (v.rooted i)

/-- The scalar path uses the private variable for the cusp root. -/
def point (i : Fin (v.r.n + 1)) : v.M.F.A →+* Puiseux Bool qbar :=
  (Puiseux.rename cuspSlot).comp (v.fibre i)

variable [Fintype X] [DecidableEq X]

/-- The one-variable matrix from the original seed construction. -/
abbrev seed (D : ℕ) :=
  TateSeeds.seedGate v.ρ D (v.C * D) v.r v.γ v.rooted

/-- The two-variable marked gate is the same unit as the
one-variable seed inserted in the private slot. -/
theorem inserted (D : ℕ) :
    gate HahnSeries.C v.ρ D (v.C * D) v.r.shear v.point =
      renameGate cuspSlot (v.seed D) :=
  (rename_gate cuspSlot v.ρ D (v.C * D) v.r.shear v.fibre).symm

end CuspRoute

/-- Supply the elementary bounds on the adjacent steps after
restriction. There is no separate field test on the scalar seed. -/
structure CuspPath (P : Pool) (o : Extras) (d : ℕ)
    (X : Type) [Fintype X] [DecidableEq X] extends CuspRoute X where
  depth : 1 + r.n + 1 + 8 ≤ d
  forth (D : ℕ) (i : Fin r.n) : P.bits o D
    (step HahnSeries.C ρ D (C*D) (toCuspRoute.point i.castSucc) (toCuspRoute.point i.succ))
  back (D : ℕ) (i : Fin r.n) : P.bits o D
    (step HahnSeries.C ρ D (C*D) (toCuspRoute.point i.succ) (toCuspRoute.point i.castSucc))

namespace CuspPath

variable [Fintype X] [DecidableEq X] {P : Pool} {o : Extras} {d : ℕ}
    (v : CuspPath P o d X)

/-- The marked path for the common mesh of the two seeds. -/
def path : MarkedPath P o d X where
  S := v.S
  M := v.M
  ρ := v.ρ
  n := v.r.n
  depth := v.depth
  shear := v.r.shear
  γ := v.point
  C := v.C
  forth := v.forth
  back := v.back

/-- Pull the common field test back along the private slot. This
works for every mode count, including the sampled frequencies. -/
theorem descend {K : Type} [Field K] [NumberField K] (φ : K →+* qbar)
    (cover : ↑o.2.1 ⊆ Set.range φ) (D : ℕ) :
    downU φ (gate HahnSeries.C v.ρ D (v.C * D) v.r.shear v.point) =
      renameGate cuspSlot (downU φ (v.seed D)) := by
  have h := shear_routes (shear := v.r.shear) v.depth (v.forth D) (v.back D)
  rw [v.inserted] at h ⊢
  exact downU_rename cuspSlot φ _ (Pool.MeshSubfield.fixed h.splice.1 φ cover)
    (Pool.MeshSubfield.fixed h.splice.2 φ cover)

end CuspPath
end
end SectionConjecture.LogBound.SeedEstimates
