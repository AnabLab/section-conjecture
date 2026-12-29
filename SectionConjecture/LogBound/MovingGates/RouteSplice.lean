import SectionConjecture.LogBound.MovingGates.Route
import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.FixedMesh

/-!
# Depth of a marked path gate

Section 20.4 and [M] lines 7224–7268. Each step is used as a leaf,
once for each orientation. The depth of the doubled recipe depends
only on the number of steps. The same argument works after changing
the marking level, labels, mode count or intermediate truncation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems HodgeBounds CompositeHeights VolumeComparison
open MarkedCharts Transport.Adapter

variable {S : Bottom} {M : MarkedChart S} {L : Type} [Fintype L] [DecidableEq L]
    {R : Type} [CommRing R] {P : Leaves R} {D m n : ℕ} {C : qbar →+* R}
    {ρ : M.G → Equiv.Perm L} {shear : Fin (n+1) → Equiv.Perm L}
    {γ : Fin (n+1) → (M.F.A →+* R)}

/-- The permutation in the path convention acts on rows. -/
theorem knot_shear (σ : Equiv.Perm L) {d : ℕ} :
    Knot P d (shearMat (R := R) D σ) :=
  .perm (Equiv.prodCongr σ (Equiv.refl (Fin D))).symm

theorem knot_forward
    (h : ∀ i : Fin n, P (step C ρ D m (γ i.castSucc) (γ i.succ))) :
    Knot P (1 + n + 1) (forward C ρ D m shear γ) := by
  refine Knot.mul ?_ (knot_shear _)
  let a := ((List.finRange n).map fun i =>
    shearMat D (shear i.succ) * step C ρ D m (γ i.castSucc) (γ i.succ)).reverse
  have v : ∀ y ∈ a, Knot P 1 y := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    exact (knot_shear _).mul (.seed (h i))
  exact (Knot.list_prod v).mono (by simp [a])

theorem knot_backward
    (h : ∀ i : Fin n, P (step C ρ D m (γ i.succ) (γ i.castSucc))) :
    Knot P (1 + n + 1) (backward C ρ D m shear γ) := by
  refine Knot.mul ?_ (knot_shear _)
  let a := (List.finRange n).map fun i =>
    shearMat D (shear i.castSucc)⁻¹ * step C ρ D m (γ i.succ) (γ i.castSucc)
  have v : ∀ y ∈ a, Knot P 1 y := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact (knot_shear _).mul (.seed (h i))
  exact (Knot.list_prod v).mono (by simp [a])

/-- Both the gate and its polynomial inverse fit in one recipe. -/
theorem splice_gate
    (h : ∀ i : Fin n, P (step C ρ D m (γ i.castSucc) (γ i.succ)))
    (r : ∀ i : Fin n, P (step C ρ D m (γ i.succ) (γ i.castSucc))) :
    Splice P (1 + n + 1 + 8) (gate C ρ D m shear γ) :=
  splice_double (knot_forward h) (knot_backward r)

/-- For the two-variable restriction it suffices to check the
pool bounds on adjacent pairs of marked vertices. -/
theorem shear_routes {p : Pool} {o : Extras} {l : ℕ}
    {y : Fin (n+1) → (M.F.A →+* Puiseux Bool qbar)}
    (depth : 1 + n + 1 + 8 ≤ l)
    (h : ∀ i : Fin n, p.bits o D (step HahnSeries.C ρ D m (y i.castSucc) (y i.succ)))
    (r : ∀ i : Fin n, p.bits o D (step HahnSeries.C ρ D m (y i.succ) (y i.castSucc))) :
    p.ShearRoutes o l D (gate HahnSeries.C ρ D m shear y) :=
  ⟨(splice_gate h r).mono depth, det_gate ..⟩

end
end SectionConjecture.LogBound.MovingGates
