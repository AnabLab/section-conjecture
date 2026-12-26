import SectionConjecture.LogBound.TraceCharts.OverSpread
import SectionConjecture.LogBound.MovingGates.SeedMarkings

/-!
# Fitted routes on the translated cover

Use the given vertex names in any order, with arbitrary permutations
of the labels. The chart at the centre is read via a complex point of
the same cover. The increment at a hole is the cusp variable itself.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.OverSpread

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts MovingGates
open scoped Classical

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Bottom} {W : Coords S} {C : D.OnCover s z σ}
  (X : OverSpread S W C) {Y : Type} {l : ℕ}

/-- The full algebraic route, before restricting either parameter. -/
def route (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y) : Route S Y where
  n := l
  centre i := X.centre (j i)
  arc i := if X.centre (j i) ∈ S.C.holes then Polynomial.X else 0
  shear := shear

theorem centre_eq_cusp (j : J) (h : X.centre j ∈ S.C.holes) : X.centre j = S.c :=
  (X.vertex j).resolve_right (not_not.mpr h)

variable {M : MarkedChart S} (x : C.P.Cover B.ring →+* ℂ) (τ : qbar →+* ℂ)
  (hq : τ.comp M.q = x.comp X.base)
include hq

theorem clear_at (j : J) : Clear S.C (X.centre j) M.q := by
  intro i hi h e
  have hu := ((X.clearOver j i hi h.symm).map x).ne_zero
  rw [map_sub, ← RingHom.comp_apply, ← RingHom.comp_apply, ← hq,
    RingHom.comp_apply, RingHom.comp_apply, e, sub_self] at hu
  exact hu rfl

/-- At a hole the root order is the given one, with a unit linear term.
All other vertices are ordinary and have zero line increment. -/
theorem route_fit (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y) :
    (X.route j shear).Fit M where
  clear i := X.clear_at x τ hq (j i)
  pitch i := by
    change Pitch S.C (X.centre (j i)) M.G M.e
    intro h
    rw [X.centre_eq_cusp _ h] at h
    exact M.pitch h
  zero i := by
    simp only [route]
    split <;> simp
  one i hi := by
    change X.centre (j i) ∈ S.C.holes at hi
    simp [route, hi]

/-- One family of markings for any ordered set of vertices, with
its restriction to the cusp fibre. -/
theorem seed_markings (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y) :
    ∃ γ : (X.route j shear).Markings M W, ∀ i y, (γ i).1 y ∈ (TateSeeds.fibre W).Rooted :=
  exists_seed_markings W _ (X.route_fit x τ hq j shear)

/-- Agreement includes vertices on different routes with different label sets. -/
theorem same_vertex {Y' : Type} {l' : ℕ}
    {j : Fin (l + 1) → J} {j' : Fin (l' + 1) → J}
    (shear : Fin (l + 1) → Equiv.Perm Y) (shear' : Fin (l' + 1) → Equiv.Perm Y')
    {i : Fin (l + 1)} {i' : Fin (l' + 1)} (h : j i = j' i') :
    ((X.route_fit x τ hq j shear).markings W i).1 =
      ((X.route_fit x τ hq j' shear').markings W i').1 := by
  apply Route.Fit.markings_eq <;> simp [route, h]

end SectionConjecture.LogBound.TraceCharts.OverSpread
