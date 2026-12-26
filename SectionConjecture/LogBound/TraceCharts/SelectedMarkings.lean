import SectionConjecture.LogBound.TraceCharts.FittedRoutes
import SectionConjecture.LogBound.MovingGates.AllMarkings

/-!
# One choice of sheets for the whole diagram

The path indices may repeat, so use a single group element per
vertex to change the reference marking. Every visit to the cusp
then uses the same mixed marking in the same root variable.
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
  (X : OverSpread S W C) {M : MarkedChart S} {Y : Type} {l : ℕ}

/-- Use each chosen sheet wherever its vertex occurs. -/
def selected (g : J → M.G) (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y)
    (hr : (X.route j shear).Fit M) : (X.route j shear).Markings M W :=
  hr.allMarkings W (g ∘ j)

theorem selected_same (g : J → M.G) {Y' : Type} {l' : ℕ}
    {j : Fin (l + 1) → J} {j' : Fin (l' + 1) → J}
    {shear : Fin (l + 1) → Equiv.Perm Y} {shear' : Fin (l' + 1) → Equiv.Perm Y'}
    (hr : (X.route j shear).Fit M) (hr' : (X.route j' shear').Fit M)
    {i : Fin (l + 1)} {i' : Fin (l' + 1)} (h : j i = j' i') :
    (X.selected g j shear hr i).1 = (X.selected g j' shear' hr' i').1 := by
  have hc : (X.route j shear).centre i = (X.route j' shear').centre i' := congrArg X.centre h
  have ha : (X.route j shear).arc i = (X.route j' shear').arc i' :=
    congrArg (fun v => if X.centre v ∈ S.C.holes then (Polynomial.X : Polynomial qbar) else 0) h
  exact congrArg₂ (fun a γ => M.F.push a γ) (congrArg g h) (hr.markings_eq W hr' hc ha)

theorem selected_cusp (g : J → M.G)
    {j : Fin (l + 1) → J} {shear : Fin (l + 1) → Equiv.Perm Y}
    (hr : (X.route j shear).Fit M) (i : Fin (l + 1)) (hi : X.centre (j i) ∈ S.C.holes) :
    M.IsMixed W (X.selected g j shear hr i).1 := by
  classical
  apply (isVertex_iff_isMixed M W _).mp
  have h := (X.selected g j shear hr i).2
  have he : (X.route j shear).centre i = S.c := X.centre_eq_cusp _ hi
  have ha : (X.route j shear).arc i = Polynomial.X := by simp [route, hi]
  exact ⟨h.base, h.line.trans (congrArg₂ (vertexLine M W) he ha)⟩

theorem selected_rooted (g : J → M.G)
    {j : Fin (l + 1) → J} {shear : Fin (l + 1) → Equiv.Perm Y}
    (hr : (X.route j shear).Fit M) (i : Fin (l + 1)) (y : M.F.A) :
    (X.selected g j shear hr i).1 y ∈ (TateSeeds.fibre W).Rooted :=
  hr.rooted W _ i y

end SectionConjecture.LogBound.TraceCharts.OverSpread
