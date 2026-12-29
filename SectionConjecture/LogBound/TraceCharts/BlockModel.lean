import SectionConjecture.LogBound.LegendreBlock.Descent
import SectionConjecture.LogBound.MarkedCharts.ChartHall

/-!
# One translated model for all Legendre blocks

Trmark 175–209. The domain neighbourhood and the lifts of the moving
coordinates have already been chosen. Keep the punctures, the vertices
and both readings of every coordinate on a single descended line.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

variable {A : Type} {Y : A → T}

/-- The descended line of the block, before choosing either frame level.
The central line is the one tested against the vertices in the spread. -/
structure BlockModel (C : D.OnCover s z σ) (p : B.ring[X] →+* T) (q : T →+* B.ring)
    (P : PuncturedLineData B.ring) (Q : PuncturedLineData T) (Y : A → T) where
  M : LineModel B.spreadChart p q Q 0 C.w
  cusp : M.cusp = 0
  y : A → M.D.R
  moving : ∀ i, M.D.incl (y i) = Y i
  holes : Holes M.line y
  fibre : Nonempty B.Fibre
  central : q '' (Q.holes : Set T) = P.holes
  listed : C.Listed P 0

namespace BlockModel

/-- Descend all the coordinates together, using the separated sections
to recover even the coordinates outside the original list of vertices. -/
theorem exists_model [Algebra.IsAlgebraic ℚ k] [Finite J] [Nontrivial T]
    (C : D.OnCover s z σ) (hB : Nonempty B.Fibre)
    (hp : p.Etale) (he : q.comp p = evalRingHom 0) (d : Holes Q Y)
    (hQ : q '' (Q.holes : Set T) = P.holes) (h : C.Listed P 0) :
    Nonempty (BlockModel C p q P Q Y) := by
  obtain ⟨M, _⟩ := exists_lineModel B.spreadChart_etale hp he Q 0 C.w
    ∅ Set.finite_empty ∅ Set.finite_empty
  obtain ⟨hc, y, hy, dy⟩ := Holes.on_model M d
  exact ⟨M, hc, y, hy, dy, hB, hQ, h⟩

variable (R : BlockModel C p q P Q Y)

theorem origin (i : A) : R.M.D.toSpread (R.y i) = q (Y i) := by
  rw [R.M.D.toSpread_eq, RingHom.comp_apply, R.moving]

include R in
theorem zero_mem : 0 ∈ Q.holes := by
  have h := R.holes.cusp
  change (0 : R.M.D.R) ∈ R.M.line.holes at h
  change (0 : T) ∈ (Q.holes : Set T)
  rw [← R.M.holes_eq]
  exact ⟨0, h, map_zero _⟩

theorem cusp_mem : R.M.cusp ∈ R.M.line.holes := R.M.cusp_mem R.zero_mem

/-- Fix all the vertices before the choice of level. -/
def spread {Γ : Type} [Group Γ] [Finite Γ] (F₀ : Torsor R.M.line.B Γ) :
    OverSpread (R.M.D.bottom R.M.line R.M.cusp F₀) (R.M.D.coords R.M.line R.M.cusp F₀) C :=
  modelOverSpread R.M R.fibre R.zero_mem R.central (by rw [map_zero]; exact R.listed) F₀

variable [IsAlgClosed k] [IsDomain T]

/-- Use the same neighbourhood for the hall and the coordinates. -/
def hall : Hall :=
  LineModel.hall R.M R.fibre
    (letI : Algebra k T :=
      (p.comp (Polynomial.C.comp (B.spreadChart.comp MvPolynomial.C))).toAlgebra
     isDomain_tensor_of_isAlgClosed (R := T))

/-- The punctured line of the descended model as a cage over the hall. -/
abbrev cage : Cage R.hall := R.M.line

end BlockModel
end SectionConjecture.LogBound.TraceCharts
