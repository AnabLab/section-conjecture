import SectionConjecture.LogBound.TraceCharts.BlockModel

/-!
# The line of one moving seed over the common spread

Trmark 153–209, M 4880–4888 and M 6262–6275. Each moving seed has its own relative punctured
line, with its own cusp, punctures and path vertices. The text joins only the bases of the
seeds, by an étale fibre product in the sampling parameter. So every seed gets a line model of
its own over the common spread. The translated cover of the path vertices is shared: the path
data of all seeds are imposed together, and each seed keeps only its own vertices, edges and
puncture pairs. Each seed's cover is the restriction of the joint one, with the same `P`,
`P.Cover` and `fromSpread`.

`SeedLine C p q P Q c₀` is the line of one seed. It is `BlockModel` without the Legendre
conditions: there are no `LegendreBlock.Holes`, no moving coordinates and no fixed cusp
value `0`. It keeps only what the frames, the rooms and the spread use:
* the descended line `M`, with its named cusp `c₀`, which is a hole;
* a point of the fibre of the centre;
* the holes on the spread;
* `Listed` for the seed's own vertices against its own holes.

`spread`, `hall`, `cage` and `coverBase` are the objects of `BlockModel` of the same names.
`BlockModel.toSeedLine` forgets the Legendre data, and these objects stay the same by
definition (`toSeedLine_spread`, `toSeedLine_hall`).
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

/-- The descended line of one seed, with its named cusp, before choosing any frame level.
Its vertices are listed against its own holes only. -/
structure SeedLine (C : D.OnCover s z σ) (p : B.ring[X] →+* T) (q : T →+* B.ring)
    (P : PuncturedLineData B.ring) (Q : PuncturedLineData T) (c₀ : T) where
  M : LineModel B.spreadChart p q Q c₀ C.w
  fibre : Nonempty B.Fibre
  hole : c₀ ∈ Q.holes
  central : q '' (Q.holes : Set T) = P.holes
  listed : C.Listed P (q c₀)

namespace SeedLine

variable {c₀ : T} (R : SeedLine C p q P Q c₀)

theorem cusp_mem : R.M.cusp ∈ R.M.line.holes := R.M.cusp_mem R.hole

/-- Fix all the vertices before the choice of level. -/
def spread {Γ : Type} [Group Γ] [Finite Γ] (F₀ : Torsor R.M.line.B Γ) :
    OverSpread (R.M.D.bottom R.M.line R.M.cusp F₀) (R.M.D.coords R.M.line R.M.cusp F₀) C :=
  modelOverSpread R.M R.fibre R.hole R.central R.listed F₀

/-- The central base on the translated cover, the same for every level. -/
def coverBase : R.M.D.R →+* C.P.Cover B.ring := (C.P.fromSpread B.ring).comp R.M.D.toSpread

variable [IsAlgClosed k] [IsDomain T]

/-- Use the same neighbourhood for the hall and the coordinates. -/
def hall : Hall :=
  LineModel.hall R.M R.fibre
    (letI : Algebra k T :=
      (p.comp (Polynomial.C.comp (B.spreadChart.comp MvPolynomial.C))).toAlgebra
     isDomain_tensor_of_isAlgClosed (R := T))

/-- The punctured line of the seed as a cage over its hall. -/
abbrev cage : Cage R.hall := R.M.line

end SeedLine

namespace BlockModel

variable {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)

/-- Forget the Legendre data of the common line of the Legendre blocks. -/
def toSeedLine : SeedLine C p q P Q 0 where
  M := R.M
  fibre := R.fibre
  hole := R.zero_mem
  central := R.central
  listed := by rw [map_zero]; exact R.listed

theorem toSeedLine_spread {Γ : Type} [Group Γ] [Finite Γ] (F₀ : Torsor R.M.line.B Γ) :
    R.toSeedLine.spread F₀ = R.spread F₀ := rfl

theorem toSeedLine_hall [IsAlgClosed k] [IsDomain T] : R.toSeedLine.hall = R.hall := rfl

end BlockModel
end SectionConjecture.LogBound.TraceCharts
