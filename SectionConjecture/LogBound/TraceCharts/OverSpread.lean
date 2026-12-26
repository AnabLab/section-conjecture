import SectionConjecture.LogBound.TraceCharts.SheetAlgebras
import SectionConjecture.LogBound.TorusCharts.MarkedVertices
import SectionConjecture.LogBound.MarkedCharts.Coords

/-!
# The bottom data of a marked chart over the translated cover

Part of (I4a) in #2120 (trmark 93–119 and 189–209). The marked charts of `MarkedCharts` live on
a smooth `ℚ`-algebra `S.A`, a chart of `U′` times the line of `σ`. The cover of the window lives
on the translated cover `E = C.P.Cover B.ring` of the spread `B.ring` of `U′`, over an
algebraically closed field. `OverSpread S U C` links the two at `σ = 0`:
* `toSpread : S.A →+* B.ring` is the restriction to `σ = 0`: it kills the coordinate `σ = U.u 0`;
* each vertex `j` of the paths has a centre `centre j` on the chart, which restricts to the vertex
  position `C.w j` on the spread;
* only the cusp of `S` can be a hole at a vertex;
* every other hole is among the punctures that the vertex avoids on the cover.

From this:
* `base`: the `(U′, σ = 0)` coordinates on the translated cover;
* `clearOver`: every vertex stays apart from the other holes over the translated cover
  (by `OnCover.puncture`). So the rooms of a marked chart over `S` have central maps and sheet
  algebras over `E` (`SheetAlgebras.central`, `SheetAlgebras.Sheet`);
* `rootOrder`, `nonempty_room`: the room at each vertex, with the root order `M.e` at the cusp
  and `1` elsewhere.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts SheetAlgebras

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R}

/-- **The bottom data of a marked chart over the translated cover**, at `σ = 0`. The chart `S.A`
restricts to the spread `B.ring` at `σ = 0` (`toSpread`, `sigma`). Each vertex `j` of the paths
has a centre on the chart that restricts to its position `C.w j` (`centre_eq`). A vertex is
either the cusp of `S` or not a hole (`vertex`), and it avoids the other holes, which are among
its punctures on the cover (`avoid`). -/
structure OverSpread (S : Bottom) (W : Coords S) (C : D.OnCover s z σ) where
  /-- The restriction of the chart to `σ = 0`, as functions on the spread. -/
  toSpread : S.A →+* B.ring
  sigma : toSpread (W.u 0) = 0
  /-- The centre of each vertex, a function on the chart. -/
  centre : J → S.A
  centre_eq : ∀ j, toSpread (centre j) = C.w j
  vertex : ∀ j, centre j = S.c ∨ centre j ∉ S.C.holes
  avoid : ∀ j, ∀ i ∈ S.C.holes, i ≠ centre j → ∃ h, D.puncture h = (j, toSpread i)

namespace OverSpread

variable {S : Bottom} {W : Coords S} {C : D.OnCover s z σ} (X : OverSpread S W C)

/-- The `(U′, σ = 0)` coordinates on the translated cover. -/
def base : S.A →+* C.P.Cover B.ring :=
  (C.P.fromSpread B.ring).comp X.toSpread

theorem base_sigma : X.base (W.u 0) = 0 := by
  simp [base, X.sigma]

theorem base_centre (j : J) : X.base (X.centre j) = C.P.fromSpread B.ring (C.w j) := by
  simp [base, X.centre_eq]

/-- Over the translated cover, each vertex stays apart from the other holes. -/
theorem clearOver (j : J) : ClearOver S.C (X.centre j) X.base := by
  intro i hi ne
  obtain ⟨h, hh⟩ := X.avoid j i hi ne
  have hu := C.puncture h
  rw [hh] at hu
  simpa [base, X.centre_eq] using hu

variable (M : MarkedChart S)

open Classical in
/-- The root order at a vertex: that of the chart at the cusp, `1` elsewhere. -/
def rootOrder (j : J) : ℕ+ :=
  if X.centre j = S.c then M.e else 1

/-- The level of the chart has a room at every vertex, with its root order. -/
theorem nonempty_room (j : J) :
    Nonempty (Room (C := S.C) (X.centre j) M.F (X.rootOrder M j)) := by
  classical
  unfold rootOrder
  split_ifs with hc
  · rw [hc]
    exact nonempty_room_cusp M
  · exact nonempty_room_ordinary M ((X.vertex j).resolve_left hc) 1

end OverSpread

end

end SectionConjecture.LogBound.TraceCharts
