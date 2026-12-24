import SectionConjecture.LogBound.MovingGates.Route

/-!
# Marked charts at the other vertices of a path

The vertices of a path on the fixed covering (`trmark.tex` §20.2 "Choice of paths") are regular
functions on the chart, and all of them are used with the same centre, the same level and the
same frames (`trmark.tex` l.288–304: "every vertex common to adjacent steps is used with the
same frame"). The bounds (20.1) hold at every vertex, with the root order of that vertex
(`1` at an ordinary vertex, `e` at the cusp).

* `Bottom.withVertex S c`: the bottom data with the vertex `c`;
* `MarkedChart.atVertex`: the marked chart at another vertex: same centre, level, torsor and
  frames, with the root order of the new vertex;
* `Coords.withVertex`: the same coordinates.

The torsor, the frames and the mixed variables don't change (`atVertex_F`, `withVertex_Var`,
`baseSeries_withVertex`), so the markings at all the vertices of a path are ring maps from the
same ring to the same Puiseux series.
-/

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison
open MarkedCharts

/-- The bottom data with the vertex `c`. -/
def _root_.SectionConjecture.LogBound.MarkedCharts.Bottom.withVertex (S : Bottom) (c : S.A) :
    Bottom :=
  { S with c := c }

variable {S : Bottom}

/-- The coordinates of the chart, for the bottom data with another vertex. -/
def _root_.SectionConjecture.LogBound.MarkedCharts.Coords.withVertex (U : Coords S) (c : S.A) :
    Coords (S.withVertex c) :=
  ⟨U.g, U.u, U.etale⟩

/-- The marked chart at another vertex `c` of the same path: the same centre, level, torsor and
frames, with the root order `e` at `c`. -/
def _root_.SectionConjecture.LogBound.MarkedCharts.MarkedChart.atVertex (M : MarkedChart S)
    (c : S.A) (clear : Clear S.C c M.q) (e : ℕ+) (pitch : Pitch S.C c M.G e) :
    MarkedChart (S.withVertex c) where
  q := M.q
  clear := clear
  G := M.G
  F := M.F
  reduces := M.reduces
  e := e
  pitch := pitch
  frame := M.frame

variable (M : MarkedChart S) (U : Coords S) (c : S.A) (clear : Clear S.C c M.q) (e : ℕ+)
  (pitch : Pitch S.C c M.G e)

theorem atVertex_F : (M.atVertex c clear e pitch).F = M.F := rfl

theorem atVertex_q : (M.atVertex c clear e pitch).q = M.q := rfl

theorem withVertex_Var : (U.withVertex c).Var = U.Var := rfl

theorem baseSeries_withVertex : (U.withVertex c).baseSeries M.q = U.baseSeries M.q := rfl

theorem zRoot_withVertex : (U.withVertex c).zRoot = U.zRoot := rfl

/-- A mixed marking of the chart at the vertex `c`: a formal sheet of the same level over the
same centre, sending the line coordinate to `c + (z_c)^e`, with `z_c` the root of the line
increment at `c`. -/
theorem isMixed_atVertex_iff (χ : M.F.A →+* Puiseux U.Var qbar) :
    (M.atVertex c clear e pitch).IsMixed (U.withVertex c) χ ↔
      (∀ x : S.A, χ (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x)) = U.baseSeries M.q x) ∧
        χ (algebraMap S.C.B M.F.A S.C.w) = U.baseSeries M.q c + U.zRoot ^ (e : ℕ) :=
  ⟨fun h => ⟨h.base, h.line⟩, fun h => ⟨h.1, h.2⟩⟩

end

end SectionConjecture.LogBound.MovingGates
