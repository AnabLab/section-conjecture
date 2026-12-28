import SectionConjecture.LogBound.TraceCharts.SeedGraph
import SectionConjecture.LogBound.TraceCharts.SpreadSheets
import SectionConjecture.LogBound.TraceCharts.SheetExtension

/-!
# The issued factor at a seed and vertex

Trmark 189–209. Issue over the integral spread with the very room
used by the trace graph. All its functions have the same readings
after extension to the translated cover.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts Polynomial
open scoped TensorProduct

/-- Extension of any issued factor preserves all evaluations in the room. -/
theorem SpreadSheet.extends_field {B E : Type} [CommRing B] [CommRing E]
    {φ : B →+* E} (r : SpreadSheet φ) (K : Type) [Field K] : r.Extends K :=
  SheetAlgebras.extend_sheet r.room (SpreadSheets.clear r.sep) r.sep
    (SpreadSheets.toCover φ) r.base

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)

namespace AtOrder

variable (e : ℕ+) (he : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e.val)

/-- Issue exactly one factor for the named vertex on its seed's line. -/
def spreadSheet (v : Σ t, J t) : SpreadSheet (C.P.fromSpread B.ring) where
  A := (a.line v.1).M.D.R
  C := (a.line v.1).M.line
  c := (a.line v.1).M.centre v.2
  G := GL (F v.1).I (ZMod (2 ^ levels v.1))
  F := (a.line v.1).seedLevel (F v.1) (levels v.1)
  e := (a.line v.1).seedOrder e v.2
  room := room a F levels e he v
  b := (a.line v.1).M.D.toSpread
  sep := a.clear F levels v

omit [Fintype S] in
theorem spreadSheet_actual (v : Σ t, J t) :
    (spreadSheet a F levels e he v).actual = sheet a F levels e he v := rfl

omit [Fintype S] in
theorem spreadSheet_room (v : Σ t, J t) :
    (spreadSheet a F levels e he v).room = room a F levels e he v := rfl

end AtOrder

/-- The issued factor at the order of the selected levels. -/
def spreadSheet (v : Σ t, J t) : SpreadSheet (C.P.fromSpread B.ring) :=
  AtOrder.spreadSheet a F levels ((a.family F).order levels) ((a.family F).dvd_order levels) v

theorem spreadSheet_actual (v : Σ t, J t) :
    (a.spreadSheet F levels v).actual = a.sheet F levels v := rfl

theorem spreadSheet_room (v : Σ t, J t) :
    (a.spreadSheet F levels v).room = a.room F levels v := rfl

end SeedLines
end SectionConjecture.LogBound.TraceCharts
