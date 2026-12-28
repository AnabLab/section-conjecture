import SectionConjecture.LogBound.MarkedCharts.SeedFamily
import SectionConjecture.LogBound.TraceCharts.BlockRooms

/-!
# Rooms and marked charts of any moving seed on the translated line

Trmark 189–216. `TraceCharts/BlockRooms.lean` and `TraceCharts/BlockLevel.lean` build the
rooms, sheets and marked charts of the descended line for the Legendre frames. They compute
the root order at the cusp from the one frame group in use. Here the same objects are built
for the frames `F : SeedFrames R.cage.W` of an arbitrary seed, of any rank. The root order `e`
is an argument, together with the divisibility `card (GL F.I (ZMod (2 ^ b))) ∣ e`. For a
family of seeds, `e` is the common order `SeedFamily.order`. Every occurrence then uses one
order at the cusp (trmark 202–203, 214–215).

* `seedOrder e j` is `e` at a vertex at the cusp and `1` elsewhere. `seedPitch` is the pitch
  condition from the divisibility.
* `seedRoom` is one room per seed, level and named vertex, chosen before any point.
  `seedSheet` is its sheet over the translated cover.
* `seedMarked` is the marked chart of the seed at level `b` over its bottom level `b₀`, with
  root order `e`. Its group is `GL F.I (ZMod (2 ^ b))` and its level is `F.level b`
  (`seedMarked_G`, `seedMarked_F`). At a lift of the origin it is the route chart `levelAt`
  with the order `e` (`seedMarked_atLift`).
* `familyRoom` and `familyMarked` are the same objects at an occurrence of a `SeedFamily`,
  at the common order.

For the Legendre frames with the order of their own group, all of these are the existing
objects by definition (`order_eq_seedOrder`, `room_eq_seedRoom`, `sheet_eq_seedSheet`,
`marked_eq_seedMarked`). The consumers can therefore move to these without changing any
statement in the Legendre case.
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

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)

open Classical in
/-- The root order at a named vertex: the given order `e` at the cusp, `1` elsewhere. -/
def seedOrder (e : ℕ+) (j : J) : ℕ+ :=
  if R.M.centre j = R.M.cusp then e else 1

variable (F : SeedFrames R.cage.W)

/-- The level of the seed, regarded as a torsor over the descended line. -/
abbrev seedLevel (b : ℕ) : Torsor R.M.line.B (GL F.I (ZMod (2 ^ b))) := F.level b

variable {F} {b : ℕ} {e : ℕ+} (he : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e.val)

include he in
theorem seedPitch (j : J) :
    Pitch R.M.line (R.M.centre j) (GL F.I (ZMod (2 ^ b))) (R.seedOrder e j) := by
  intro h
  have hc : R.M.centre j = R.M.cusp := (R.spread (R.seedLevel F b)).centre_eq_cusp _ h
  simpa [seedOrder, hc] using he

include he in
/-- One room for this seed, level and named vertex. Neither the room nor its root order
depends on a chosen centre or on a bottom frame level. -/
def seedRoom (j : J) :
    Room (C := R.M.line) (R.M.centre j) (R.seedLevel F b) (R.seedOrder e j) := by
  have := rootLaw
  exact (full_room_exists (C := R.M.line) (c := R.M.centre j)
    (R.seedLevel F b) (R.seedPitch he j)).choose

theorem seedRoom_full (j : J) : FullRoom (R.seedRoom he j) := by
  have := rootLaw
  exact (full_room_exists (C := R.M.line) (c := R.M.centre j)
    (R.seedLevel F b) (R.seedPitch he j)).choose_spec

variable (F) in
include F in
theorem seedClear (b : ℕ) (j : J) : SheetAlgebras.ClearOver R.M.line (R.M.centre j) R.coverBase :=
  (R.spread (R.seedLevel F b)).clearOver j

/-- The component indexed by this seed, level and named vertex in the finite étale cover. -/
abbrev seedSheet (j : J) := SheetAlgebras.Sheet (R.seedRoom he j) (R.seedClear F b j)

variable {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b)

local notation "S₀" => R.M.D.bottom R.M.line R.M.cusp (R.seedLevel F b₀)

/-- The marked chart of the seed at level `b` over its bottom level `b₀`, at an algebraic
centre, with root order `e`. The frames are those of the seed at both levels. -/
def seedMarked (u : R.M.D.R →+* qbar) : MarkedChart S₀ :=
  letI : ConnectedSpace (PrimeSpectrum (S₀).C.B) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum R.cage.W.A))
  (markedChart S₀ F.integral.onAnchorZ h₀ hb (F.frames b₀)
    (F.level b) (F.frames b) u (by
      intro i hi hn
      have h := ((R.M.line.sep R.M.cusp R.cusp_mem i hi hn).map u).ne_zero
      exact sub_ne_zero.mp ((map_sub u R.M.cusp i) ▸ h))).withOrder e he

variable (u : R.M.D.R →+* qbar)

/-- The group of the chart is the frame group of the seed at level `b`. -/
theorem seedMarked_G : (R.seedMarked he h₀ hb u).G = GL F.I (ZMod (2 ^ b)) := rfl

theorem seedMarked_F : (R.seedMarked he h₀ hb u).F ≍ F.level b := HEq.rfl

theorem seedMarked_e : (R.seedMarked he h₀ hb u).e = e := rfl

/-- At every vertex the root order of the chart is `seedOrder e`. -/
theorem seedMarked_rootOrder (j : J) :
    (R.spread (R.seedLevel F b₀)).rootOrder (R.seedMarked he h₀ hb u) j = R.seedOrder e j :=
  rfl

/-- At a lift of the origin the chart is the route chart at this level, with order `e`. -/
theorem seedMarked_atLift (χ : k →+* qbar) (x : Sol C.P.zeroPoint (C.P.Cover B.ring)) :
    R.seedMarked he h₀ hb ((R.spread (R.seedLevel F b₀)).atLift χ x) =
      ((R.spread (R.seedLevel F b₀)).levelAt χ x R.cusp_mem (F.level b)
        (F.reduces h₀ hb)).withOrder e he := rfl

section Legendre

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c} {f : Pass R.cage.W (chart c).U}
  (Fl : BlockFrames R.cage a f)

omit [IsAlgClosed k] [IsDomain T] in
theorem order_eq_seedOrder (b : ℕ) (j : J) :
    R.order b j = R.seedOrder ⟨Nat.card (GL (Ix × Ix) (ZMod (2 ^ b))), Nat.card_pos⟩ j := rfl

theorem room_eq_seedRoom (b : ℕ) (j : J) :
    R.room Fl b j = R.seedRoom (F := Fl.toSeedFrames) (b := b)
      (e := ⟨Nat.card (GL (Ix × Ix) (ZMod (2 ^ b))), Nat.card_pos⟩) dvd_rfl j := rfl

theorem sheet_eq_seedSheet (b : ℕ) (j : J) :
    R.sheet Fl b j = R.seedSheet (F := Fl.toSeedFrames) (b := b)
      (e := ⟨Nat.card (GL (Ix × Ix) (ZMod (2 ^ b))), Nat.card_pos⟩) dvd_rfl j := rfl

theorem marked_eq_seedMarked {b₀ b : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (u : R.M.D.R →+* qbar) :
    R.marked Fl h₀ hb u = R.seedMarked (F := Fl.toSeedFrames)
      (e := ⟨Nat.card (GL (Ix × Ix) (ZMod (2 ^ b))), Nat.card_pos⟩) dvd_rfl h₀ hb u := rfl

end Legendre

section Family

variable {Λ : Type} [Fintype Λ] (Sd : SeedFamily R.cage.W Λ) (levels : Λ → ℕ)

/-- The room of an occurrence at its level and a named vertex, at the common order. -/
def familyRoom (i : Λ) (j : J) :
    Room (C := R.M.line) (R.M.centre j) (R.seedLevel (Sd.occ i) (levels i))
      (R.seedOrder (Sd.order levels) j) :=
  R.seedRoom (Sd.dvd_order levels i) j

/-- The marked chart of an occurrence at its level, at the common order. -/
def familyMarked {b₀ : ℕ} (h₀ : 1 ≤ b₀) (i : Λ) (hb : b₀ ≤ levels i)
    (u : R.M.D.R →+* qbar) :
    MarkedChart (R.M.D.bottom R.M.line R.M.cusp (R.seedLevel (Sd.occ i) b₀)) :=
  R.seedMarked (Sd.dvd_order levels i) h₀ hb u

theorem familyMarked_e {b₀ : ℕ} (h₀ : 1 ≤ b₀) (i : Λ) (hb : b₀ ≤ levels i)
    (u : R.M.D.R →+* qbar) :
    (R.familyMarked Sd levels h₀ i hb u).e = Sd.order levels := rfl

end Family

end BlockModel
end SectionConjecture.LogBound.TraceCharts
