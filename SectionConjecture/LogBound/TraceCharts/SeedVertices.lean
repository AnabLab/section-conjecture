import SectionConjecture.LogBound.TraceCharts.SeedRooms
import SectionConjecture.LogBound.TraceCharts.FullVertex

/-!
# Formal vertices on an individual seed line

Trmark 189–219. Each sheet is lifted in the same room in which it was chosen.
At the cusp the lift uses the common order. At an ordinary vertex its rooted
coordinate is zero and the room has order one.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open VolumeComparison Puiseux MovingGates
open scoped Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace SeedLine

variable [IsAlgClosed k] [IsDomain T]
  {c₀ : T} (R : SeedLine C p q P Q c₀)
  {F : SeedFrames R.cage.W} {b : ℕ} {e : ℕ+} (he : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e.val)
  (j : J) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (χ : C.P.Cover B.ring →+* qbar)

local notation "r" => R.seedRoom he j
local notation "sepV" => R.seedClear F b j

/-- The restriction of functions from the room to the translated central sheet. -/
abbrev seedRes := SheetAlgebras.res r sepV

local notation "S₀" => R.M.D.bottom R.M.line R.M.cusp (F.level b₀)
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "X₀" => R.spread (F.level b₀)

/-- Put this same marked chart at the named vertex, retaining the level
and frames. Only the order of the root changes at an ordinary vertex. -/
def seedVertexChart : MarkedChart ((S₀).withVertex (R.M.centre j)) :=
  (R.seedMarked he h₀ hb (χ.comp R.coverBase)).atVertex (R.M.centre j)
    (SheetAlgebras.clear_comp sepV χ) (R.seedOrder e j) (R.seedPitch he j)

/-- The point of the room is the restriction of the chosen sheet on
the translated cover. -/
theorem seedSheet_over (δ : Sol χ (R.seedSheet he j)) :
    (r).Over (R.seedMarked he h₀ hb (χ.comp R.coverBase)).q (δ.toRingHom.comp (R.seedRes he j)) :=
  SheetAlgebras.over_res r sepV δ

/-- Lift through the chosen central sheet, using the very room that
defines the finite étale cover. -/
def seedRoomLift (δ : Sol χ (R.seedSheet he j)) :
    (R.seedVertexChart he j h₀ hb χ).RoomLift ((U₀).withVertex (R.M.centre j)) :=
  RoomEndpoint.liftThrough (R.seedVertexChart he j h₀ hb χ) ((U₀).withVertex (R.M.centre j))
    r (δ.toRingHom.comp (R.seedRes he j))
    (R.seedSheet_over he j h₀ hb χ δ)

theorem seedRoomLift_room (δ : Sol χ (R.seedSheet he j)) :
    (R.seedRoomLift he j h₀ hb χ δ).r = r := rfl

theorem seedRoomLift_constant (δ : Sol χ (R.seedSheet he j)) (x : (r).E) :
    MvPowerSeries.constantCoeff ((R.seedRoomLift he j h₀ hb χ δ).δ x) = δ (R.seedRes he j x) :=
  RoomEndpoint.constantCoeff_liftThrough (R.seedVertexChart he j h₀ hb χ)
    ((U₀).withVertex (R.M.centre j))
    r (δ.toRingHom.comp (R.seedRes he j))
    (R.seedSheet_over he j h₀ hb χ δ) x

variable (δ : Sol χ (R.seedSheet he j))

local notation "M₀" => R.seedMarked he h₀ hb (χ.comp R.coverBase)
local notation "lift₀" => R.seedRoomLift he j h₀ hb χ δ

open EndpointBase

/-- A formal marking of the original route from a sheet at the
translated centre. Only cusp vertices have a moving root. -/
def seedSampledVertex :
    {ψ : (M₀).F.A →+* Puiseux (U₀).Var qbar //
      IsVertex M₀ U₀ (R.M.centre j)
        (if R.M.centre j ∈ R.M.line.holes then Polynomial.X else 0) ψ} := by
  have ho : R.M.centre j ∈ R.M.line.holes → R.seedOrder e j = (M₀).e := by
    intro hj
    have hc : R.M.centre j = R.M.cusp := (X₀).centre_eq_cusp j hj
    simp only [seedOrder, hc]
    rfl
  exact ⟨EndpointBase.vertexMarking (M := R.seedVertexChart he j h₀ hb χ)
    (U := (U₀).withVertex (R.M.centre j)) lift₀,
    isVertex_vertexMarking M₀ U₀ (c := R.M.centre j) (e := R.seedOrder e j)
    (h := SheetAlgebras.clear_comp (R.seedClear F b j) χ) (p := R.seedPitch he j) lift₀ ho⟩

end SeedLine
end SectionConjecture.LogBound.TraceCharts
