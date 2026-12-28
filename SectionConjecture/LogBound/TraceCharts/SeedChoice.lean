import SectionConjecture.LogBound.SeedEstimates.IssuedRoom
import SectionConjecture.LogBound.TraceCharts.SeedVertices

/-!
# The issued choice on a seed line

Trmark 190–218 and 397–425. The central sheet of the frame room
and the formal marking of the sampled vertex are read from one lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open VolumeComparison Puiseux Arith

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

variable [IsAlgClosed k] [IsDomain T] {c₀ : T} (R : SeedLine C p q P Q c₀)
  {F : SeedFrames R.cage.W} {b : ℕ} {e₀ : ℕ+}
  (he : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e₀.val) (j : J)

local notation "r" => R.seedRoom he j

variable {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (χ : C.P.Cover B.ring →+* qbar)
  (δ : Sol χ (R.seedSheet he j))

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "M₀" => R.seedMarked he h₀ hb (χ.comp R.coverBase)
local notation "X₀" => R.spread (F.level b₀)

open SeedEstimates.ArchSlice
open scoped Classical

/-- Keep the full central sheet of this seed at the prescribed root order. -/
def seedRoomChoice : RoomChoice M₀ U₀ (R.M.centre j) where
  clear := SheetAlgebras.clear_comp (R.seedClear F b j) χ
  order := R.seedOrder e₀ j
  pitch := R.seedPitch he j
  same hj := by
    have hc : R.M.centre j = R.M.cusp := (X₀).centre_eq_cusp j hj
    simp only [seedOrder, hc]
    rfl
  lift := R.seedRoomLift he j h₀ hb χ δ

local notation "Z" => R.seedRoomChoice he j h₀ hb χ δ

theorem seedRoomChoice_sample :
    (Z).sample = R.seedSampledVertex he j h₀ hb χ δ := rfl

theorem seedRoomChoice_read {v : Option Nat.Primes} (ω : qbar →+* completedAt v)
    (τ : completedAt v →+* ℂ) (y : (r).E) :
    ((Z).lift.normalized ω).map
      (τ.comp (evalRingHom ω (0 : Unit → completedAt v))) y =
        τ (ω (δ (R.seedRes he j y))) := by
  exact (congrArg τ ((Z).lift.vertexPass_centre ω y).2).trans
    (congrArg (fun a => τ (ω a)) (R.seedRoomLift_constant he j h₀ hb χ δ y))

end SeedLine
end SectionConjecture.LogBound.TraceCharts
