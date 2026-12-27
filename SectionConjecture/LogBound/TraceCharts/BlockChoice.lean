import SectionConjecture.LogBound.SeedEstimates.IssuedRoom
import SectionConjecture.LogBound.TraceCharts.BlockReadingRay

/-!
# Issue the very room read on the translated cover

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

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c} {f : Pass R.cage.W (chart c).U}
  (F : BlockFrames R.cage a f)
variable (b : ℕ) (j : J)

local notation "r" => R.room F b j

variable {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (χ : C.P.Cover B.ring →+* qbar)
  (δ : Sol χ (R.sheet F b j))

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "M₀" => R.marked F h₀ hb (χ.comp R.coverBase)
local notation "X₀" => R.spread (F.level b₀)
local notation "lift₀" => R.roomLift F b j h₀ hb χ δ

open SeedEstimates.ArchSlice
open scoped Classical

def roomChoice : RoomChoice M₀ U₀ (R.M.centre j) where
  clear := SheetAlgebras.clear_comp (R.clear_vertex F b j) χ
  order := R.order b j
  pitch := R.pitch F b j
  same hj := by
    have hc : R.M.centre j = R.M.cusp := (X₀).centre_eq_cusp j hj
    simp only [order, hc]
    rfl
  lift := R.roomLift F b j h₀ hb χ δ

local notation "Z" => R.roomChoice F b j h₀ hb χ δ

theorem roomChoice_sample :
    (Z).sample = R.sampledVertex F b j h₀ hb χ δ := rfl

theorem roomChoice_read {v : Option Nat.Primes} (ω : qbar →+* completedAt v)
    (τ : completedAt v →+* ℂ) (y : (r).E) :
    ((Z).lift.normalized ω).map
      (τ.comp (evalRingHom ω (0 : Unit → completedAt v))) y =
        τ (ω (δ (R.res F b j y))) := by
  exact (congrArg τ ((Z).lift.vertexPass_centre ω y).2).trans
    (congrArg (fun a => τ (ω a)) (R.roomLift_constant F b j h₀ hb χ δ y))

end BlockModel
end SectionConjecture.LogBound.TraceCharts
