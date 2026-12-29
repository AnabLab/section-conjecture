import SectionConjecture.LogBound.TraceCharts.RebaseRoute
import SectionConjecture.LogBound.TraceCharts.RebaseJoint

/-!
# The graph comparison at an entire family of frame levels

One change on the translated cover gives a change on the full
graph for the chosen levels. Every visit still sees its original
formal marking in the common coefficient field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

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
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring
variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

variable [Fintype Λ₀] [Fintype J]

/-- Precompose every row by the same graph comparison. Its
restriction to the cover changes by the prescribed automorphism. -/
theorem transport_levels (j : N₁ ≃+* N₁) (hb : j.toRingHom.comp R.coverBase = R.coverBase) :
    ∃ e : Towers ≃+* Towers,
      (∀ b, e (algebraMap N₁ Towers b) = algebraMap N₁ Towers (j b)) ∧
      ∀ u : Towers →+* qbar, (xb u).comp j.toRingHom = xb (u.comp e.toRingHom) ∧
        R.SameReadings paths frames levels u (u.comp e.toRingHom) := by
  obtain ⟨e, he, hr⟩ := R.joint_equiv allPaths allFrames allLevels Prod.snd j hb
  refine ⟨e, he, fun u => ?_⟩
  have h : (xb u).comp j.toRingHom = xb (u.comp e.toRingHom) :=
    RingHom.ext fun a => congrArg u (he a).symm
  refine ⟨h, ?_, fun i => ?_⟩
  · rw [← h, RingHom.comp_assoc, hb]
  · exact RingHom.ext fun a => congrArg u (hr i a).symm

end BlockModel
end SectionConjecture.LogBound.TraceCharts
