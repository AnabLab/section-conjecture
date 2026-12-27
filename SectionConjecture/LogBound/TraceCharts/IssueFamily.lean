import SectionConjecture.LogBound.TraceCharts.BlockIssue
import SectionConjecture.LogBound.TraceCharts.TensorOrders
import SectionConjecture.LogBound.TraceCharts.IssuedSheets

/-!
# The full marking orders at the trace length

Trmark 189–209 and trchoice 348–425. At the original frame count use
all named vertices of all level copies, including repeated factors.
The two lists have the same window at each raw position.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith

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

open JointPlan.Centres OperandLetters SpreadSheets

local notation "N₁" => C.P.Cover B.ring
local notation "φ" => C.P.fromSpread B.ring

variable {h d : ℕ} {Alt : Type} [Fintype J]
  {Λ₀ : Request h d → Alt → Type} [∀ ν y, Fintype (Λ₀ ν y)]
  (paths : ∀ ν y, Λ₀ ν y → Pass R.cage.W (chart c).U)
  (frames : ∀ ν y i, BlockFrames R.cage a (paths ν y i))
  (levels : ∀ ν y, Λ₀ ν y → ℕ) (five : Request h d → Alt → Five)

/-- Issue the very room algebras used in the trace construction. -/
def issueFamily : SpreadSheets.Family φ h d Alt where
  Λ := Λ₀
  J _ _ := J
  factor ν y := R.issuedFactor (paths ν y) (frames ν y) (levels ν y)
  five := five

variable (ξ : C.P.Cover B.ring →+* ℂ) [Fintype Alt] (ν : Request h d) (y : Alt)
  [DecidableEq (Λ₀ ν y)] [DecidableEq J]
  (exts : ∀ l j, (R.issuedFactor (paths ν y) (frames ν y) (levels ν y) l j).Extends k)
  [IsDomain B.ring] [Nontrivial (C.P.Cover B.ring)]
  [Module.Free (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover B.ring)]
  (Z : LiftPairing (S := Localization.Away C.P.d) (C.P.Cover B.ring) k)
  (delay : ℕ → ℕ) {κ : ℝ} (hk : 1 < κ) (i w : ℕ)

attribute [local instance] fibreFintype LiftPairing.fibreNonempty domain

local notation "tbl" => R.issueFamily paths frames levels five
local notation "cnt" => R.sheetCount (paths ν y) (frames ν y) (levels ν y) w
local notation "Towers" => (⨂[N₁] t : Λ₀ ν y × J,
  R.sheet (frames ν y (Prod.fst t)) (levels ν y (Prod.fst t)) (Prod.snd t))

variable {z' : Localization.Away C.P.d →+* k} (base : Z.Γ i ≃ Sol z' (C.P.Cover B.ring))

/-- The common lifts or the paired arc lifts at the ordered sheet indices. -/
def issueOrder : MarkingOrder (Z.Γ i) (fun x : Sol z' N₁ => Sol x.toRingHom Towers) :=
  (tbl).tensorOrder ξ ν y exts Z delay hk i base

/-- Use the exact length on which the analytic cover is defined. -/
def issueWindows : Fin cnt ≃
    Fin (R.issueOrder paths frames levels five ξ ν y exts Z delay hk i base).marks × Fin w :=
  (tbl).tensorWindows ξ ν y exts Z delay hk i base w
    (R.issued_length (paths ν y) (frames ν y) (levels ν y) ξ w).symm

omit [DecidableEq (Λ₀ ν y)] [DecidableEq J] in
/-- For the program take the arc as the paired lift and the internal side
as the common lift. The comparison of the window projections is literal. -/
theorem issueWindows_same (j : Fin cnt) :
    (R.issueWindows paths frames levels five ξ ν y exts Z delay hk i w (Z.pair i) j).2 =
    (R.issueWindows paths frames levels five ξ ν y exts Z delay hk i w (Equiv.refl _) j).2 :=
  rfl

variable (lifts : ℕ+) (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d)
  (C.P.Cover B.ring)) (m : ℕ)

local notation "issued" => TorusLevels.PreparedPlan.FramesAt.table
  (SpreadFrames.generic (SpreadSheets.Family.spread tbl ξ)) lifts

omit [DecidableEq (Λ₀ ν y)] [DecidableEq J]
  [Module.Free (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover B.ring)] in
include hlifts in
/-- The exact raw length, without padding the alternative with extra rows. -/
theorem issueSize :
    (((issued).terms delay hk).marks m ν y : ℕ) * w = cnt := by
  rw [SpreadFrames.generic_table]
  change (lifts : ℕ) * (∏ t : Λ₀ ν y × J,
    Module.finrank (Base φ) (R.issuedFactor (paths ν y) (frames ν y) (levels ν y) t.1 t.2).issued) *
      w = cnt
  rw [hlifts]
  exact R.issued_length (paths ν y) (frames ν y) (levels ν y) ξ w

end BlockModel
end SectionConjecture.LogBound.TraceCharts
