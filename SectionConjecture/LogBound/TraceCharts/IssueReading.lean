import SectionConjecture.LogBound.TraceCharts.IssueFamily
import SectionConjecture.LogBound.TraceCharts.OrderedSheets
import SectionConjecture.LogBound.TraceCharts.SampledGate

/-!
# Reading all named vertices in the original order

Trmark 189–209 and trchoice 348–425. At a raw slot the tensor
marking followed by scalar extension reads exactly the sheet
used at each vertex of the moving gate.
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

variable {h d : ℕ} {Alt : Type} [Fintype J]
  {Λ₀ : Request h d → Alt → Type} [∀ ν y, Fintype (Λ₀ ν y)]
  (paths : ∀ ν y, Λ₀ ν y → Pass R.cage.W (chart c).U)
  (frames : ∀ ν y i, BlockFrames R.cage a (paths ν y i))
  (levels : ∀ ν y, Λ₀ ν y → ℕ) (five : Request h d → Alt → Five)

variable (ξ : C.P.Cover B.ring →+* ℂ) [Fintype Alt] (ν : Request h d) (y : Alt)
  [d₁ : DecidableEq (Λ₀ ν y)] [d₂ : DecidableEq J]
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

variable {z' : Localization.Away C.P.d →+* k} (base : Z.Γ i ≃ Sol z' (C.P.Cover B.ring))

omit [DecidableEq (Λ₀ ν y)] [DecidableEq J] in
/-- The raw window index does not depend on the label or on the geometric pairing. -/
theorem issueWindows_mod (j : Fin cnt) :
    (R.issueWindows paths frames levels five ξ ν y exts Z delay hk i w base j).2.val =
      j.val % w := rfl

variable (lifts : ℕ+) (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d)
  (C.P.Cover B.ring)) (m : ℕ)

local notation "issued" => TorusLevels.PreparedPlan.FramesAt.table
  (SpreadFrames.generic (SpreadSheets.Family.spread tbl ξ)) lifts

local notation "r" => R.issueOrder paths frames levels five ξ ν y exts Z delay hk i base

omit [DecidableEq (Λ₀ ν y)] [DecidableEq J] in
/-- Pass from the tensor sheet and window of the trace to the very tuple
of sheets read at issue, including all unused copies. -/
theorem issueReading (hs : (((issued).terms delay hk).marks m ν y : ℕ) * w = cnt)
    (a₀ : Fin ((((issued).terms delay hk).marks m ν y : ℕ) * w)) :
    let z₀ := R.issueWindows paths frames levels five ξ ν y exts Z delay hk i w base (finCongr hs a₀)
    let pt := (r).marked z₀.1
    (tbl).atIssue ξ Z delay hk i ν y exts ((tbl).spread ξ) rfl lifts hlifts
      (fun x => (base x).toRingHom) m w a₀ =
      (⟨(r).lift z₀.1, (tbl).factors ν y pt.1.toRingHom pt.2⟩, z₀.2) := by
  intro z₀ pt
  have h := (tbl).tensor_marked ξ ν y exts Z delay hk i base z₀.1
  exact congrArg (fun t => (Sigma.mk (β := fun x => (tbl).Tuples ν y (base x).toRingHom)
    ((r).lift z₀.1) t, z₀.2)) h.symm

local notation "N₁" => C.P.Cover B.ring
local notation "Towers" => (⨂[N₁] t : Λ₀ ν y × J,
  R.sheet (frames ν y (Prod.fst t)) (levels ν y (Prod.fst t)) (Prod.snd t))

omit [IsDomain B.ring] [Nontrivial (C.P.Cover B.ring)] [Fintype Alt]
  [Module.Free (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover B.ring)] in
/-- Restrict the scalar extension of a joint point to one of its factors. -/
theorem issueFactor_map (x : N₁ →+* k) (u : Sol x Towers)
    (χ : k →+* qbar) (l : Λ₀ ν y) (j : J) :
    (R.sampledSheet (paths ν y) (frames ν y) (levels ν y)
      (χ.comp u.toRingHom) l j).toRingHom =
        χ.comp ((tbl).factors ν y x u l j).toRingHom := by
  have h₁ : d₁ = (inferInstance : DecidableEq ((tbl).Λ ν y)) := Subsingleton.elim _ _
  have h₂ : d₂ = (inferInstance : DecidableEq ((tbl).J ν y)) := Subsingleton.elim _ _
  rw [h₁, h₂]
  rfl

/-- Scalar extension of the issued slot reads exactly the factor used by
the formal moving gate at every named vertex and level. -/
theorem issueSheet (hs : (((issued).terms delay hk).marks m ν y : ℕ) * w = cnt)
    (a₀ : Fin ((((issued).terms delay hk).marks m ν y : ℕ) * w))
    (χ : k →+* qbar) (l : Λ₀ ν y) (j : J) :
    let z₀ := R.issueWindows paths frames levels five ξ ν y exts Z delay hk i w base (finCongr hs a₀)
    let pos := (tbl).atIssue ξ Z delay hk i ν y exts ((tbl).spread ξ) rfl lifts hlifts
      (fun x => (base x).toRingHom) m w a₀
    (R.sampledSheet (paths ν y) (frames ν y) (levels ν y)
      (orderedSheet z' χ r z₀.1) l j).toRingHom = χ.comp (pos.1.2 l j).toRingHom := by
  intro z₀ pos
  have h := R.issueReading paths frames levels five ξ ν y exts Z delay hk i w base
    lifts hlifts m hs a₀
  dsimp only [pos]
  rw [h]
  exact R.issueFactor_map paths frames levels five ν y _ ((r).marked z₀.1).2 χ l j

end BlockModel
end SectionConjecture.LogBound.TraceCharts
