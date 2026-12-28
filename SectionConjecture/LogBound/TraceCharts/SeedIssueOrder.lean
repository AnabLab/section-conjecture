import SectionConjecture.LogBound.TraceCharts.SeedIssue
import SectionConjecture.LogBound.TraceCharts.SeedPositions
import SectionConjecture.LogBound.TraceCharts.OrderedSheets

/-!
# The raw H positions in the per-seed trace graph

Trmark 189–219 and trmean 217–250. Each seed retains its own rooms.
The trace samples a joint point and the receiver samples its projections,
using the same marking and the same final window.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.SeedLines

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts Polynomial
open JointPlan.Centres OperandLetters SpreadSheets

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}


variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)

local notation "N₁" => C.P.Cover B.ring
local notation "φ" => C.P.fromSpread B.ring

variable {h d : ℕ} {Alt : Type} [Fintype S] [∀ t, Fintype (J t)]
  (F : ∀ (_ : Request h d) (_ : Alt) t, SeedFrames (a.line t).cage.W)
  (levels : Request h d → Alt → S → ℕ) (five : Request h d → Alt → Five)

/-- The family sees the actual rooms on the translated spread. -/
def issueFactors : SeedFactors φ h d Alt J where
  sheet ν y := a.spreadSheet (F ν y) (levels ν y)
  five := five

variable (ξ : C.P.Cover B.ring →+* ℂ) [Fintype Alt] (ν : Request h d) (y : Alt)
  [IsDomain B.ring] [Nontrivial (C.P.Cover B.ring)]
  [Module.Free (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover B.ring)]
  (Z : LiftPairing (S := Localization.Away C.P.d) (C.P.Cover B.ring) k)
  (delay : ℕ → ℕ) {κ : ℝ} (hk : 1 < κ) (i w : ℕ)

attribute [local instance] fibreFintype LiftPairing.fibreNonempty SpreadSheets.domain

local notation "tbl" => a.issueFactors F levels five
local notation "exts" => (fun v => SpreadSheet.extends_field (SeedFactors.sheet tbl ν y v) k)
local notation "cnt" => a.sheetCount (F ν y) (levels ν y) w

variable (lifts : ℕ+) (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d)
  (C.P.Cover B.ring)) (m : ℕ)

local notation "issued" => TorusLevels.PreparedPlan.FramesAt.table
  (SpreadFrames.generic (SpreadSheets.Family.spread (SeedFactors.family tbl) ξ)) lifts

include Z i hlifts in
/-- The issued count is exactly the number of rows of the trace graph. -/
theorem issueSize : (((issued).terms delay hk).marks m ν y : ℕ) * w = cnt := by
  have e := (tbl).issued_length ξ ν y exts Z delay hk i lifts hlifts m w
    (fun v => Module.finrank (a.room (F ν y) (levels ν y) v).D
      (a.room (F ν y) (levels ν y) v).E) (fun v x => a.sheet_card (F ν y) (levels ν y) v x)
  rw [finrank_cover C (ξ.comp (algebraMap (Localization.Away C.P.d) N₁))] at e
  exact e

variable [DecidableEq S] [∀ t, DecidableEq (J t)] {z' : Localization.Away C.P.d →+* k}
  (base : Z.Γ i ≃ Sol z' (C.P.Cover B.ring))
local notation "towers" => a.joint (F ν y) (levels ν y)
local notation "split" => a.fibre (F ν y) (levels ν y)

/-- One lift and one full set of vertex sheets per joint marking. -/
def issueOrder : MarkingOrder (Z.Γ i) (fun x : Sol z' N₁ => Sol x.toRingHom towers) :=
  (tbl).graphOrder ξ ν y exts Z delay hk i base split

local notation "ord" => a.issueOrder F levels five ξ ν y Z delay hk i base

/-- Number the joint points before the eventual choice of a lift pairing
by the receiver. This does not depend on the replica. -/
def issueWindows : Fin cnt ≃ Fin (ord).marks × Fin w :=
  let l : ℕ+ := ⟨Module.finrank (Localization.Away C.P.d) N₁,
    LiftPairing.degree_pos (E := N₁) (Z.common i)⟩
  (finCongr (a.issueSize F levels five ξ ν y Z delay hk i w l rfl 0).symm).trans
    ((tbl).graphWindows ξ ν y exts Z delay hk i base split l rfl 0 w)

/-- The last coordinate is the same on the two sides of the program. -/
theorem issueWindows_mod (j : Fin cnt) :
    (a.issueWindows F levels five ξ ν y Z delay hk i w base j).2.val = j.val % w := rfl

local notation "pos" => SeedFactors.positions tbl ξ ν y exts Z delay hk i base lifts hlifts m w

/-- The original position recovers the lift, window and all sheets on the actual
joint marking, including after scalar extension to the arithmetic sample. -/
theorem issueSheet (hs : (((issued).terms delay hk).marks m ν y : ℕ) * w = cnt)
    (a₀ : Fin ((((issued).terms delay hk).marks m ν y : ℕ) * w)) (χ : k →+* qbar) :
    let z₀ := a.issueWindows F levels five ξ ν y Z delay hk i w base (finCongr hs a₀)
    let f := (pos) a₀
    f.1.1 = (ord).lift z₀.1 ∧ f.2 = z₀.2 ∧ ∀ t j,
      (a.point (F ν y) (levels ν y) (orderedSheet z' χ ord z₀.1) ⟨t, j⟩).toRingHom =
        χ.comp (f.1.2 t j).toRingHom := by
  have h := (tbl).physical ξ ν y exts Z delay hk i base split lifts hlifts m w a₀
  exact ⟨h.1, h.2.1, fun t j => congrArg χ.comp (h.2.2 t j)⟩

end SectionConjecture.LogBound.TraceCharts.SeedLines
