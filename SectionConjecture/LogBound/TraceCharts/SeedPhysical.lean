import SectionConjecture.LogBound.TraceCharts.SeedIssueOrder
import SectionConjecture.LogBound.TraceCharts.SeedIssuedList
import SectionConjecture.LogBound.TraceCharts.IssuedOrder

/-!
# Receiver positions in the joint marking cover

Trmark 189–219 and Proof-InternalSpecialization §1. A receiver may pair the
lifts afresh at a success. On either side the order used in the witness
is obtained from the issued one by reindexing along a round trip of
that pairing. The lift, window, restriction of the ticket and every
vertex in the receiver's full list are read at the original ordinal.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.SeedLines.AtOrder

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts Polynomial
open JointPlan.Centres OperandLetters SpreadSheets
open scoped Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)

local notation "N₁" => C.P.Cover B.ring

variable {h d : ℕ} {Alt : Type} [Fintype S] [∀ t, Fintype (J t)]
  (F : ∀ (_ : Request h d) (_ : Alt) t, SeedFrames (a.line t).cage.W)
  (levels : Request h d → Alt → S → ℕ)
  (e : Request h d → Alt → ℕ+)
  (he : ∀ ν y t, Nat.card (GL (F ν y t).I (ZMod (2 ^ levels ν y t))) ∣ (e ν y).val)
  (five : Request h d → Alt → Five)

variable (ξ : C.P.Cover B.ring →+* ℂ) [Fintype Alt] (ν : Request h d) (y : Alt)
  [IsDomain B.ring] [Nontrivial (C.P.Cover B.ring)]
  [Module.Free (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover B.ring)]
  (Z : LiftPairing (S := Localization.Away C.P.d) (C.P.Cover B.ring) k)
  (delay : ℕ → ℕ) {κ : ℝ} (hk : 1 < κ) (i w : ℕ)

attribute [local instance] fibreFintype LiftPairing.fibreNonempty SpreadSheets.domain

local notation "tbl" => issueFactors a F levels e he five
local notation "exts" => (fun v => SpreadSheet.extends_field (SeedFactors.sheet tbl ν y v) k)
local notation "cnt" => sheetCount a (F ν y) (levels ν y) (e ν y) (he ν y) w

variable (lifts : ℕ+) (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d)
  (C.P.Cover B.ring)) (m : ℕ)

local notation "issued" => TorusLevels.PreparedPlan.FramesAt.table
  (SpreadFrames.generic (SpreadSheets.Family.spread (SeedFactors.family tbl) ξ)) lifts

variable [DecidableEq S] [∀ t, DecidableEq (J t)] {z' : Localization.Away C.P.d →+* k}
  (base : Z.Γ i ≃ Sol z' (C.P.Cover B.ring))
local notation "towers" => joint a (F ν y) (levels ν y) (e ν y) (he ν y)
local notation "ord" => issueOrder a F levels e he five ξ ν y Z delay hk i base
local notation "pos" => SeedFactors.positions tbl ξ ν y exts Z delay hk i base lifts hlifts m w
variable (roundTrip : Sol z' (C.P.Cover B.ring) → Sol z' (C.P.Cover B.ring))
  (htrip : ∀ o, roundTrip o = o)

set_option maxHeartbeats 400000 in
/-- Use the actual receiver's round trip on the lift, retaining all named
sheets in the same order and the same window at the end. -/
def receiverOrder :
    Fin ((((issued).terms delay hk).marks m ν y : ℕ) * w) ≃
      (Σ o : Sol z' N₁, ∀ (t : S) (j : J t),
        Sol (R := N₁) (L := k) (roundTrip o).toRingHom
          (sheet a (F ν y) (levels ν y) (e ν y) (he ν y) ⟨t, j⟩)) × Fin w := by
  exact reindexSeeds (E := N₁) (k := k) (V := J) (Ω := Sol z' N₁)
    (fun t j => sheet a (F ν y) (levels ν y) (e ν y) (he ν y) ⟨t, j⟩)
    base (fun x : Sol z' N₁ => x.toRingHom) roundTrip htrip (pos)

local notation "rx" =>
  receiverOrder a F levels e he five ξ ν y Z delay hk i w lifts hlifts m base roundTrip htrip

/-- The ticket used on the trace graph reads the receiver's actual lift
and the full list at every vertex, after the change of scalars. -/
def ReceiverReadings : Prop :=
  ∀ (hs : (((issued).terms delay hk).marks m ν y : ℕ) * w = cnt)
    (j₀ : Fin ((((issued).terms delay hk).marks m ν y : ℕ) * w)) (χ : k →+* qbar),
    let z₀ := issueWindows a F levels e he five ξ ν y Z delay hk i w base (finCongr hs j₀)
    let ticket := orderedSheet (D := towers) (N := N₁) z' χ ord z₀.1
    let r := (rx) j₀
    base ((ord).lift z₀.1) = r.1.1 ∧ z₀.2 = r.2 ∧
    AtOrder.base a (F ν y) (levels ν y) (e ν y) (he ν y) ticket =
      χ.comp (roundTrip r.1.1).toRingHom ∧
    ∀ (t : S) (j : J t) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ levels ν y t)
      (q₀ : (a.line t).M.D.R →+* qbar),
      ((a.line t).seedSampledVertex (he ν y t) j h₀ hb
        (AtOrder.base a (F ν y) (levels ν y) (e ν y) (he ν y) ticket)
        (point a (F ν y) (levels ν y) (e ν y) (he ν y) ticket ⟨t, j⟩)).1 =
      ((a.line t).seedIssuedList (he ν y t) j h₀ hb (roundTrip r.1.1).toRingHom χ q₀).γ
        (r.1.2 t j) 0

/-- For the arc use the inverse pairing after the pairing. For the common
side use the pairing after its inverse. Both keep the window last. -/
theorem receiver_readings :
    ReceiverReadings a F levels e he five ξ ν y Z delay hk i w lifts hlifts m base roundTrip htrip := by
  intro hs j₀ χ z₀ ticket r
  have h := issueSheet a F levels e he five ξ ν y Z delay hk i w lifts hlifts m base hs j₀ χ
  have hx : base ((ord).lift z₀.1) = r.1.1 := congrArg base h.1.symm
  refine ⟨hx, h.2.1.symm, ?_, ?_⟩
  · exact (orderedSheet_cover z' χ ord z₀.1).trans
      (congrArg (fun o : Sol z' N₁ => χ.comp o.toRingHom) (hx.trans (htrip _).symm))
  intro t j b₀ h₀ hb q₀
  exact issueVertex a F levels e he five ξ ν y Z delay hk i w lifts hlifts m base
    hs j₀ χ t j h₀ hb (r.1.2 t j) rfl

end SectionConjecture.LogBound.TraceCharts.SeedLines.AtOrder
