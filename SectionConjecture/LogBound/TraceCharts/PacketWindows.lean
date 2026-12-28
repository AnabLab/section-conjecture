import SectionConjecture.LogBound.TraceCharts.SeedIssueOrder
import SectionConjecture.LogBound.CatalogueLevels.PacketOrder

/-!
# Both coordinates of a packet row on the joint seed cover

The row in the two receiver lists has a lift and a window. The bank on
the issued day is indexed by the same lift in the order of the packet.
Only the lengths are transported. Trchoice 371–425 and trmean 217–250.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.SeedLines.AtOrder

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

local notation "cnt" => sheetCount a (F ν y) (levels ν y) (e ν y) (he ν y) w

variable [DecidableEq S] [∀ t, DecidableEq (J t)] {z' : Localization.Away C.P.d →+* k}
  (base : Z.Γ i ≃ Sol z' (C.P.Cover B.ring))
local notation "ord" => issueOrder a F levels e he five ξ ν y Z delay hk i base

open Plant.Readings

/-- Keep the raw mark as well as the window, before any pairing. -/
theorem packet_windows {n₀ L₀ : ℕ} (size : n₀ = L₀ * w)
    (hs : n₀ = cnt) (marks : L₀ = (ord).marks) (j : Fin n₀) :
    packetOrder size marks j =
      issueWindows a F levels e he five ξ ν y Z delay hk i w base (finCongr hs j) := by
  apply Prod.ext <;> exact Fin.ext rfl

/-- The two projections used by the arithmetic bank at exactly the
ticket and window used by the receiver. Repeated tickets retain their
original positions. -/
theorem packet_projections {n₀ L₀ C₀ : ℕ} (size : n₀ = L₀ * w)
    (hs : n₀ = cnt) (marks : L₀ = C₀) (count : C₀ = (ord).marks)
    {A : Type} (labels : A ≃ Fin (ord).marks) (order : Fin n₀ ≃ A × Fin w)
    (atRow : ∀ j, (labels (order j).1, (order j).2) =
      issueWindows a F levels e he five ξ ν y Z delay hk i w base (finCongr hs j)) :
    let index := (finCongr count).trans labels.symm
    (∀ j, index (packetOrder size marks j).1 = (order j).1) ∧
    ∀ j, (packetOrder size marks j).2 = (order j).2 := by
  have eq (j : Fin n₀) := (packet_windows a F levels e he five ξ ν y Z delay hk i w base
    size hs (marks.trans count) j).trans (atRow j).symm
  constructor
  · intro j
    apply labels.injective
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact (Fin.ext rfl).trans (congrArg Prod.fst (eq j))
  · intro j
    exact congrArg Prod.snd (eq j)

end SectionConjecture.LogBound.TraceCharts.SeedLines.AtOrder
end
