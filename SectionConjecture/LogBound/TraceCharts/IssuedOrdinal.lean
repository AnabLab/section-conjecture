import SectionConjecture.LogBound.TraceCharts.SeedIssueOrder

/-!
# The issued ordinals on the common cover

Trchoice 407–421 and trmark 309–318. Number each mark on its own lift
before choosing any window. The common point of that lift is recorded
over the inverse twist. Recover the base of the issued sheet by applying
the forward twist once.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence TorusCharts

variable {A N D R k Γ : Type} [CommRing A] [CommRing N] [CommRing D] [CommRing R]
  [Algebra A N] [Algebra N D] [Field k] [Fintype Γ] [Nonempty Γ]

/-- Restrict a chosen sheet at the actual ordinal to its own common point. -/
theorem orderedSheet_twist (b : A →+* k) (χ : k →+* qbar)
    (r : MarkingOrder Γ (fun x : Sol b N => Sol x.toRingHom D))
    (i : Fin r.marks) (g : qbar ≃ₐ[ℚ] qbar) (inc : N →+* R)
    (pt : Sol b N → R →+* qbar)
    (covers : ∀ o, (pt o).comp inc = (g.symm.toRingEquiv.toRingHom.comp χ).comp o.toRingHom) :
    (orderedSheet b χ r i).comp (algebraMap N D) =
      (g.toRingEquiv.toRingHom.comp (pt (r.base (r.lift i)))).comp inc := by
  refine (orderedSheet_cover b χ r i).trans ?_
  rw [RingHom.comp_assoc, covers]
  exact RingHom.ext fun x => (g.apply_symm_apply (χ ((r.base (r.lift i)) x))).symm

end SectionConjecture.LogBound.TraceCharts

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
  (delay : ℕ → ℕ) {κ : ℝ} (hk : 1 < κ) (i : ℕ)

attribute [local instance] fibreFintype LiftPairing.fibreNonempty SpreadSheets.domain

local notation "tbl" => issueFactors a F levels e he five
local notation "exts" => (fun v => SpreadSheet.extends_field (SeedFactors.sheet tbl ν y v) k)
variable (lifts : ℕ+) (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d)
  (C.P.Cover B.ring)) (m : ℕ)

local notation "issued" => TorusLevels.PreparedPlan.FramesAt.table
  (SpreadFrames.generic (SpreadSheets.Family.spread (SeedFactors.family tbl) ξ)) lifts
variable [DecidableEq S] [∀ t, DecidableEq (J t)] {z' : Localization.Away C.P.d →+* k}
  (base : Z.Γ i ≃ Sol z' (C.P.Cover B.ring))

include hlifts in
/-- The mark count is that of the original list on this lift pairing.
The prescription and order agree even before repeating any windows. -/
theorem issueOrder_marks :
    ((issued).terms delay hk).marks m ν y =
      (issueOrder a F levels e he five ξ ν y Z delay hk i base).marks :=
  ((tbl).family.issued_marks ξ Z delay hk i ν y ((tbl).family.spread ξ) rfl lifts hlifts m).trans
    ((tbl).family.marks ξ ν y (fun _ => exts) Z delay hk i
      (fun x => (base x).toRingHom) m).symm

end SectionConjecture.LogBound.TraceCharts.SeedLines.AtOrder
end
