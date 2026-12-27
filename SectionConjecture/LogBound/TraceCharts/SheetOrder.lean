import SectionConjecture.LogBound.TraceCharts.BlockRooms
import SectionConjecture.LogBound.TorusCharts.MarkingOrder

/-!
# Ordering the markings on the actual joint sheet

Trmark 269–273, 309–318 and trmean 217–250. Each prescribed geometric
lift carries every simultaneous choice of sheets. Count these by the
ranks of the rooms over their own bases before taking the windows.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open scoped TensorProduct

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

variable {Λ₀ : Type} [Fintype Λ₀] [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ) (vertices : Λ₀ → J)

local notation "N₁" => C.P.Cover B.ring
local notation "Joint" => (⨂[N₁] i, R.sheet (frames i) (levels i) (vertices i))
local notation "rAt" i => R.room (frames i) (levels i) (vertices i)

variable (b : Localization.Away C.P.d →+* k)

/-- The number of joint markings over each lift equals the product
of the room ranks used to define `sheetGraph`. -/
theorem joint_sheet_card (x : Sol b N₁) :
    Nat.card (Sol x.toRingHom Joint) = ∏ i, Module.finrank (rAt i).D (rAt i).E := by
  rw [Nat.card_congr (MarkingAlgebra.solEquiv x.toRingHom), Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => R.sheet_card (frames i) (levels i) (vertices i) _

variable {Γ : Type} [Nonempty Γ]

/-- Retain the given lift representatives and use all the joint
markings over each of them, independently of the window count. -/
def sheetOrder (e : Γ ≃ Sol b N₁) :
    MarkingOrder Γ (fun x : Sol b N₁ => Sol x.toRingHom Joint) := by
  let x := e (Classical.choice ‹Nonempty Γ›)
  have h : 0 < ∏ i, Module.finrank (rAt i).D (rAt i).E :=
    Finset.prod_pos fun i _ =>
      R.rank_pos (frames i) (levels i) (vertices i) (σ.comp x.toRingHom)
  exact MarkingOrder.of_card e ⟨_, h⟩ (R.joint_sheet_card paths frames levels vertices b)

theorem sheetOrder_base (e : Γ ≃ Sol b N₁) :
    (R.sheetOrder paths frames levels vertices b e).base = e := rfl

theorem sheetOrder_card (e : Γ ≃ Sol b N₁) :
    (R.sheetOrder paths frames levels vertices b e).c.val =
      ∏ i, Module.finrank (rAt i).D (rAt i).E := rfl

/-- The length before taking windows is the first factor in the
degree of `sheetGraph`, including the original spread degree. -/
theorem sheetOrder_marks [Fintype Γ] (e : Γ ≃ Sol b N₁) :
    (R.sheetOrder paths frames levels vertices b e).marks.val =
      Module.finrank K L * ∏ i, Module.finrank (rAt i).D (rAt i).E := by
  rw [← C.card_at b, ← Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

end BlockModel
end SectionConjecture.LogBound.TraceCharts
