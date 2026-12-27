import SectionConjecture.LogBound.TorusLevels.HSlots
import SectionConjecture.LogBound.TorusLevels.LeadCosts
import SectionConjecture.LogBound.TorusSamples.ArcInput
import SectionConjecture.LogBound.MarkedCatalogue.ReceiverInputs

/-!
# The time marking of the H program

Doubt 4b in #3672; part of #2130 (F7, the arc negative row), on the way to `gate_lists` (#2098,
F9/G9 at H).

trperiod 854 and 978, Proof-InternalSpecialization §8. The receiver time is the image
`θ = algebraMap k ℂ_[p] Q.rule.t.val` of the time of the arc rule; every receiver agreeing on the
fixed coefficient field sees this same `θ` (`TorusExpansion.CorrectedTape`). It is nonzero and of
norm less than one, so one constant `c★` with `0 < c★ < -log ‖θ‖ ≤ c★ + 1` is chosen once
(`MarkedCatalogue.exists_timeCharge` at rate one). After the scale `K` and before the draw the
depth of the time axis is `c★ K ^ α`; read at `K ^ α` it marks `θ` strictly from below, and within
every issued rate at least one.

* `TorusSamples.ArcInput.time_ne`, `TorusSamples.ArcInput.norm_time_lt`: the receiver time is
  nonzero and of norm less than one; `TorusSamples.ArcInput.exists_timeCharge`: the constant `c★`.
* `OperandSheets.HSlots.program`: the H program of the shared slots, with the arc expansion on the
  time and error axes and the shared axes and the common expansion on the shared axes;
  `OperandSheets.HSlots.timeAxes`, the time and error axes `Sum.inl` in it.
* `OperandSheets.HSlots.sharedTime`: its shared axes and time marking
  (`OperandSheets.HProgram.SharedTime`), the inputs `axis`, `he`, `hS`, `hd`, `hlo`, `hhi` of
  `MarkedCatalogue.FiveData.receiver_at_roots`; `OperandSheets.HSlots.time_pos`, the time depth is
  positive.

Still to be supplied: the root order of the time axis divisible by `m₀` (`hd`), the issued rate at
least one, and the budgets and moving leaves of both expansions with their numbers
(`HProgram.LeadNumbers` for the arc).
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

namespace TorusSamples

open OAI.NumberTheory.Transcendence Arith Groups PeriodBounds
open MovingGates.Radial Coding OutputJets Components

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra k (PadicAlgCl p)]
  {V : FI} {K₀ : IntermediateField ℚ k} {J : Finset (PadicAlgCl p)} {R : ℕ}
  (Q : ArcInput V K₀ J R)

/-- The receiver time `θ` of an arc input is nonzero. -/
theorem ArcInput.time_ne : algebraMap k ℂ_[p] Q.rule.t.val ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap k ℂ_[p]).injective).2 fun h => Q.rule.ne (Subtype.ext h)

/-- The receiver time `θ` of an arc input has norm less than one: the arc rule is contracting at
the place of the fixed field, and that place agrees with `k` on the fixed field. -/
theorem ArcInput.norm_time_lt : ‖algebraMap k ℂ_[p] Q.rule.t.val‖ < 1 := by
  have hψ : (localPlace Q.ground.ξ).cHom.comp Q.ground.φ =
      (algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom :=
    congrArg (algebraMap (PadicAlgCl p) ℂ_[p]).comp Q.ground.agrees
  change ‖((algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom) Q.rule.t‖ < 1
  rw [← hψ, RingHom.comp_apply, Emb.norm_cHom]
  exact Q.rule.lt

/-- **The time charge of an arc input** (trperiod 854, 978): one constant `c★` with
`0 < c★ < -log ‖θ‖ ≤ c★ + 1` for the receiver time `θ`, chosen once for every receiver agreeing on
the fixed field. -/
theorem ArcInput.exists_timeCharge :
    ∃ c : ℝ, 0 < c ∧ c < -Real.log ‖algebraMap k ℂ_[p] Q.rule.t.val‖ ∧
      -Real.log ‖algebraMap k ℂ_[p] Q.rule.t.val‖ ≤ c + 1 :=
  MarkedCatalogue.exists_timeCharge Q.time_ne Q.norm_time_lt one_pos

end TorusSamples

namespace OperandSheets

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Pairing
open MarkedSystems HodgeBounds MarkedCharts MovingGates FourierGates TateSeeds SignedSamples
open OperandLetters Schanuel.ThermalPrice PlacementMean InternalSheets PriceRows CostedLists
open MarkedCatalogue
open scoped Classical

namespace HSlots

variable {D : Design} {h o n d : ℕ} {Hs : HSlots o d} {Λ : Type} [Fintype Λ] (Ax : Hs.ArcAxes Λ)
  {F : HFrame D h} (s' : GrowthBudget Hs.K (Sum.elim Ax.e Hs.e))
  (leaf' : ∀ i, D.I → MovingLeaf n d (Option Λ ⊕ Hs.L) (F.B i).W.gen.portLayout.port)
  (last : ∀ i, Bool → (Block (F.B i).W.gen.portLayout (Option Λ ⊕ Hs.L) Hs.K)ˣ)
  (s : GrowthBudget Hs.K Hs.e) (leaf : ∀ i, D.I → MovingLeaf n d Hs.L (F.B i).W.gen.portLayout.port)

/-- **The H program of the shared slots**: the arc expansion on the time and error axes and the
shared axes (`HSlots.arc`) with the two last gates of the lead rows, and the common expansion on
the shared axes (`HSlots.common`), on one frame. -/
def program : HProgram D h o n d where
  F := F
  arc := arc Ax s' leaf'
  last := last
  common := Hs.common s leaf

/-- The time and error axes of the H program of the shared slots: the left summand. -/
def timeAxes : Option Λ ↪ (program Ax s' leaf' last s leaf).arc.L := Function.Embedding.inl

/-- The shared axes of the arc expansion, outside the time and error axes, as variables of the
common expansion. -/
def sharedAxis : {l : (program Ax s' leaf' last s leaf).arc.L //
    l ∉ Set.range (timeAxes Ax s' leaf' last s leaf)} → (program Ax s' leaf' last s leaf).common.L
  | ⟨.inl a, h⟩ => (h ⟨a, rfl⟩).elim
  | ⟨.inr x, _⟩ => x

variable [NeZero n] [NeZero d]

/-- **The shared axes and the time marking of the H program of the shared slots** (F7), the inputs
`axis`, `he`, `hS`, `hd`, `hlo`, `hhi` of `MarkedCatalogue.FiveData.receiver_at_roots`. The shared
axes enter the arc expansion by `Sum.inr`, so their root orders and depths agree with the common
expansion by definition. If the time depth is `c★ K ^ α` with `c★ < -log ‖θ‖ ≤ c★ + r₀` and the
rate is at least `r₀`, it marks `θ` at the scale `K ^ α`. -/
def sharedTime {𝕜 : Type} [NormedField 𝕜] {θ : 𝕜} {m₀ : ℕ} {K α c r₀ rate : ℝ}
    (hd : m₀ ∣ (Ax.e none : ℕ)) (hK : 0 < K) (hS : Ax.S none = c * K ^ α)
    (hlo : c < -Real.log ‖θ‖) (hhi : -Real.log ‖θ‖ ≤ c + r₀) (hr : r₀ ≤ rate) :
    (program Ax s' leaf' last s leaf).SharedTime (timeAxes Ax s' leaf' last s leaf) m₀ K α rate θ
    where
  axis := sharedAxis Ax s' leaf' last s leaf
  he := by
    rintro ⟨a | x, h⟩
    · exact (h ⟨a, rfl⟩).elim
    · rfl
  hS := by
    rintro ⟨a | x, h⟩
    · exact (h ⟨a, rfl⟩).elim
    · rfl
  hd := hd
  hlo := by
    change Ax.S none / K ^ α < _
    rwa [hS, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hK α).ne']
  hhi := by
    change _ ≤ Ax.S none / K ^ α + rate
    rw [hS, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hK α).ne']
    linarith

omit [NeZero n] [NeZero d] in
/-- The time depth `c★ K ^ α` of the H program of the shared slots is positive. -/
theorem time_pos {K α c : ℝ} (hK : 0 < K) (hc : 0 < c) (hS : Ax.S none = c * K ^ α) :
    0 < (program Ax s' leaf' last s leaf).arc.S (timeAxes Ax s' leaf' last s leaf none) := by
  change 0 < Ax.S none
  rw [hS]
  exact mul_pos hc (Real.rpow_pos_of_pos hK α)

end HSlots

end OperandSheets

end SectionConjecture.LogBound
