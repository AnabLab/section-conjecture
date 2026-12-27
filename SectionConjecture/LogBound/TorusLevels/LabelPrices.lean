import SectionConjecture.LogBound.TorusLevels.WindowBank
import SectionConjecture.LogBound.PriceChange.GroupBudget
import SectionConjecture.LogBound.OperandCosts.GateCosts

/-!
# The two prices of a label on a fixed H bank

Trchoice 165–207 and trmean 190–222. Use the two suprema over positions
and letters on each expansion, and include the terminal price only on the arc.
The bounds on the frame and the envelope do not depend on the label.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.HSlots

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open PriceRows MarkedCatalogue CostedLists SignedSamples PriceChange
open scoped Classical

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable {D : Design} {w h o n d : ℕ} {Λ : Type} [Fintype Λ]
  {m₀ : ℕ} {K α charge k M : ℝ} {b j m : ℕ} {hk : 2 ≤ k} {E : Envelope}

/-- The frame requirements shared by the two expansions at every label. -/
structure EnvFits (B : WindowBank D w) (hk : 2 ≤ k) (b j : ℕ) (M : ℝ) (m : ℕ)
    (E : Envelope) : Prop where
  letters : D.pair.letters ≤ m
  room : (m : ℝ) + 2 ≤ E.F
  margin : D.pair.scoreBound + M ≤ E.F
  heat : B.bank.Heated (units hk b j) E.F
  size : ∃ r : ℝ, 8 * r + 2 ≤ E.F ∧ BankSize k b j r B.X

section Entries

variable {V Y I : Type} [Field V] [NumberField V] [Fintype Y] {e : Y → ℕ+}
  {S : Y → ℝ} {cusp : Y} {C C' L : ℝ}

/-- The pole of each renamed budget is supported on the cusp.
A nonnegative cap allows an empty set of letters. -/
structure EntryCosts (u : I → GrowthBudget V e) (S : Y → ℝ) (cusp : Y)
    (k : ℝ) (b j : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  axis : ∀ i y, y ≠ cusp → (u i).m y = 0
  pit : ∀ i, tick b * (5 * (u i).pit S) ≤ signal k j * C

variable [Fintype I] {u v : I → GrowthBudget V e}

/-- Sum the two caps and the one terminal charge. -/
theorem EntryCosts.price (hu : EntryCosts u S cusp k b j C)
    (hv : EntryCosts v S cusp k b j C') (hk : 2 ≤ k) {t : GrowthBudget V e}
    (ht : tick b * (5 * t.pit S) ≤ signal k j * L) {F : ℝ} (room : C + C' + L ≤ F) :
    tick b * (5 * (GroupBudget.price u v t).pit S) ≤ signal k j * F := by
  have hs := (signal_pos (one_lt_two.trans_le hk) j).le
  exact (GroupBudget.pit_of_nonneg u v t cusp cusp hu.axis hv.axis hu.pit hv.pit ht
    (mul_nonneg hs hu.nonneg) (mul_nonneg hs hv.nonneg)).trans
      (mul_le_mul_of_nonneg_left room hs)

/-- The common expansion pays no terminal charge. -/
theorem EntryCosts.common (hu : EntryCosts u S cusp k b j C)
    (hv : EntryCosts v S cusp k b j C') (hk : 2 ≤ k) {F : ℝ} (room : C + C' ≤ F) :
    tick b * (5 * (GroupBudget.price u v 0).pit S) ≤ signal k j * F :=
  hu.price hv hk (L := 0) (t := 0) (by simp [GrowthBudget.pit]) (by simpa using room)

/-- Entrywise payment, before taking either supremum. -/
theorem carries_renamed {P : Type} [Fintype P] [DecidableEq P] [NeZero n] [NeZero d]
    (x : MovingLeaf n d Y P) (js jc : Y) (ι : V →+* qbar) {ζ : V} (hζ : IsPrimitiveRoot ζ d)
    {eM : x.leaf.I → ℕ+} {eS : x.leaf.I' → ℕ+}
    {p : GrowthBudget V eM} {s : GrowthBudget V eS}
    (heM : e ∘ x.leaf.ψM = eM) (heS : e ∘ x.leaf.ψS = eS)
    (hp : Stored ι p x.leaf.gM) (hs : Stored ι s x.leaf.gS) :
    ((p.rename x.leaf.ψM e).merge (s.rename x.leaf.ψS e)).Carries
      (x.leaf.point js jc n d ι hζ) :=
  (PointLeaf.stored_gate (x := x.leaf) (js := js) (jc := jc) (h := hζ) heM heS hp hs).carries

omit [Fintype I] in
/-- The axes of the unrenamed budgets may depend on both the position and the
letter. Use their actual orders and depths pulled back from the bank. -/
theorem EntryCosts.renamed {J : I → Type} [∀ i, Fintype (J i)]
    (ψ : ∀ i, J i ↪ Y) (x : ∀ i, J i)
    (u : ∀ i, GrowthBudget V (e ∘ ψ i)) (hC : 0 ≤ C)
    (hx : ∀ i, ψ i (x i) = cusp)
    (off : ∀ i y, y ≠ x i → (u i).m y = 0)
    (hp : ∀ i, tick b * (5 * (u i).pit (S ∘ ψ i)) ≤ signal k j * C) :
    EntryCosts (fun i => (u i).rename (ψ i) e) S cusp k b j C where
  nonneg := hC
  axis i := GroupBudget.rename_one_axis (u i) (ψ i) e (hx i) (off i)
  pit i := by
    rw [GroupBudget.pit_rename (u i) (ψ i) (e := e) (S := S) (T := S ∘ ψ i) rfl rfl]
    exact hp i

end Entries

namespace LabelData

variable [Fintype D.I]
  (a : Allocation o d Λ m₀ K α charge) (B : WindowBank D w) (win : Fin h → Fin w)
  (leafA : Fin h → D.I → MovingLeaf n d (Option Λ ⊕ a.slots.L) B.bank.Leg)
  (leafB : Fin h → D.I → MovingLeaf n d a.slots.L B.bank.Leg)
  (last : Fin h → Bool → (Block B.bank.W.gen.portLayout (Option Λ ⊕ a.slots.L) a.slots.K)ˣ)
  (movingA seedA : Fin h × D.I → GrowthBudget a.slots.K (Sum.elim a.axes.e a.slots.e))
  (movingB seedB : Fin h × D.I → GrowthBudget a.slots.K a.slots.e)
  (lastBudget : GrowthBudget a.slots.K (Sum.elim a.axes.e a.slots.e))

/-- Build the literal label data from the two families of renamed budgets. -/
def ofPrices : LabelData a B win n where
  s' := GroupBudget.price movingA seedA lastBudget
  leaf' := leafA
  last := last
  s := GroupBudget.price movingB seedB 0
  leaf := leafB

variable [NeZero n] [NeZero d] {C₁ C₂ C₃ C₄ L : ℝ}

set_option maxHeartbeats 400000 in
/-- Both fits on the supplied window bank at the original envelope.
Keep the internal carries for `ProgramPlacements.Priced.motion`. -/
theorem fits_ofPrices (env : EnvFits B hk b j M m E) (pos : 0 < h)
    (depth : ∀ y, 0 < Sum.elim a.axes.S a.slots.S y)
    (ma : EntryCosts movingA (Sum.elim a.axes.S a.slots.S) (.inr a.slots.jc) k b j C₁)
    (sa : EntryCosts seedA (Sum.elim a.axes.S a.slots.S) (.inr a.slots.jc) k b j C₂)
    (mb : EntryCosts movingB a.slots.S a.slots.jc k b j C₃)
    (sb : EntryCosts seedB a.slots.S a.slots.jc k b j C₄)
    (hp : tick b * (5 * lastBudget.pit (Sum.elim a.axes.S a.slots.S)) ≤ signal k j * L)
    (roomA : C₁ + C₂ + L ≤ E.F) (roomB : C₃ + C₄ ≤ E.F)
    (motionA : ∀ i c, ((movingA (i, c)).merge (seedA (i, c))).Carries
      ((leafA i c).leaf.point (.inr a.slots.js) (.inr a.slots.jc) n d a.slots.ι a.slots.hζ))
    (motionB : ∀ i c, ((movingB (i, c)).merge (seedB (i, c))).Carries
      ((leafB i c).leaf.point a.slots.js a.slots.jc n d a.slots.ι a.slots.hζ))
    (terminal : ∀ i dir, lastBudget.Carries (last i dir)) :
    let t := ofPrices a B win leafA leafB last movingA seedA movingB seedB lastBudget
    t.program.lead.Fits hk b j M E ∧ t.program.internal.Fits hk b j M E ∧
      ∀ i c, t.program.common.s.Carries
        ((t.program.common.leaf i c).leaf.point t.program.common.js t.program.common.jc n d
          t.program.common.ι t.program.common.hζ) := by
  intro t
  have h₁ : t.program.lead.Fits hk b j M E := by
    refine OperandCosts.fits_of_merged t.program.lead (Finset.univ.sup movingA)
      (Finset.univ.sup seedA) lastBudget rfl ?_ terminal pos depth (ma.price sa hk hp roomA)
      ?_ env.margin (fun _ => env.heat) ?_
    · intro i c
      exact Or.inr (Or.inr ((motionA i c).up (GrowthBudget.merge_mono
        (Finset.le_sup (f := movingA) (Finset.mem_univ (i, c)))
        (Finset.le_sup (f := seedA) (Finset.mem_univ (i, c))))))
    · exact (add_le_add (Nat.cast_le.mpr env.letters) le_rfl).trans env.room
    · obtain ⟨r, hr, hs⟩ := env.size
      exact ⟨r, hr, fun _ => hs⟩
  have h₂ := fun i c => (motionB i c).up (GroupBudget.merge_le movingB seedB 0 (i, c))
  exact ⟨h₁, t.program.internal_fits h₁ (fun y => depth (.inr y)) (mb.common sb hk roomB) h₂, h₂⟩

end LabelData
end SectionConjecture.LogBound.OperandSheets.HSlots
end
