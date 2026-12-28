import SectionConjecture.LogBound.PriceChange.JointFive
import SectionConjecture.LogBound.OperandLetters.FinitePlans
import SectionConjecture.LogBound.BoundaryCosts.PaidMarkings

/-!
# The prescribed terms of a scaled pair

Proof-PrescribedRows §§1, 3–5, 8 and trchoice 351–360. At each
request and alternative the four ordinary readings use one design
with a choice of reference. The H instruction uses the separate
arc design. Both use the physical signal and the prescribed number
of markings before counting the windows.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.PairPlan

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds VolumeComparison
open LeafPlacement LeafTemplates OperandLetters PriceRows

variable {m m' ma ma' : Menu} {r : Ordinary → List ℝ} {a : Unit → List ℝ}
    {D E Da Ea : ℕ} {β k : ℝ}
    (o : PairPlan m m' r D E β) (h : PairPlan ma ma' a Da Ea β)

/-- The design on the actual scaled lists used in a physical panel. -/
def scaledReading (hk : 0 < k) (t : Test) : Design :=
  if ht : t = .H then
    pairDesign (scaled_pair_fits h.fit hk) (.leaf ()) h.q h.hc h.K h.hz
  else
    pairDesign (scaled_pair_fits o.fit hk) (.leaf ⟨t, ht⟩) o.q o.hc o.K o.hz

theorem scaledReading_ordinary (hk : 0 < k) (l : Ordinary) :
    scaledReading o h hk l.val =
      pairDesign (scaled_pair_fits o.fit hk) (.leaf l) o.q o.hc o.K o.hz :=
  dite_eq_right l.property

theorem scaledReading_H (hk : 0 < k) :
    scaledReading o h hk .H =
      pairDesign (scaled_pair_fits h.fit hk) (.leaf ()) h.q h.hc h.K h.hz := rfl

theorem scaledReading_eq (hk : 0 < k) (t : Test) :
    scaledReading o h hk t = (five o h).reading t := by
  unfold scaledReading
  split
  · subst t
    exact arc_scaled o h hk
  · rename_i ht
    exact ordinary_scaled o h hk ⟨t, ht⟩

variable {h₀ d : ℕ} {A : Type} [Fintype A] (P : Prescriptions h₀ d A)
    (delay : ℕ → ℕ) (hk : 1 < k) (b j : ℕ) (ν : Request h₀ d) (y : A) (t : Test)

local notation "T₀" => Instructions.terms (P.instructions delay) hk
local notation "D₀" => scaledReading o h (zero_lt_one.trans hk) t

/-- The exact alphabet and both terms needed by `Banks.Fits.issue`.
This equality comes before deciding the direction of the comparison. -/
theorem terms_scaled (hf : P.five ν y = five o h) :
    (T₀).pair b j ν y t =
      ⟨(D₀).α, (D₀).pair.term (signal k j) false, (D₀).pair.term (signal k j) true⟩ := by
  rw [scaledReading_eq, ← hf]
  exact P.terms_pair delay hk b j ν y t

/-- The format limit is independent of the scale and the row
count agrees exactly with the registered price. -/
theorem format_scaled (hf : P.five ν y = five o h) :
    (D₀).pair.letters ≤ (T₀).limit ∧ (D₀).pair.rowCount = ((T₀).rows b j ν y t : ℕ) :=
  (D₀).pair.program (T₀) b j ν y t (signal_pos hk j) false
    (terms_scaled o h P delay hk b j ν y t hf)

omit [Fintype A] in
/-- The same score allowance works at all scales, independently
of the replica, the number of copies and the choice of reading. -/
theorem score_scaled {H : ℝ} (hf : P.five ν y = five o h)
    (hs : ∀ ν y t, ((P.five ν y).reading t).pair.scoreBound ≤ H) :
    (D₀).pair.scoreBound ≤ H := by
  rw [scaledReading_eq, ← hf]
  exact hs ν y t

variable (Γ : Type) [Fintype Γ] (mult : Request h₀ d → Test → ℕ+)
    (hl : (P.lifts : ℕ) = Fintype.card Γ) (hc : P.copies j ν y = mult ν t)

open scoped Classical in
omit [Fintype A] in
include hc in
/-- Every lift appears exactly as many times as prescribed, before
the repetition of its windows. -/
theorem copies_count (x : Γ) :
    (Finset.univ.filter (fun i => (Plant.Readings.entry Γ mult (ν, t) i).1 = x)).card =
      (P.copies j ν y : ℕ) := by
  rw [hc]
  exact Plant.index_card (mult ν t) x

include hl hc in
/-- The registered positive mark count is the full array population. -/
theorem marks_count :
    ((T₀).marks j ν y : ℕ) = Plant.Readings.count Γ mult (ν, t) := by
  rw [P.marks, hl, hc]
  rfl

include hl hc in
/-- With the raw and physical window counts identified, use the
array order itself to identify the length of the registered entry. -/
theorem marks_windows {N w W : ℕ} (hw : w = W)
    (order : Fin N ≃ Fin (Plant.Readings.count Γ mult (ν, t)) × Fin W) :
    ((T₀).marks j ν y : ℕ) * w = N := by
  rw [marks_count P delay hk j ν y t Γ mult hl hc, hw]
  simpa only [Fintype.card_prod, Fintype.card_fin] using (Fintype.card_congr order).symm

end
end SectionConjecture.LogBound.PriceChange.PairPlan
