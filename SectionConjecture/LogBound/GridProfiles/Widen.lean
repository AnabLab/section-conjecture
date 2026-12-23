import SectionConjecture.LogBound.GridProfiles.Sides

/-!
# Transporting the break point of a profile

[A, Corollary G.11]. A full gain on a single adjacent
interval moves the threshold on all test bands. The bands
need only have the stated macroscopic endpoints.
-/

namespace SectionConjecture.LogBound.GridProfiles

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Nesting := FullBand.Nesting.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
  {I : Type} [Finite I] {J : α → Region} {j : α → ℤ} {θ l u : ℝ}
  {a b : FullBand B t I}

variable {L : α → Region} {β : ℝ}

/-- In a band containing the whole jump, the second profile is
known directly from resolution and the first profile. -/
theorem widened (le : a ≤ b) (p : a.Profile θ) (h : B.Box L β θ)
    (r : a.Resolved b L)
    (e : b.length - a.length = algebraMap ℝ _ (Nat.card I * t.width * (θ - β)))
    (hJ : B.Box J l u) (hl : l ≤ β) (hu : θ ≤ u) :
    b.gain J = algebraMap ℝ _ (Nat.card I * t.width * (u - β)) := by
  have mono : Monotone (algebraMap ℝ (Ht B.U)) := algebraMap_mono _
  have w : a.Resolved b J :=
    r.weaken le (by rw [hJ.coordLo, h.coordLo]; exact mono hl)
      (by rw [h.coordHi, hJ.coordHi]; exact mono hu)
  have z := (p hJ).2
  change a.gain J = _ at z
  rw [min_eq_right hu, max_eq_right (hl.trans h.le)] at z
  rw [FullBand.Resolved, e, FullBand.onBand_length, FullBand.onBand_length, z] at w
  have eq : u - β = (θ - β) + (u - θ) := by ring
  rw [eq, mul_add, map_add]
  linear_combination w

/-- A hot band passes its maximal gain to each subband. -/
theorem sub_hot (h : B.Box L β θ) (hJ : B.Box J l u) (hle : J ≤ᶠ[B.U] L)
    (hb : b.gain L = algebraMap ℝ _ (Nat.card I * t.width * (θ - β))) :
    b.onBand J = Obj.anchor _ _ t.u := by
  have w := b.gain_sub_le hle
  have g := b.gain_bound J
  rw [h.coordHi, h.coordLo, hJ.coordHi, hJ.coordLo, hb, map_mul _ _ (θ - β), map_sub] at w
  rw [hJ.coordHi, hJ.coordLo] at g
  rw [hot_iff b hJ, map_mul _ _ (u - l), map_sub]
  exact le_antisymm g (by linear_combination w)

/-- The second center has the shifted profile on every band.
The part strictly below the shift is cold because the single
adjacent interval already accounts for all the gain. -/
theorem move (hj : B.AtDigit j β) (le : a ≤ b) (p : a.Profile θ)
    (h : B.Box L β θ) (r : a.Resolved b L)
    (e : b.length - a.length = algebraMap ℝ _ (Nat.card I * t.width * (θ - β))) :
    b.Profile β := by
  apply profile hj
  intro J l u hJ
  have mono : Monotone (algebraMap ℝ (Ht B.U)) := algebraMap_mono _
  constructor
  · intro hu
    have hl := hJ.le.trans hu
    have w := hJ.sup h
    rw [min_eq_left hl, max_eq_right (hu.trans h.le)] at w
    have gain := widened le p h r e w hl le_rfl
    have lo := w.low hj
    have hi := w.high hj
    rw [min_eq_right h.le, max_eq_right hl] at lo hi
    have hg := widened le p h r e hi le_rfl le_rfl
    have split := cut_gain b (fun i => J i ⊔ L i) j
    rw [hg, gain] at split
    have z := add_right_cancel (split.trans (zero_add _).symm)
    rw [cold_iff]
    refine le_antisymm ?_ (b.gain_nonneg J)
    rw [← z]
    apply FullBand.gain_le
    · rw [lo.coordLo, hJ.coordLo]
    · rw [lo.coordHi, hJ.coordHi]
      exact mono hu
  · intro hl
    have w := hJ.sup h
    rw [min_eq_right hl] at w
    exact sub_hot w hJ (Eventually.of_forall fun _ => le_sup_left)
      (widened le p h r e w le_rfl (le_max_right _ _))

end
end SectionConjecture.LogBound.GridProfiles
