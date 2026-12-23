import SectionConjecture.LogBound.GridInputs.Assembly

/-!
# Cutting a marked band at one digit

[A, proof of Corollary G.11]. The two restrictions in the
rank-two argument are the graded pieces in the purity test.
Their lengths add without a uniformity assumption on the cut.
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

/-- Splitting at a digit uses precisely the two canonical
restrictions. No enlargement or limiting correction is needed. -/
theorem cuts (a : FullBand B t I) (J : α → Region) (j : α → ℤ) :
    let e := fun i => (((J i).all I).cut fun _ => j i).split
    (a.onBand J).gradeQ e = a.onBand (fun i => (J i).low (j i)) ∧
    (a.onBand J).gradeK e = a.onBand (fun i => (J i).high (j i)) :=
  a.cut_restrict (fun i => (J i).all I) (fun i _ => j i)

/-- The length on an arbitrary band is the sum over the two
restricted pieces, even for a cut outside the band. -/
theorem cut_length (a : FullBand B t I) (J : α → Region) (j : α → ℤ) :
    (a.onBand (fun i => (J i).low (j i))).length +
      (a.onBand (fun i => (J i).high (j i))).length = (a.onBand J).length := by
  let e := fun i => (((J i).all I).cut fun _ => j i).split
  have he : Tile e := fun _ => DigitBand.Parts.good _
  rw [← (cuts a J j).1, ← (cuts a J j).2]
  exact Obj.length_grade he _

/-- Additivity also holds after subtracting the cold anchor. -/
theorem cut_gain (a : FullBand B t I) (J : α → Region) (j : α → ℤ) :
    a.gain (fun i => (J i).low (j i)) + a.gain (fun i => (J i).high (j i)) =
      a.gain J := by
  have h := cut_length a J j
  rw [FullBand.onBand_length, FullBand.onBand_length, FullBand.onBand_length,
    B.coordLo_low, B.coordHi_low, B.coordLo_high, B.coordHi_high] at h
  linear_combination h

/-- Purity of both pieces is sufficient, by the actual grading
of this band. In particular a grade with zero width is allowed. -/
theorem cut_pure (a : FullBand B t I) (J : α → Region) (j : α → ℤ)
    (lo : (a.onBand (fun i => (J i).low (j i))).PureOn t.l t.u)
    (hi : (a.onBand (fun i => (J i).high (j i))).PureOn t.l t.u) :
    (a.onBand J).PureOn t.l t.u := by
  let e := fun i => (((J i).all I).cut fun _ => j i).split
  have he : Tile e := fun _ => DigitBand.Parts.good _
  refine Obj.PureOn.of_grade he (a.band_onBand J) ?_ ?_
  · rw [(cuts a J j).1]
    exact lo
  · rw [(cuts a J j).2]
    exact hi

/-- The restriction of a band is the cold anchor precisely when
it has no gain. -/
theorem cold_iff (a : FullBand B t I) (J : α → Region) :
    a.onBand J = Obj.anchor _ _ t.l ↔ a.gain J = 0 := by
  unfold FullBand.gain FullBand.excess
  rw [sub_eq_zero]
  exact ⟨fun h => congrArg Obj.length h,
    fun h => (Obj.eq_of_length_le (a.band_onBand J).lower h.le).symm⟩

/-- The restriction is hot precisely when it realizes the full
available length over cold. -/
theorem hot_iff (a : FullBand B t I) (h : B.Box J l u) :
    a.onBand J = Obj.anchor _ _ t.u ↔
      a.gain J = algebraMap ℝ _ (Nat.card I * t.width * (u - l)) := by
  have eq : Obj.length (Obj.anchor B (fun i => Labels ((J i).all I)) t.u) -
      Obj.length (Obj.anchor B (fun i => Labels ((J i).all I)) t.l) =
      algebraMap ℝ _ (Nat.card I * t.width * (u - l)) := by
    rw [Obj.length_anchor, Obj.length_anchor, B.mass_all, h.coordHi, h.coordLo, Therm.width,
      map_mul, map_mul, map_natCast, map_sub, map_sub]
    ring
  rw [← eq]
  unfold FullBand.gain FullBand.excess
  rw [sub_left_inj]
  exact ⟨fun h => congrArg Obj.length h,
    fun h => Obj.eq_of_length_le (a.band_onBand J).upper h.ge⟩

end
end SectionConjecture.LogBound.GridProfiles
