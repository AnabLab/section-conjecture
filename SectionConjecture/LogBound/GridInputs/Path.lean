import SectionConjecture.LogBound.GridInputs.Ends
import SectionConjecture.LogBound.GridInputs.Reversal
import SectionConjecture.LogBound.GridInputs.SliceBounds
import SectionConjecture.LogBound.GridInputs.Spacing
import SectionConjecture.LogBound.GridInputs.Spine

/-!
# The sliced path through the chosen pair
-/

namespace SectionConjecture.LogBound.GridInputs

open Filter OAI.NumberTheory.Transcendence PeriodBounds SweepEstimates

private local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
private local instance : Arena.Facts := Arena.Facts.holds
private local instance : Digit := ⟨2, Nat.prime_two⟩

/-- §23.8, Theorem 19.1 (`thm:pair5`), [A, §G.6,
lines 12923–13052] and [M, lines 2268–2283]. Starting from
the given pair of activated bands, extend in both directions and slice
to the interior cap interval. Preserve the central pair, the
two distances and conjugation. Give the common localization
and shear bounds before the thermal sequence and the cut. -/
theorem paths : Paths := by
  obtain ⟨C, hs, he, hd, hr⟩ := (spine.and (ends.and (spacing.and reversal))).exists
  obtain ⟨b, hb⟩ := inSitu_bounds C
  refine ⟨b, load C, load_nonneg C, fun Z a hZ ht hR t hw hl hu => ?_⟩
  let _ : ∀ i, (Z.B.arena i).Spry := fun i => inferInstanceAs (Z.fuel i).A.Spry
  let c : Core := ⟨t, hl, sub_pos.mp hw, hu, true⟩
  obtain ⟨p, hp, v, y, hy, hv⟩ := hs Z a hZ ht hR
  have hx : InSitu (Oven.mk Z.K C) Vec.gauge a c fun j => c.slice (y ⟨j, trivial⟩) :=
    ⟨p, hp, v, y, hy, hv, rfl⟩
  obtain ⟨hcl, hmx, hsh, hco⟩ := hb (fun i => one_le_two.trans (Z.large i)) hx
  obtain ⟨h0, h1⟩ := he Z a hZ ht hR c _ hx
  have hD := hd Z a hZ ht hR c _ hx h0 h1
  exact ⟨_, hcl, hmx, hsh, hco, h0, h1, fun j => (hD j).1, fun j => (hD j).2.1,
    fun j => (hD j).2.2, hr Z a hZ ht hR c _ hx h0 h1⟩

end SectionConjecture.LogBound.GridInputs
