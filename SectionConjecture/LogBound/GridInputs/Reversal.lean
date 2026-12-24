import SectionConjecture.LogBound.GridInputs.Assembly
import SectionConjecture.LogBound.GridInputs.PathSweep

/-!
# Conjugation reverses the sliced path

[A, §G.6]. Conjugation reverses the sliced path about the
distinguished edge, in macroscopic order.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric SweepEstimates

private local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
private local instance : Arena.Facts := Arena.Facts.holds
private local instance : Digit := ⟨2, Nat.prime_two⟩
private local instance : FullBandLaws := FullBandLaws.holds
private local instance : Vec.Meter := Vec.Meter.holds

/-- [A, §G.6, lines 13048–13051], with Section G.2 (`sec:G2`, line 12266)
and (G3) (`eq:G3`, line 12758).

For every large stop parameter `C`, slice kept representatives of a
path through `S` (`InSitu`) to an interior interval, whose slices at
positions 0 and 1 are the activations. Conjugate reversal preserves
the energy, and (G3) at zero shift propagates the two order
comparisons from the distinguished edge. So conjugation maps the
vertex at `j` to the vertex at `1 - j`, in macroscopic order. -/
theorem reversal : ∀ᶠ C in atTop, ∀ (Z : ThermalSequence ℕ) (a : Activation Z.B), Z.Actual a →
    a.TracedActivation Z.K CuspComparison.bound →
    (∃ R : LevelThreeModel, a.Theta Z.K R.p) →
    ∀ (c : Core) (x : ℤ → ComplexBandFamily Z.B c.t Unit),
      InSitu (Oven.mk Z.K C) Vec.gauge a c x →
      (x 0).obj = (a.minus c.t).obj → (x 1).obj = (a.plus c.t).obj →
      ∀ j : ℤ, (x j).obj.conj = (x (1 - j)).obj := by
  refine .of_forall fun C Z a _ ht _ c x hx h0 h1 j => ?_
  let _ : ∀ i, (Z.B.arena i).Spry := fun i => inferInstanceAs (Z.fuel i).A.Spry
  have hk : ∀ i, 1 ≤ Z.K.height i := fun i => one_le_two.trans (Z.large i)
  have hP : Vec.Matches Vec.gauge := Vec.Meter.canonical
  have hs := Soil.of_trace ht.trace
  have sw := inSitu_sweepable hk hx
  have st := inSitu_sweepable_turn hk hx
  have hd := ht.diamond c.t (sub_pos.mpr c.width)
  have oc (j : ℤ) : (x j).conj.obj = (x j).obj.conj := (sw j).left.good.shows.conj.eq
  -- At the distinguished edge, the conjugate of the plus slice is the minus slice.
  have hp : (a.plus c.t).Good :=
    ⟨Eventually.of_forall fun i => tame (hd.plus_glows.close i), Eventually.of_forall hd.plus⟩
  have e0 : (x (1 - 0)).conj.obj = (x 0).obj := by
    rw [sub_zero, oc, h1, h0]
    exact hp.shows.conj.eq.symm
  have z0 : (x 0).obj.Dshift 0 (x (1 - 0)).conj.obj = 0 := by
    rw [e0]; exact FullBand.D_self _
  have z1 : (x (1 - 0)).conj.obj.Dshift 0 (x 0).obj = 0 := by
    rw [e0]; exact FullBand.D_self _
  -- (G3) at zero shift carries both order comparisons along the two paths.
  have le1 : (x j).obj ≤ (x (1 - j)).conj.obj :=
    FullBand.le_iff.mpr ((Dshift_along hP hs sw st le_rfl j).trans z0)
  have le2 : (x (1 - j)).conj.obj ≤ (x j).obj :=
    FullBand.le_iff.mpr ((Dshift_along hP hs st sw le_rfl j).trans z1)
  rw [le_antisymm le1 le2, oc, FullBand.conj_conj]

end

end SectionConjecture.LogBound.GridInputs
