import SectionConjecture.LogBound.ValuedGain.Identity
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ColumnCosts

/-!
# Valued origins at a common volume scale

Equation (22.1) `eq:sign5`. Apply the one-wire cost of [S] to
rectangular maps between different registers. An integral splitting
identifies the image or restriction of the original wire exactly,
even when the two registers have different dimensions.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedScan

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open Gain (Cut)
open scoped Classical Kronecker

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι}
  {X Y Z A B X' Y' A' : Frame ι} [ValuedLatticeLaws]

variable {R S : Reg ι} (f : W.Fits R.bulk d) (g : W.Fits S.bulk d)
  {M : Mats S.toFrame R} {N : Mats R.toFrame S}

/-- A map with integral entries takes the zero-cost wire into the
zero-cost wire. The ambient volume scale is the same on the two sides. -/
theorem maps (h : ∀ᶠ i in W.U, matrixMaxNorm (M i) ≤ 1) :
    ((originₚ W R).rescale f).Arrow ((originₚ W S).rescale g) M := by
  have l : ((ValuedPresentation.origin W R).rescale f).Lit
      ((ValuedPresentation.origin W S).rescale g) M := by
    refine ⟨fun _ => 0, by simpa using W.mild_const 0, ?_⟩
    filter_upwards [h] with i hi
    exact ⟨M i, ValuedColumnCost.atom _ _ hi, PP.wire_action ..⟩
  rw [originₚ, originₚ, ← ValuedPresentation.rescale_lat, ← ValuedPresentation.rescale_lat]
  exact l.lat_arrow

/-- Lifts along an integral section give the other inclusion for a projection. -/
theorem push_origin (hm : ∀ᶠ i in W.U, matrixMaxNorm (M i) ≤ 1)
    (hn : ∀ᶠ i in W.U, matrixMaxNorm (N i) ≤ 1)
    (he : ∀ i, M i * N i = 1) (hs : ∀ i, Surj (M i)) :
    ((originₚ W R).rescale f).push S.toFrame M hs = (originₚ W S).rescale g :=
  ValuedLattice.push_eq_of_inverse he (maps f g hm) (maps g f hn)

/-- An integral retraction gives the other inclusion for a restriction. -/
theorem pull_origin (hm : ∀ᶠ i in W.U, matrixMaxNorm (M i) ≤ 1)
    (hn : ∀ᶠ i in W.U, matrixMaxNorm (N i) ≤ 1)
    (he : ∀ i, N i * M i = 1) (hi : ∀ i, Inj (M i)) :
    ((originₚ W S).rescale g).pull R.toFrame M hi = (originₚ W R).rescale f :=
  ValuedLattice.pull_eq_of_inverse he (maps f g hm) (maps g f hn)

omit [ValuedLatticeLaws] in
/-- A subregister may always be compared at the bulk of its ambient register. -/
theorem fits_inj (W : ValuedEnvironment ι) (M : Mats S.toFrame R) (hi : ∀ i, Inj (M i)) :
    W.Fits R.bulk S.bulk :=
  Pace.fits_of_le fun i => Nat.cast_le.mpr (hi i).card_le

variable {T : Reg ι} (c : Cut R.toFrame S.toFrame T.toFrame)

/-- Both halves of each of the two splittings have integral entries. -/
def Integral (c : Cut R.toFrame S.toFrame T.toFrame) : Prop :=
  ∀ᶠ i in W.U, matrixMaxNorm (c.r i) ≤ 1 ∧ matrixMaxNorm (c.n i) ≤ 1 ∧
    matrixMaxNorm (c.m i) ≤ 1 ∧ matrixMaxNorm (c.s i) ≤ 1

/-- The present of the ambient origin is the present origin at the
original normalization. -/
theorem present_origin (h : Integral (W := W) c) :
    ValuedGain.present c (originₚ W R) =
      (originₚ W T).rescale (fits_inj W c.embed c.inj_embed) := by
  let a := fits_inj W c.r c.inj_r
  let b := fits_inj W c.embed c.inj_embed
  have hr := pull_origin a (Pace.fits_refl ..) (h.mono fun _ t => t.1)
    (h.mono fun _ t => t.2.1) c.nr c.inj_r
  rw [ValuedLattice.rescale_self] at hr
  rw [ValuedGain.present, hr]
  exact push_origin a b (h.mono fun _ t => t.2.2.1) (h.mono fun _ t => t.2.2.2)
    c.ms c.surj_m

end
end SectionConjecture.LogBound.ValuedScan
