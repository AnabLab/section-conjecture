import SectionConjecture.LogBound.GridInputs.Assembly
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ShearDisplacement

/-!
# Bounded shears on full bands

[A, §§E.8 and G.1]. Supply the three shear laws used in the
full-band estimates. The wire calculation uses the transvection
on germs proved in FlagInterpolation/TerminalShears.lean.
-/

namespace SectionConjecture.LogBound.GridOrientations

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
open FullBand FlagInterpolation

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
  {I : Type} [Fintype I] [DecidableEq I]

/-- Bounded shears have nonpositive normalized log size. This
also covers vanishing parameters, for which Lean takes log 0 = 0. -/
theorem logSize {E : Type} [NormedAddCommGroup E] {z : α → E}
    {c : ℝ} (h : ∀ᶠ k in B.U, ‖z k‖ ≤ c) :
    B.eval (fun k => Real.log ‖z k‖) ≤ 0 := by
  apply B.eval_nonpos_of_bound c
  filter_upwards [h] with k hk
  exact le_trans (Real.log_le_self (norm_nonneg _)) hk

/-- Real block shear in the label direction. -/
theorem realShear {x y : BandFamily B t I} {a b : FullBand B t I}
    (hx : x.Shows a) (hy : y.Shows b) (m : a.RMaxwell) (le : b ≤ a)
    (z : α → ℝ) (c : ℝ) (h : ∀ᶠ k in B.U, ‖z k‖ ≤ c) :
    ((x.tensor y).act (fun k => blockLower I (z k))).Shows (a.tensor b) := by
  have sh := (hx.tensor hy).act (g := fun k => blockLower I (z k))
    (.of_forall fun k => isUnit_blockLower I (z k))
  rwa [m.act_blockLower le z (logSize h)] at sh

/-- Complex block shear in the label direction. -/
theorem labelShear {x y : ComplexBandFamily B t I} {a b : ComplexBand B t I}
    (hx : x.Shows a) (hy : y.Shows b) (m : a.Maxwell) (le : b ≤ a)
    (z : α → ℂ) (c : ℝ) (h : ∀ᶠ k in B.U, ‖z k‖ ≤ c) :
    ((x.ctensor y).label (fun k => blockLower I (z k))).Shows (a.ctensor b) := by
  have sh := (hx.ctensor hy).label (g := fun k => blockLower I (z k))
    (.of_forall fun k => isUnit_blockLower I (z k))
  rwa [m.label_blockLower le z (logSize h)] at sh

/-- A bounded transvection fixes the macroscopic family when the
source is Maxwell and below the destination. The other wires need
no comparison or Maxwell hypothesis. -/
theorem fixed {a : I → ComplexBand B t Unit} {i j : I}
    (ne : i ≠ j) (m : (a i).Maxwell) (le : a i ≤ a j)
    (z : α → ℂ) (c : ℝ) (h : ∀ᶠ k in B.U, ‖z k‖ ≤ c) :
    (cfamily a).wire (fun k => Matrix.transvection j i (z k)) = cfamily a := by
  have unit : IsUnit (matrixGerm B.U (fun k => Matrix.transvection j i (z k))) :=
    isUnit_flicker.mpr (.of_forall fun k => unit_tv ne.symm (z k))
  rw [← jack_flicker unit, flicker_tv]
  apply jack_tv_cfamily a ne
  intro nz
  have hn : ∀ᶠ k in B.U, z k ≠ 0 :=
    Ultrafilter.eventually_not.mpr fun e => nz (Germ.coe_eq.mpr e)
  rw [pin_fleck nz]
  exact (m.wire_scalar_le z hn (logSize h)).trans le

/-- Move the transvection back to the actual representatives.
The reversed order compared with the label identity is essential
for the two orientations of [A, §G.7]. -/
theorem wireShear {x : I → ComplexBandFamily B t Unit} {a : I → ComplexBand B t Unit}
    (hx : ∀ i, (x i).Shows (a i)) {i j : I} (ne : i ≠ j)
    (m : (a i).Maxwell) (le : a i ≤ a j)
    (z : α → ℂ) (c : ℝ) (h : ∀ᶠ k in B.U, ‖z k‖ ≤ c) :
    (BandFamily.cfamily x).Shows (cfamily a) ∧
    ((BandFamily.cfamily x).wire (fun k => Matrix.transvection j i (z k))).Shows (cfamily a) := by
  have showAll := BandFamily.Shows.cfamily hx
  have sh := showAll.wire (g := fun k => Matrix.transvection j i (z k))
    (.of_forall fun k => unit_tv ne.symm (z k))
  rw [fixed ne m le z c h] at sh
  exact ⟨showAll, sh⟩

end
end SectionConjecture.LogBound.GridOrientations
