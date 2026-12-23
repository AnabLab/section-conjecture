import SectionConjecture.LogBound.ValuedScan.Volumes
import SectionConjecture.LogBound.Flags.Windows

/-!
# Contraction over all valued windows

Equations (21.4), (22.1), and the passage from Lemma 22.1
(`lem:compile5`) to the readings. The factor `P` in the sum of
the real volumes comes solely from the change of normalization.
The [S] flag inequality then controls the entire vector of errors.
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

open Schanuel.Window

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {P : ℕ} [NeZero P] (p : Fin P) (m : ι → ℕ) [∀ i, NeZero (m i)] (X : Reg ι)

variable [ValuedLatticeLaws] {m X}
  (x y : ValuedOriginComponent W ((belt P m).prod X))

/-- Expose the existing valued origin instance on a product.
Typeclass search unfolds the register projection before it can infer the register. -/
scoped instance productOrigin (W : ValuedEnvironment ι) (R S : Reg ι) :
    IsOrigin (originₚ W (R.prod S)) :=
  (fun T : Reg ι => (inferInstance : IsOrigin (originₚ W T))) (R.prod S)

/-- Monotonicity of a single window. -/
theorem monotone : Monotone (scan (W := W) (m := m) (X := X) p) := by
  intro x y h
  exact Component.val_le.mp (ValuedLattice.rescale_mono
    (ValuedLattice.push_mono (ValuedLattice.pull_mono (Component.val_le.mpr h) ..) ..) _)

/-- The threshold acts uniformly on the present. -/
theorem map_shift (s : ℝ) : scan p (shift x s) = shift (scan p x) s := by
  apply Component.ext
  rw [scan_val, Component.val_shift, Component.val_shift, scan_val, ValuedGain.present,
    ValuedLattice.pull_shift, ValuedLattice.push_shift, ValuedLattice.rescale_shift]
  rfl

/-- The real volume in the present is the value of the original piece times `P`. -/
theorem scale :
    algebraMap ℝ (RealGerm W.U) (vol (scan p x)) =
      algebraMap ℝ (RealGerm W.U) P * vol (piece p x.val) := by
  rw [← liftH_ht W.U, Component.liftH_vol, scan_val]
  exact ValuedGain.vol_scale (.of_forall (ratio m X P)) _

/-- The sum of the real volumes is `P` times the full-register volume. -/
theorem volume : ∑ j : Fin P, vol (scan j x) = P * vol x := by
  rw [← liftH_inj (H := RealGerm W.U), liftH_ht, liftH_ht, map_sum]
  simp_rw [scale]
  rw [← Finset.mul_sum, total, map_mul, ← liftH_ht W.U (vol x), Component.liftH_vol]

/-- The valued scan satisfies the three flag laws of [S]. -/
theorem flag :
    Window.Flag (fun j : Fin P => scan (W := W) (m := m) (X := X) j) where
  mono j := monotone j
  map_shift j := map_shift j
  vol_sum z := volume z

/-- The exact mean-square estimate, with both endpoints included. -/
theorem meanSq_le :
    Flags.meanSq (fun j : Fin P => dist (scan j x) (scan j y)) ≤ dist x y ^ 2 := by
  have h := (flag (P := P) (m := m) (W := W) (X := X)).dist_sum_le x y
  rw [Flags.meanSq, ← Finset.mul_sum]
  exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos P))).mpr h

end
end SectionConjecture.LogBound.ValuedScan
