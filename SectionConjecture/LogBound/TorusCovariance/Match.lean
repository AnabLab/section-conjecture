import SectionConjecture.LogBound.TorusCovariance.Branch

/-!
# The marked sheet equality for actual small arguments

Apply the pinned branch uniqueness to both sets of roots using
the change in the selected generator.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open Equiv (Perm)
open PowerSeries

variable {s : Shape} {n : ℕ} [NeZero n]
  {m : Type} [Fintype m] [DecidableEq m]
  (p : GL s.Wire (ZMod n) →* Perm m)

open TorusActions
open OAI.NumberTheory.Transcendence.PolyAction

variable (v : AbsoluteValue ℂ ℝ)
  (c : s.Code) (i : s.Q) {y : s.Q → ℂˣ} (a : Endpoint n y)

variable (b : Endpoint n y)

/-- The pinned marking relation, including the sheet equality, follows
from the smallness of the original monomials. -/
theorem related (hv : Radicals.Tame n v) (h : Small v c i y) :
    Mark a.ζ.val b.ζ.val (a.ratio b) (a.offsets b) (actual v c i a) (actual v c i b) := by
  have ha := settled v c i a hv h
  have hb := settled v c i b hv h
  have hζ := IsPrimitiveRoot.coe_units_iff.mpr a.primitive
  have hζ' : b.ζ.val = a.ζ.val ^ (a.ratio b).val.val := by
    rw [a.generator b, Units.val_pow_eq_pow_val]
  have hr (q : s.Q) : (b.r q).val =
      a.ζ.val ^ (a.offsets b q).val * (a.r q).val := by
    rw [a.root b, Units.val_mul, Units.val_pow_eq_pow_val, mul_comm]
  refine ⟨ha.good, hb.good, hζ', hr, ?_⟩
  intro j
  apply (hb.branch j).unique
  have he : rise b.ζ.val (actual v c i b).r j =
      rise a.ζ.val (actual v c i a).r (s.relabel c i (a.ratio b) (a.offsets b) j) := by
    change rise b.ζ.val (fun q => (b.r q).val) j = _
    rw [hζ']
    exact congrArg Neg.neg (relabel_mono (A := ℂ) hζ (a.ratio b) (a.offsets b) j
      (v := fun q => (a.r q).val) (v' := fun q => (b.r q).val) hr)
  rw [he]
  exact ha.branch _

end
end SectionConjecture.LogBound.TorusCovariance
