import SectionConjecture.LogBound.TorusCovariance.Gate
import SectionConjecture.LogBound.TorusActions.Copies

/-!
# Recover the path marks from the scalar transport

Extract the two simultaneous root choices from [S],
`FourierFrames.Mark`, over one endpoint.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open Equiv (Perm)
open PowerSeries

variable {s : Shape} {c : s.Code} {i : s.Q} {n : ℕ} [NeZero n]
  {m : Type} [Fintype m] [DecidableEq m]
  (p : GL s.Wire (ZMod n) →* Perm m)
  {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)

open TorusActions
variable {ζ' : ℂ} {χ : (ZMod n)ˣ} {d : s.Q → ZMod n}
  {a a' : EndpointRoots s c i n} (h : Mark ζ ζ' χ d a a')

/-- The marked variable roots are units. -/
def units (ha : a.Good ζ) (j : s.Q) : ℂˣ := Units.mk0 (a.r j) (ha.r_ne j)

/-- The system of variables at this endpoint. -/
def base (ha : a.Good ζ) (j : s.Q) : ℂˣ := units ha j ^ n

/-- Use the pinned unmodified roots on the path side as well. -/
def original (ha : a.Good ζ) : Endpoint n (base ha) where
  ζ := (hζ.isUnit (NeZero.ne n)).unit
  primitive := IsPrimitiveRoot.coe_units_iff.mp hζ
  r := units ha
  power _ := rfl

/-- Both markings lie over the very same endpoint of the polylog gate. -/
def changed : Endpoint n (base h.old) where
  ζ := ((show IsPrimitiveRoot ζ' n from
    h.gen.symm ▸ powVal_primitive hζ χ).isUnit (NeZero.ne n)).unit
  primitive := IsPrimitiveRoot.coe_units_iff.mp (show IsPrimitiveRoot ζ' n from
    h.gen.symm ▸ powVal_primitive hζ χ)
  r := units h.newStay
  power j := by
    apply Units.ext
    rw [base, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact h.r_N hζ j

/-- Recover the actual generator change. -/
theorem ratio_eq : (original hζ h.old).ratio (changed hζ h) = χ := by
  apply Units.ext
  apply (original hζ h.old).faithful
  rw [← Endpoint.generator]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact h.gen

/-- The displacement agrees with the marking in [S], including its sign. -/
theorem offsets_eq : (original hζ h.old).offsets (changed hζ h) = d := by
  funext j
  apply (original hζ h.old).faithful
  apply mul_left_cancel (a := (original hζ h.old).r j)
  rw [← Endpoint.root, mul_comm]
  apply Units.ext
  rw [Units.val_mul, Units.val_pow_eq_pow_val]
  exact h.r j

end
end SectionConjecture.LogBound.TorusCovariance
