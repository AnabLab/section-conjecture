import SectionConjecture.LogBound.CurveAnchor.PathShift
import SectionConjecture.LogBound.CurveAnchor.Difference
import SectionConjecture.LogBound.CurveAnchor.Through

/-!
# The relative transport of two Legendre factors

On the common chart multiply the corrected transport by the unipotent
with parameter the Kummer shift. The new matrices still compose by the
cyclotomic scaling law, and are trivial on every analytic path. Hence
any two images of a given arithmetic route have equal new matrices.
This argument needs no separate boundary section.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre.Endpoint

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily PeriodLemmas.Kummer Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {D U : Hall} {e : Edge D.A U.A} {f : Pass U (line E).H} {s t v : D.Pt}
    {V : Panel 2 (line E).H Ix} {F : Frame V} {C : Coordinate e f}

private lemma shear (F : Frame V) (a b : ℚ_[2]) :
    (1 + a • F.N₂) * (1 + b • F.N₂) = 1 + (a+b) • F.N₂ := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, F.square_N₂, smul_zero, add_zero, add_smul, add_assoc, add_comm (b • F.N₂)]

variable [Current]
    (P : Endpoint C F s) (Q : Endpoint C F t) (R : Endpoint C F v)

/-- Removing the Kummer action leaves a transport that is
trivial on the analytic legs. -/
def untwist (r : D.Route s t) : Square ℚ_[2] := (1 + P.κ Q r • F.N₂) * (P.tr Q r).val

lemma continuous_untwist : Continuous (P.untwist Q) :=
  (continuous_const.add ((P.continuous_κ Q).smul continuous_const)).matrix_mul
    (Units.continuous_val.comp (P.continuous_tr Q))

lemma untwist_sail (p : Curves.πpath s t) : P.untwist Q (D.sail p) = 1 := by
  rw [untwist, P.tr_sail, sub_eq_add_neg, ← neg_smul, shear,
    add_neg_cancel, zero_smul, add_zero]

private lemma commute (r : D.Route s t) (a : ℚ_[2]) :
    (P.tr Q r).val * (1 + a • F.N₂) =
      (1 + (((D.chi 2 r).val : ℚ_[2]) * a) • F.N₂) * (P.tr Q r).val := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, P.cyclo,
    Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, smul_smul, mul_comm a]

lemma untwist_trans (r : D.Route s t) (q : D.Route t v) :
    P.untwist R (r.trans q) = Q.untwist R q * P.untwist Q r := by
  rw [untwist, untwist, untwist, P.κ_trans Q R, P.tr_trans Q R, Units.val_mul,
    ← shear F, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Q.tr R q).val _,
    ← commute, Matrix.mul_assoc, Matrix.mul_assoc]

variable {H : Hall} {x y : H.Pt} {o w : D.Pt}
    (A : Endpoint C F o) (B : Endpoint C F w)

/-- The two face maps have the same transport after removing
the respective shifts, even with different images of the endpoints. -/
theorem untwist_eq (g j : Hom H D) (gx : g.pt x = s) (gy : g.pt y = t)
    (jx : j.pt x = o) (jy : j.pt y = w) (r : H.Route x y) :
    P.untwist Q (g.send gx gy r) = A.untwist B (j.send jx jy r) := by
  apply all_routes g j gx gy jx jy r (fun z => P.untwist Q z = A.untwist B (j.send jx jy r))
    (isClosed_eq (P.continuous_untwist Q) continuous_const)
  intro p q
  rw [P.untwist_trans A Q, A.untwist_trans B Q, P.untwist_sail, B.untwist_sail,
    Matrix.one_mul, Matrix.mul_one]

/-- Only the difference of Kummer shifts survives in the relative
transport. This holds on the full arithmetic route space. -/
theorem relative (g j : Hom H D) (gx : g.pt x = s) (gy : g.pt y = t)
    (jx : j.pt x = o) (jy : j.pt y = w) (r : H.Route x y) :
    (P.tr Q (g.send gx gy r)).val =
      (1 - (P.κ Q (g.send gx gy r) - A.κ B (j.send jx jy r)) • F.N₂) *
      (A.tr B (j.send jx jy r)).val := by
  have he := P.untwist_eq Q A B g j gx gy jx jy r
  have h := congrArg (fun M => (1 + (-P.κ Q (g.send gx gy r)) • F.N₂) * M) he
  unfold untwist at h
  rw [← Matrix.mul_assoc, shear, neg_add_cancel, zero_smul, add_zero, Matrix.one_mul,
    ← Matrix.mul_assoc, shear, neg_add_eq_sub, ← neg_sub, neg_smul, ← sub_eq_add_neg] at h
  exact h

/-- The two face units differ by y and the endpoint logarithms
by the prescribed logs of y. This is the relative matrix needed
for the trace quotient of the Hom. -/
theorem relative_unit (g j : Hom H D) (gx : g.pt x = s) (gy : g.pt y = t)
    (jx : j.pt x = o) (jy : j.pt y = w) (u : H.Aˣ) (hu : g.ψ C.unitD = j.ψ C.unitD * u)
    (a b : ℂ) (ha : Complex.exp a = x u) (hb : Complex.exp b = y u)
    (hP : P.log = A.log + a) (hQ : Q.log = B.log + b) (r : H.Route x y) :
    (P.tr Q (g.send gx gy r)).val =
      (1 - (shift 2 u a b r : ℚ_[2]) • F.N₂) * (A.tr B (j.send jx jy r)).val := by
  rw [P.relative Q A B g j gx gy jx jy, κ, κ, hP, hQ,
    shift_difference g j gx gy jx jy C.unitD u hu A.exp B.exp ha hb]

end SectionConjecture.LogBound.CurveAnchor.Legendre.Endpoint
