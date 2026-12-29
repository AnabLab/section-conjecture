import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Conjugacy

/-!
# Transport in new bases at the ends of marked rays

Use one rational change of basis per ray. The cocycle and topology
then let us compare the dyadic limits of powers of inertia with
the conjugate of inertia at a different endpoint.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Matrix

variable {D U : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {e : Edge D.A U.A} {x y z : D.Pt}

/-- The change B is from the given marking to the desired basis. -/
structure Corrected (e : Edge D.A U.A) (n : Type) [Fintype n] [DecidableEq n] (x : D.Pt) where
  a : MarkedRay U e x.toRingHom
  B : GL n ℚ

namespace Corrected

variable (V : ArithmeticSystem 2 U n)
    (P : Corrected e n x) (Q : Corrected e n y) (R : Corrected e n z)

local notation "ι" => GeneralLinearGroup.map (n := n) (algebraMap ℚ ℚ_[2])

/-- The open endpoint. -/
abbrev mark := P.a.lift 1

/-- Change basis at the two ends of an arbitrary route in the open. -/
def along (r : U.Route (U.loc P.mark) (U.loc Q.mark)) : GL n ℚ_[2] :=
  ι Q.B * V.tr P.mark Q.mark r * (ι P.B)⁻¹

lemma continuous_along : Continuous (along V P Q) :=
  (continuous_const.mul (V.continuous_tr _ _)).mul continuous_const

lemma along_refl : along V P P (.refl _) = 1 := by
  rw [along, V.tr_refl, mul_one, mul_inv_cancel]

lemma along_trans (r : U.Route (U.loc P.mark) (U.loc Q.mark))
    (s : U.Route (U.loc Q.mark) (U.loc R.mark)) :
    along V P R (r.trans s) = along V Q R s * along V P Q r := by
  rw [along, along, along, V.tr_trans _ Q.mark _]
  simp only [mul_assoc, inv_mul_cancel_left]

lemma along_symm (r : U.Route (U.loc P.mark) (U.loc Q.mark)) :
    along V Q P r.symm = (along V P Q r)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← along_trans V P Q P, Site.FPath.trans_symm, along_refl]

lemma along_pow (r : U.Route (U.loc P.mark) (U.loc P.mark)) (k : ℕ) :
    along V P P (r ^ k) = along V P P r ^ k :=
  let g : U.Route (U.loc P.mark) (U.loc P.mark) →* GL n ℚ_[2] :=
    ⟨⟨along V P P, along_refl V P⟩, fun r s => along_trans V P P P s r⟩
  map_pow g r k

variable [Current]

/-- Boundary transport in the corrected bases. -/
def tr (r : D.Route x y) : GL n ℚ_[2] := along V P Q (P.a.up Q.a r)

lemma continuous_tr : Continuous (tr V P Q) :=
  (continuous_along V P Q).comp (e.continuous_up P.a.runs Q.a.runs)

lemma tr_trans (r : D.Route x y) (s : D.Route y z) :
    tr V P R (r.trans s) = tr V Q R s * tr V P Q r := by
  unfold tr MarkedRay.up
  erw [e.up_trans P.a.runs Q.a.runs R.a.runs, along_trans V P Q R]
  rfl

/-- The inertia operator expressed in the corrected basis. -/
def loop := along V P P P.a.inertia

open Filter
open scoped Topology Matrix.Norms.Elementwise

omit [Current] in
private lemma powers (N : Matrix n n ℚ_[2]) (hn : N * N = 0) (k : ℕ) :
    (1 - N)^k = 1 - (k : ℚ_[2]) • N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, sub_mul, one_mul, Matrix.smul_mul, mul_sub, mul_one, hn, sub_zero,
      Nat.cast_succ, add_smul, one_smul, add_comm _ N, ← sub_add_eq_sub_sub]

/-- A square-zero corrected inertia residue is multiplied by the
cyclotomic character under any arithmetic route. The approximation
by natural powers is OAI's tangential conjugacy theorem. -/
theorem cyclo (r : D.Route x y) (N : Matrix n n ℚ_[2]) (hn : N * N = 0)
    (hP : (loop V P).val = 1 - N) (hQ : (loop V Q).val = 1 - N) :
    (tr V P Q r).val * N =
      ((D.chi 2 r).val : ℚ_[2]) • (N * (tr V P Q r).val) := by
  obtain ⟨k, hk, ht⟩ := Edge.conjugate_inertia 2 (H := D) (J := U) P.a.runs Q.a.runs r
  let g := tr V P Q r
  let w := P.a.up Q.a r
  let u : U.Route (U.loc Q.mark) (U.loc Q.mark) := w.symm.trans (P.a.inertia.trans w)
  have conj : along V Q Q u = g * loop V P * g⁻¹ := by
    unfold u
    rw [along_trans V Q P Q, along_trans V P P Q, along_symm]
    rfl
  let f (i : ℕ) := (along V Q Q (Q.a.inertia ^ k i)).val
  have h₁ : Tendsto f atTop (𝓝 (g.val * (1 - N) * g⁻¹.val)) := by
    rw [← hP, ← Units.val_mul, ← Units.val_mul, ← conj]
    exact ((Units.continuous_val.comp (continuous_along V Q Q)).tendsto u).comp
      (show Tendsto (fun i => Q.a.inertia ^ k i) atTop (𝓝 u) from ht)
  let χ : ℚ_[2] := (D.chi 2 r).val
  have h₂ : Tendsto f atTop (𝓝 (1 - χ • N)) := by
    have h : Tendsto (fun i => (k i : ℚ_[2])) atTop (𝓝 χ) :=
      (continuous_subtype_val.tendsto _).comp hk
    apply (tendsto_const_nhds.sub (h.smul_const N)).congr
    intro i
    unfold f
    rw [along_pow, Units.val_pow_eq_pow_val, show (along V Q Q Q.a.inertia).val = 1 - N from hQ,
      powers N hn]
  have h := congrArg (fun M => M * g.val) (tendsto_nhds_unique h₁ h₂)
  change g.val * N = χ • (N * g.val)
  simpa only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.one_mul, Matrix.smul_mul, sub_right_inj] using h

end Corrected
end SectionConjecture.LogBound.CurveAnchor
