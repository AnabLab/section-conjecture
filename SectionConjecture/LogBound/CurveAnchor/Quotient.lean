import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CyclotomicConjugation

/-!
# Arithmetic transport on inertia coinvariants

Choose a marked ray at each marking of a section of the face.
Cyclotomic conjugation of inverse inertia gives descent on arbitrary
routes. It suffices to know the marking relations on sails and docks.
The splitting used to write the transport is immaterial.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection
open CyclotomicConjugation
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink
local notation "K" => ℚ_[2]

variable {n m : Type} [DecidableEq n] [Fintype n] [Fintype m]

section
variable [DecidableEq m]

private lemma range_lift {a b c : Type} [Fintype a]
    (M : Matrix b a K) (B : Matrix b c K)
    (h : ∀ j, (fun k => B k j) ∈ LinearMap.range M.mulVecLin) :
    ∃ A, M * A = B := by
  choose v hv using h
  exact ⟨Matrix.of fun i j => v j i, Matrix.ext fun i j => congrFun (hv j) i⟩

/-- A surjective projection with the coinvariant kernel supplies
both auxiliary matrices for descent. Choose them column by column. -/
theorem splitting (q : Matrix m n K) (M : Matrix n n K)
    (hs : Function.Surjective q.mulVec)
    (hk : LinearMap.ker q.mulVecLin = LinearMap.range (M - 1).mulVecLin) :
    ∃ (i : Matrix n m K) (A : Matrix n n K),
      q * i = 1 ∧ q * M = q ∧ 1 - i * q = (M - 1) * A := by
  obtain ⟨i, hi⟩ := range_lift q (1 : Matrix m m K) fun j => hs _
  have fix : q * M = q := by
    rw [← sub_eq_zero, show q * M - q = q * (M - 1) by rw [Matrix.mul_sub, Matrix.mul_one]]
    ext a j
    have hc : (fun k => (M - 1) k j) ∈ LinearMap.ker q.mulVecLin := by
      rw [hk]
      exact ⟨fun k => (1 : Matrix n n K) k j, congrFun
        (congrArg Matrix.transpose (Matrix.mul_one (M - 1))) j⟩
    exact congrFun (LinearMap.mem_ker.mp hc) a
  have h : q * (1 - i * q) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hi, Matrix.one_mul, sub_self]
  obtain ⟨A, ha⟩ := range_lift (M - 1) (1 - i * q) fun j => by
    rw [← hk]
    exact LinearMap.mem_ker.mpr (congrFun (congrArg Matrix.transpose h) j)
  exact ⟨i, A, hi, fix, ha.symm⟩

end
omit [Fintype m] in
/-- Passing to the limit in the cyclotomic conjugation relation
keeps every row fixed by inverse inertia. -/
lemma fixed {c : K} {T M M' : Matrix n n K} (sc : Scale c T M M')
    (q' : Matrix m n K) (h : q' * M' = q') :
    q' * T * M = q' * T := by
  obtain ⟨k, -, ht⟩ := sc
  have pow (j : ℕ) : q' * M'^j = q' := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← Matrix.mul_assoc, ih, h]
  rw [Matrix.mul_assoc]
  have con : Continuous (fun Z : Matrix n n K => q' * Z) := by fun_prop
  refine tendsto_nhds_unique ((con.tendsto (T * M)).comp ht) ?_
  refine tendsto_const_nhds.congr fun i => ?_
  change q' * T = q' * (M' ^ k i * T)
  rw [← Matrix.mul_assoc, pow]

/-- Kill the correction term to the splitting using inverse inertia. -/
lemma descends {c : K} {T M M' : Matrix n n K} (sc : Scale c T M M')
    (q q' : Matrix m n K) (i : Matrix n m K) (A : Matrix n n K)
    (h : q' * M' = q') (dec : 1 - i * q = (M - 1) * A) :
    (q' * T * i) * q = q' * T := by
  have aux : q' * T * (1 - i * q) = 0 := by
    rw [dec, ← Matrix.mul_assoc, Matrix.mul_sub, fixed sc q' h, Matrix.mul_one,
      sub_self, Matrix.zero_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at aux
  rw [Matrix.mul_assoc, ← aux]

section
variable [Tangent.Current] {H J : Hall} {x y : H.Pt}
    {E : Tangent.Edge H.A J.A}
    (a : MarkedRay J E x.toRingHom) (b : MarkedRay J E y.toRingHom) (r : H.Route x y)

/-- Descent on the section for each individual arithmetic route. -/
lemma quotient_ar (V : ArithmeticSystem 2 J n)
    (q q' : Matrix m n K) (i : Matrix n m K) (A : Matrix n n K)
    (h : q' * (V.tr _ _ b.inertia)⁻¹.val = q')
    (dec : 1 - i * q = ((V.tr _ _ a.inertia)⁻¹.val - 1) * A) :
    (q' * (V.tr _ _ (a.up b r)).val * i) * q = q' * (V.tr _ _ (a.up b r)).val :=
  descends (scales a b r V) q q' i A h dec

end

open OAI.NumberTheory.Transcendence.Curves.Paths
variable [Tangent.Current] [DecidableEq m] {H J : Hall} {E : Tangent.Edge H.A J.A}
    {V : ArithmeticSystem 2 J n}

/-- Data on the section. The two path identities are only for Betti paths. -/
structure Rays (E : Tangent.Edge H.A J.A) (V : ArithmeticSystem 2 J n) (m : Type)
    [DecidableEq m] [Fintype m] where
  a (s : H.Mark) : MarkedRay J E (H.loc s).toRingHom
  q : H.Mark → Matrix m n K
  i : H.Mark → Matrix n m K
  A : H.Mark → Matrix n n K
  right (s) : q s * i s = 1
  fix (s) : q s * (V.tr _ _ (a s).inertia)⁻¹.val = q s
  dec (s) : 1 - i s * q s = ((V.tr _ _ (a s).inertia)⁻¹.val - 1) * A s
  shift (s t : H.Mark) (e : H.loc s = H.loc t) : GL m ℚ
  sail (s t : H.Mark) (p : Path.Homotopic.Quotient s t) :
    q t * (V.tr _ _ ((a s).up (a t) (H.sail (p.map H.loc)))).val = q s
  dock (s t : H.Mark) (e : H.loc s = H.loc t) :
    q t * (V.tr _ _ ((a s).up (a t) (H.dock e))).val =
      (GeneralLinearGroup.map (algebraMap ℚ K) (shift s t e)).val * q s

namespace Rays
variable (d : Rays E V m)

/-- Transport a lift and project it at the other end. -/
def tr (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) : Matrix m m K :=
  d.q t * (V.tr _ _ ((d.a s).up (d.a t) r)).val * d.i s

/-- Intertwining on all routes in the section. -/
lemma ar (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    d.tr s t r * d.q s = d.q t * (V.tr _ _ ((d.a s).up (d.a t) r)).val :=
  quotient_ar (d.a s) (d.a t) r V _ _ _ _ (d.fix t) (d.dec s)

/-- Any matrix satisfying the intertwining equation agrees with
the transport. In particular, the right inverse can be chosen freely. -/
lemma unique (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) {L : Matrix m m K}
    (h : L * d.q s = d.q t * (V.tr _ _ ((d.a s).up (d.a t) r)).val) :
    L = d.tr s t r := by
  unfold tr
  rw [← h, Matrix.mul_assoc, d.right, Matrix.mul_one]

private lemma refl (s : H.Mark) : d.tr s s (.refl _) = 1 := by
  unfold tr MarkedRay.up
  erw [E.up_refl (d.a s).runs, V.tr_refl, Units.val_one, Matrix.mul_one, d.right]

private lemma trans (s t u : H.Mark) (r : H.Route (H.loc s) (H.loc t))
    (v : H.Route (H.loc t) (H.loc u)) : d.tr s u (r.trans v) = d.tr t u v * d.tr s t r := by
  have e : (d.a s).up (d.a u) (r.trans v) =
      ((d.a s).up (d.a t) r).trans ((d.a t).up (d.a u) v) :=
    E.up_trans _ _ _ r v
  conv => rhs; arg 2; unfold tr
  conv => lhs; unfold tr
  erw [e, V.tr_trans, Units.val_mul, ← Matrix.mul_assoc, ← d.ar t u v]
  simp only [Matrix.mul_assoc]

private def gate (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) : GL m K where
  val := d.tr s t r
  inv := d.tr t s r.symm
  val_inv := by rw [← d.trans, Site.FPath.symm_trans, d.refl]
  inv_val := by rw [← d.trans, Site.FPath.trans_symm, d.refl]

private lemma cont (s t : H.Mark) : Continuous (d.gate s t) := by
  have h : Continuous (fun r : H.Route (H.loc s) (H.loc t) =>
      V.tr _ _ ((d.a s).up (d.a t) r)) :=
    (V.continuous_tr _ _).comp (E.continuous_up _ _)
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (continuous_const.matrix_mul (Units.continuous_val.comp h)).matrix_mul
      continuous_const
  · change Continuous (fun r : H.Route (H.loc s) (H.loc t) =>
      d.q s * (V.tr _ _ ((d.a t).up (d.a s) r.symm)).val * d.i t)
    have e (r : H.Route (H.loc s) (H.loc t)) :
        (d.a t).up (d.a s) r.symm = ((d.a s).up (d.a t) r).symm := E.up_symm _ _ r
    simp_rw [e, V.tr_symm]
    exact (continuous_const.matrix_mul (Units.continuous_val.comp
      (continuous_inv.comp h))).matrix_mul continuous_const

/-- The descended dyadic system on the section. -/
def system : ArithmeticSystem 2 H m where
  tr := d.gate
  shift := d.shift
  continuous_tr := d.cont
  tr_trans s t u r v := Units.ext (d.trans s t u r v)
  tr_sail s t p := by
    apply Units.ext
    change d.tr _ _ _ = 1
    unfold tr
    rw [d.sail, d.right]
  tr_dock s t e := by
    apply Units.ext
    change d.tr _ _ _ = _
    unfold tr
    rw [d.dock, Matrix.mul_assoc, d.right, Matrix.mul_one]

/-- Use this equality for the arithmetic leg through the section. -/
lemma system_ar (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    (d.system.tr s t r).val * d.q s =
      d.q t * (V.tr _ _ ((d.a s).up (d.a t) r)).val :=
  d.ar s t r

end Rays

end SectionConjecture.LogBound.CurveAnchor
