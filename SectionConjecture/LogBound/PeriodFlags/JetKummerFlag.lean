import SectionConjecture.LogBound.PeriodFlags.JetWeights
import SectionConjecture.LogBound.PeriodFlags.IntegralStep
import SectionConjecture.LogBound.JointPlan.Centres.Dormant
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags

/-!
# The ordinary Kummer polynomial flag in centred coordinates

The common path is in de Rham degree zero, and all the loops have degree one.
The signed product represents the path by minus one, so its period substitution
is X ↦ τX − z. Recentering at z/τ leaves the diagonal substitution X ↦ τX.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open FlagInterpolation KummerPanel Matrix ProductRelations
open scoped Kronecker

variable {H : Hall} {h d : ℕ}

private lemma eval_rational_frame {I J : Type} (v : H.Mark) (A : Matrix I J ℚ) :
    (A.map (algebraMap ℚ H.A)).map (H.eval v) = A.map (algebraMap ℚ ℂ) := by
  rw [Matrix.map_map, ← RingHom.coe_comp,
    Subsingleton.elim ((H.eval v).comp (algebraMap ℚ H.A)) (algebraMap ℚ ℂ)]

private lemma period_step (z : ℂ) (k : ℤ) (x : Fin 2 → ℂ) :
    (periodGL z).val *ᵥ x ∈ kF z k ↔
      ∀ p : Fin 2, (if p = 0 then (1 : ℤ) else 0) < k → x p = 0 := by
  rcases le_or_gt k 0 with hk | hk
  · rw [kF_of_nonpos hk]
    exact ⟨fun _ p hp => by split at hp <;> omega, fun _ => trivial⟩
  rcases eq_or_lt_of_le (show 1 ≤ k by omega) with h1 | h1
  · subst k
    rw [mulVec_periodGL, kF_one, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      have h0 : a * tatePeriod = tatePeriod * x 0 := congrFun ha 0
      have h1 : a * z = z * x 0 + x 1 := congrFun ha 1
      have e : a = x 0 := mul_right_cancel₀ tatePeriod_ne_zero (h0.trans (mul_comm _ _))
      rw [e, mul_comm] at h1
      intro p hp
      fin_cases p
      · simp at hp
      · exact add_left_cancel (show z * x 0 + x 1 = z * x 0 + 0 by rw [← h1, add_zero])
    · intro hx
      have h : x 1 = 0 := hx 1 (by decide)
      refine ⟨x 0, ?_⟩
      funext p
      fin_cases p <;> simp [h, mul_comm]
  · rw [kF_of_two_le (by omega), Submodule.mem_bot]
    constructor
    · intro he p _
      have hx : x = 0 := by
        rw [← gl_inv_mulVec_cancel (periodGL z) x, he, Matrix.mulVec_zero]
      exact congrFun hx p
    · intro he
      have hx : x = 0 := funext fun p => he p (by split <;> omega)
      rw [hx, Matrix.mulVec_zero]

set_option maxHeartbeats 400000 in
/-- Strictness in de Rham coordinates for a jointly surjective family
of arrows in the same rational frame on both sides. -/
private theorem joint_drape {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] [DecidableEq J]
    (M : L → MHS J) (B : MHS I) (Q : L → GL J ℂ) (R : GL I ℂ)
    (T : Matrix I (L × J) ℂ) (D : L → Matrix I J ℂ)
    (hom : ∀ j, (M j).IsHom B (D j)) (onto : Function.Surjective T.mulVec)
    (columns : ∀ x, T.mulVecLin x = ∑ j, (D j).mulVecLin (fun p => x (j, p)))
    (comm : ∀ j, R.val * D j = D j * (Q j).val)
    (k : ℤ) (S : Submodule ℂ (L × J → ℂ))
    (steps : ∀ x, x ∈ S ↔ ∀ j, (Q j).val *ᵥ (fun p => x (j, p)) ∈ (M j).F k) :
    glSub R⁻¹ (B.F k) = S.map T.mulVecLin := by
  rw [glSub_inv, OrderIso.symm_apply_eq, glSub_eq_map]
  have square (x : L × J → ℂ) : R.val.mulVecLin (T.mulVecLin x) =
      ∑ j, (D j).mulVecLin ((Q j).val *ᵥ (fun p => x (j, p))) := by
    rw [columns, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, comm]
  apply le_antisymm
  · rw [B.F_eq]
    refine DirectSum.part_le fun i hi b hb => ?_
    obtain ⟨x, hx⟩ := onto b
    change T.mulVecLin x = b at hx
    let t (j : L) := (M j).internal.proj i (fun p => x (j, p))
    let y (a : L × J) := ((Q a.1)⁻¹.val *ᵥ t a.1) a.2
    have hy (j : L) : (Q j).val *ᵥ (fun p => y (j, p)) = t j :=
      gl_mulVec_inv_cancel (Q j) (t j)
    refine ⟨T.mulVecLin y, ⟨y, (steps y).mpr (fun j => ?_), rfl⟩, ?_⟩
    · rw [hy]
      exact (M j).opposed.antiF hi
        ((M j).piece_le_F i ((M j).internal.proj_mem i (fun p => x (j, p))))
    · rw [square]
      calc
        _ = B.internal.proj i (T.mulVecLin x) := by
          rw [columns, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hy]
          exact ((M j).internal.proj_natural B.internal (hom j).map_piece i
            (fun p => x (j, p))).symm
        _ = b := by rw [hx, B.internal.proj_same hb]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [square]
    exact Submodule.sum_mem _ fun j _ => (hom j).map_F k ⟨_, (steps x).mp hx j, rfl⟩

variable {B : Panel 2 H (Unit ⊕ Fin h)}
    {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)}

set_option maxHeartbeats 400000 in
/-- In de Rham coordinates the boundary letter has degree zero and the
coordinate logarithms have degree one. -/
theorem CommonBoundary.drape (e : CommonBoundary hz B) (v : H.Mark) (k : ℤ) :
    B.drape v k = FlagInterpolation.std
      (Sum.elim (fun _ : Unit => (0 : ℤ)) (fun _ : Fin h => 1)) k := by
  let T := (torusTotal h).map (algebraMap ℚ ℂ)
  let D (j : Fin h) := (torusColumn j).map (algebraMap ℚ ℂ)
  let M (j : Fin h) := (kummerPanel (hz j)).fiber v
  let Q (j : Fin h) := periodGL (z j v)
  let u (a : Fin h × Fin 2) : ℤ := if a.2 = 0 then 1 else 0
  let w : Unit ⊕ Fin h → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)
  have onto : Function.Surjective T.mulVec :=
    ((torusTotal h).surjective_mulVec_map_iff (algebraMap ℚ ℂ)).mpr e.onto
  have same (i : Unit ⊕ Fin h) (a : Fin h × Fin 2) (ha : T i a ≠ 0) : w i = u a := by
    have hi : i = (if a.2 = 0 then Sum.inr a.1 else Sum.inl ()) := by
      by_contra hn
      exact ha (by simp [T, torusTotal, torusColumn, hn])
    rw [hi]
    by_cases h0 : a.2 = 0 <;> simp [w, u, h0]
  have col (j : Fin h) : (M j).IsHom (B.fiber v) (D j) ∧
      (B.P v).val * D j = D j * (Q j).val := by
    obtain ⟨f, hf, hd⟩ := e.arrow j
    have hm := f.morph v
    have hc := f.comm v
    rw [hf] at hm
    rw [hf, hd, eval_rational_frame] at hc
    exact ⟨hm, hc⟩
  have columns (x : Fin h × Fin 2 → ℂ) :
      T.mulVecLin x = ∑ j, (D j).mulVecLin (fun p => x (j, p)) := by
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, _root_.dotProduct, Finset.sum_apply,
      Fintype.sum_prod_type, T, D, torusTotal, Matrix.map_apply, Matrix.of_apply]
  have steps (x : Fin h × Fin 2 → ℂ) : x ∈ FlagInterpolation.std u k ↔
      ∀ j, (Q j).val *ᵥ (fun p => x (j, p)) ∈ (M j).F k := by
    rw [FlagInterpolation.mem_std, Prod.forall]
    exact forall_congr' fun j => (period_step (z j v) k (fun p => x (j, p))).symm
  exact (joint_drape M (B.fiber v) Q (B.P v) T D (fun j => (col j).1) onto columns
    (fun j => (col j).2) k _ steps).trans (map_std_of_surjective T w u onto same k)

variable {V : Panel 2 H (Request h d)}

set_option maxHeartbeats 400000 in
/-- The signed multiplication map is strict, and its nonzero entries
preserve total degree. Hence the polynomial flag is standard in the de Rham basis. -/
theorem PolynomialPower.drape (pow : PolynomialPower B d V) (v : H.Mark)
    (base : ∀ k, B.drape v k =
      std (Sum.elim (fun _ => 0) (fun _ => 1)) k) (k : ℤ) :
    V.drape v k = std (fun ν => (ν.degree : ℤ)) k := by
  induction pow generalizing k with
  | zero =>
    rw [Panel.drape, Panel.powers_P, neg_zero, zpow_zero, map_one]
    ext x
    rw [mem_glSub, inv_inv, Units.val_one, Matrix.one_mulVec, mem_std]
    change x ∈ stepF (Request h 0 → ℂ) (-0) k ↔ _
    have deg (ν : Request h 0) : ν.degree = 0 := Nat.eq_zero_of_le_zero ν.degree_le
    simp only [stepF, neg_zero, deg, Nat.cast_zero]
    split
    · exact ⟨fun _ _ h => by omega, fun _ => trivial⟩
    · rw [Submodule.mem_bot]
      exact ⟨fun e i _ => congrFun e i, fun f => funext fun i => f i (by omega)⟩
  | @succ m P Q prev f epi betti dr ih =>
    have onto : Function.Surjective ((productMatrix h m).map (algebraMap ℚ ℂ)).mulVec := by
      rw [← betti]
      exact (Matrix.surjective_mulVec_map_iff ..).mpr epi
    have e := f.strict v k
    rw [dr, eval_rational_frame, (mat_range_eq_top _).mpr onto, top_inf_eq] at e
    have tens : (P.tensor B).drape v k = std
        (fun r : Request h m × (Unit ⊕ Fin h) =>
          (r.1.degree : ℤ) + Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) r.2) k := by
      have hp : P.drape v = std (fun ν => (ν.degree : ℤ)) := funext ih
      have hb : B.drape v = std (Sum.elim (fun _ => 0) (fun _ => 1)) := funext base
      rw [Panel.tensor_drape, hp, hb]
      exact congrFun (tensor_std (k := ℂ) (fun ν : Request h m => (ν.degree : ℤ))
        (Sum.elim (fun _ : Unit => 0) (fun _ : Fin h => 1))) k
    rw [← e, tens]
    exact map_std_of_surjective _ _ _ onto (fun i j hne => by
      simpa using productMatrix_weight (-1) i j hne) k

open MvPolynomial JointPlan.Centres

set_option maxHeartbeats 400000 in
/-- The logarithm occurs in the boundary row of the period matrix.
The boundary represents minus one in the polynomial algebra. -/
theorem CommonBoundary.period_letter (e : CommonBoundary hz B) (v : H.Mark) :
    ∀ i, expandColumns (B.P v).val (letter ℂ h) i =
      aeval (fun j => C tatePeriod * X j - C (z j v)) (letter ℂ h i) := by
  have comm (j : Fin h) : (B.P v).val * (torusColumn j).map (algebraMap ℚ ℂ) =
      (torusColumn j).map (algebraMap ℚ ℂ) * (periodGL (z j v)).val := by
    obtain ⟨f, hf, hd⟩ := e.arrow j
    have hc := f.comm v
    rw [hf, hd, eval_rational_frame] at hc
    exact hc
  have path (i : Unit ⊕ Fin h) :
      (B.P v).val i (.inl ()) = if i = .inl () then 1 else 0 := by
    have ne : Nonempty (Fin h) := by
      by_contra he
      let : IsEmpty (Fin h) := not_nonempty_iff.mp he
      obtain ⟨x, hx⟩ := e.onto (fun _ => 1)
      have ht := congrFun hx (Sum.inl ())
      simp [Matrix.mulVec, dotProduct] at ht
    obtain ⟨j⟩ := ne
    have c := congrFun (congrFun (comm j) i) 1
    simpa [Matrix.mul_apply, torusColumn, Fin.sum_univ_two, apply_ite, mul_ite, ite_mul] using c
  have loop (j : Fin h) (i : Unit ⊕ Fin h) : (B.P v).val i (.inr j) =
      (if i = .inr j then tatePeriod else 0) + (if i = .inl () then z j v else 0) := by
    have c := congrFun (congrFun (comm j) i) 0
    rcases i with (⟨⟩ | l)
    · simpa [Matrix.mul_apply, torusColumn, Fin.sum_univ_two] using c
    · by_cases hl : l = j
      · subst l
        simpa [Matrix.mul_apply, torusColumn, Fin.sum_univ_two] using c
      · simpa [Matrix.mul_apply, torusColumn, Fin.sum_univ_two, hl] using c
  rintro (⟨⟩ | j)
  · simp [expandColumns, path, apply_ite, ite_mul, letter]
  · simp only [expandColumns, Fintype.sum_sum_type, Fintype.sum_unique, letter,
      mul_neg, mul_one, aeval_X]
    rw [Finset.sum_eq_single j]
    · simp [loop, sub_eq_add_neg, add_comm]
    · intro k _ hk
      simp [loop, hk]
    · simp

set_option maxHeartbeats 400000 in
private theorem period_columns (pow : PolynomialPower B d V) (v : H.Mark)
    (φ : Fin h → MvPolynomial (Fin h) ℂ)
    (letters : ∀ i, expandColumns (B.P v).val (letter ℂ h) i = aeval φ (letter ℂ h i)) :
    ∀ ν, expandColumns (V.P v).val (mono ℂ) ν = aeval φ (mono ℂ ν) := by
  induction pow with
  | zero =>
    rw [Panel.powers_P, neg_zero, zpow_zero, map_one, Units.val_one]
    exact expand_zero φ
  | @succ m P Q prev f epi betti dr ih =>
    have sq := f.comm v
    rw [betti, dr, eval_rational_frame, ← stepMatrix_rat, map_stepMatrix,
      Panel.tensor_P, glTens_val] at sq
    exact expand_succ _ _ _ sq φ ih letters

/-- A period substitution on the letters induces the same substitution
on the polynomial coefficients at every degree. -/
theorem PolynomialPower.period_polynomial (pow : PolynomialPower B d V) (v : H.Mark)
    (φ : Fin h → MvPolynomial (Fin h) ℂ)
    (letters : ∀ i, expandColumns (B.P v).val (letter ℂ h) i = aeval φ (letter ℂ h i))
    (x : Request h d → ℂ) :
    polynomial ((V.P v).val *ᵥ x) = aeval φ (polynomial x) := by
  have pol (a : Request h d → ℂ) : polynomial a = ∑ ν, a ν • mono ℂ ν := by
    unfold polynomial mono
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [pol, pol]
  exact expand_apply _ _ (period_columns pow v φ letters) x

/-- After recentering, a degree-n coefficient acquires the nonzero
Tate period to the n-th power. -/
private theorem centred_substitution (a : Fin h → ℂ) (x : Request h d → ℂ) :
    Extension.shift (fun j => a j / tatePeriod)
      (aeval (fun j => C tatePeriod * X j - C (a j)) (polynomial x)) =
        polynomial (fun ν => x ν * tatePeriod ^ ν.degree) := by
  have eq : (Extension.shift (fun j => a j / tatePeriod)).comp
      (aeval (fun j => C tatePeriod * X j - C (a j))) =
      aeval (fun j : Fin h => C tatePeriod * X j) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, Extension.shift, aeval_X, map_sub, map_mul, aeval_C,
      algebraMap_eq]
    rw [mul_add, ← map_mul, mul_div_cancel₀ _ tatePeriod_ne_zero, add_sub_cancel_right]
  rw [← AlgHom.comp_apply, eq, polynomial, map_sum, polynomial]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have deg : ∑ j ∈ (Finsupp.equivFunOnFinite.symm ν.exp).support,
      (Finsupp.equivFunOnFinite.symm ν.exp) j = ν.degree := by
    change (Finsupp.equivFunOnFinite.symm ν.exp).sum (fun _ n => n) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [Request.degree]
  rw [aeval_monomial, algebraMap_eq, monomial_eq, map_mul, map_pow]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    deg, mul_assoc]

set_option maxHeartbeats 400000 in
/-- The Kummer power has the centred Hodge flag, in its actual Betti basis. -/
theorem CommonBoundary.mem_polynomial_F (e : CommonBoundary hz B)
    (pow : PolynomialPower B d V) (v : H.Mark) (a : Fin h → ℂ)
    (ha : ∀ j, a j = z j v / tatePeriod) (k : ℤ) (x : Request h d → ℂ) :
    x ∈ (V.fiber v).F k ↔ ∀ ν : Request h d, (ν.degree : ℤ) < k →
      (Extension.shift a (polynomial x)).coeff (Finsupp.equivFunOnFinite.symm ν.exp) = 0 := by
  let w := (V.P v)⁻¹.val *ᵥ x
  have hw : (V.P v).val *ᵥ w = x := gl_mulVec_inv_cancel _ _
  have read : x ∈ (V.fiber v).F k ↔ w ∈ V.drape v k := by
    rw [Panel.drape, mem_glSub, inv_inv, hw]
  have recenter : Extension.shift a (polynomial x) =
      polynomial (fun ν => w ν * tatePeriod ^ ν.degree) := by
    rw [← hw, pow.period_polynomial v _ (e.period_letter v), funext ha]
    exact centred_substitution (fun j => z j v) w
  rw [read, pow.drape v (e.drape v), mem_std, recenter]
  simp only [coeff_polynomial, mul_eq_zero, pow_ne_zero _ tatePeriod_ne_zero, or_false]

end SectionConjecture.LogBound.PeriodFlags
