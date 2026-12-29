import SectionConjecture.LogBound.PlaneAnchor.PencilCentre
import SectionConjecture.LogBound.PlaneAnchor.AxisAgreement
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Common tangent data for the nodal charts

The quadratic coefficients on the face agree as functions in both fibre
coordinates. Their values at the origin are determined by the Hessian.
Thus a single choice of root at the labelled node works for every free
coefficient and every choice of the nearby critical section.

## Two local tests on a plane curve with ordinary double points

For descent on the central fibre, we prove the square test and construct a
transverse parameter. The statement and proof sketch are due to oai-miner
in #5310, for Prefix II of #3672 and #2920.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Pencil

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
  {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {g : G}

/-- On the face the higher vertical terms are common as well as the tangent lines. -/
theorem Centre.second_face (C : F.Centre p a g) (T : F.Centre p a 0) (D : F.Nodal p a) :
    ∀ᶠ z in 𝓝 ((p, g), (0 : ℂ × ℂ)), ∀ v w,
      second C.translate ((z.1.1, z.1.2, 0), z.2) v w =
        second T.translate ((z.1.1, 0, 0), z.2) v w := by
  let P := fun t : S × G => (t.1, t.2, (0 : ℂ))
  let Q := fun t : S × G => (t.1, (0 : G), (0 : ℂ))
  refine second_agree (i₀ := (p,g)) (P := P) (Q := Q)
    (C.translate_analytic D) (T.translate_analytic D) (by unfold P; fun_prop)
    (by unfold Q; fun_prop) ?_
  have hs := continuous_fst.tendsto ((p,g), (0 : ℂ × ℂ))
  have ht := (continuous_fst.fst.prodMk (continuous_const (y := (0 : G)))).tendsto
    ((p,g), (0 : ℂ × ℂ))
  filter_upwards [hs.eventually C.translate_face, ht.eventually T.translate_face] with z h h'
  exact (h z.2).trans (h' z.2).symm

/-- Read the ordinary-node condition in the three actual coefficients. -/
theorem Centre.discriminant (C : F.Centre p a g) (D : F.Nodal p a) :
    let z := ((p, g, (0 : ℂ)), (0 : ℂ × ℂ))
    qc C.translate z ≠ 0 ∧
      qb C.translate z ^ 2 - 4 * qa C.translate z * qc C.translate z ≠ 0 := by
  intro z
  have ht := C.translate_analytic D
  have t : AnalyticAt ℂ (fun v : ℂ × ℂ => ((p, g, (0 : ℂ)), v)) 0 :=
    analyticAt_const.prod analyticAt_id
  have he := t.continuousAt.tendsto.eventually
    (quadratic_expansion ht (C.translate_critical D))
  let f := fun v => C.translate ((p, g, 0), v)
  have e : ordinary f := by
    rw [show f = (fun v => F.central (p, a p + v)) from
      funext C.translate_face.self_of_nhds]
    exact D.transverse
  obtain ⟨xx, yy, xy, yx⟩ := hessian_entries (f := f)
    ((analyticAt_qa ht).comp_of_eq t rfl) ((analyticAt_qb ht).comp_of_eq t rfl)
    ((analyticAt_qc ht).comp_of_eq t rfl) he
  unfold ordinary at e
  dsimp only at e
  rw [xx, yy, xy, yx] at e
  refine ⟨right_ne_zero_of_mul e.1, fun h => e.2 ?_⟩
  change 2 * qa C.translate z * (2 * qc C.translate z) -
    qb C.translate z * qb C.translate z = 0
  linear_combination -h

/-- Choose a root once, before choosing a direction. -/
theorem Nodal.common_root (D : F.Nodal p a) (C : ∀ g, F.Centre p a g) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ g,
      let f := (C g).translate
      let z := ((p, g, (0 : ℂ)), (0 : ℂ × ℂ))
      r ^ 2 = qb f z ^ 2 - 4 * qa f z * qc f z := by
  let f := (C 0).translate
  let z := ((p, (0 : G), (0 : ℂ)), (0 : ℂ × ℂ))
  let d := qb f z ^ 2 - 4 * qa f z * qc f z
  have hn : d ≠ 0 := ((C 0).discriminant D).2
  refine ⟨Complex.exp (Complex.log d / 2), Complex.exp_ne_zero _, fun g => ?_⟩
  have e : ∀ u v, second (C g).translate ((p, g, 0), 0) u v = second f z u v :=
    ((C g).second_face (C 0) D).self_of_nhds
  rw [pow_two, ← Complex.exp_add, add_halves, Complex.exp_log hn]
  simp only [qa, qb, qc, e]
  rfl

end SectionConjecture.LogBound.PlaneAnchor.Node.Pencil

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

section

variable {k : Type} [Field k]

private noncomputable def pointIdeal (z : Fin 2 → k) : Ideal (MvPolynomial (Fin 2) k) :=
  RingHom.ker (eval z)

private noncomputable def coord (z : Fin 2 → k) (i : Fin 2) : MvPolynomial (Fin 2) k :=
  X i - C (z i)

private noncomputable def first (z : Fin 2 → k) (i : Fin 2) (P : MvPolynomial (Fin 2) k) : k :=
  eval z (pderiv i P)

private noncomputable def second (z : Fin 2 → k) (i j : Fin 2) (P : MvPolynomial (Fin 2) k) : k :=
  first z i (pderiv j P)

variable {z : Fin 2 → k} {i j : Fin 2} {P Q : MvPolynomial (Fin 2) k}

private theorem mem_pointIdeal : P ∈ pointIdeal z ↔ eval z P = 0 :=
  RingHom.mem_ker

private theorem coord_mem (z : Fin 2 → k) (i : Fin 2) : coord z i ∈ pointIdeal z := by
  simp [mem_pointIdeal, coord]

private theorem sub_image_mem (e : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k)
    (I : Ideal (MvPolynomial (Fin 2) k)) (hc : ∀ c, e (C c) = C c)
    (hx : ∀ i, X i - e (X i) ∈ I) (P : MvPolynomial (Fin 2) k) : P - e P ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hc]
  | add P Q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X P i hp =>
    rw [map_mul, ← sub_add_sub_cancel (P * X i) (e P * X i), ← sub_mul, ← mul_sub]
    exact add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hx i))

private theorem pointIdeal_eq (z : Fin 2 → k) (hij : i ≠ j) :
    pointIdeal z = Ideal.span {coord z i, coord z j} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro P hp
    have h := sub_image_mem (C.comp (eval z)) (Ideal.span {coord z i, coord z j})
      (by intro c; simp) (by
        intro l
        simp only [RingHom.comp_apply, eval_X]
        apply Ideal.subset_span
        have two : ∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b := by decide
        rcases two i j l hij with rfl | rfl <;> simp [coord]) P
    simpa only [RingHom.comp_apply, mem_pointIdeal.mp hp, map_zero, sub_zero] using h
  · rintro _ (rfl | h)
    · exact coord_mem _ _
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ coord_mem z j

private theorem first_mul (z : Fin 2 → k) (i : Fin 2) (P Q : MvPolynomial (Fin 2) k) :
    first z i (P * Q) = first z i P * eval z Q + eval z P * first z i Q := by
  simp only [first, pderiv_mul, map_add, map_mul]

private theorem second_mul (z : Fin 2 → k) (i j : Fin 2) (P Q : MvPolynomial (Fin 2) k) :
    second z i j (P * Q) = second z i j P * eval z Q + first z j P * first z i Q +
      (first z i P * first z j Q + eval z P * second z i j Q) := by
  simp only [second, first, pderiv_mul, map_add, map_mul]

private theorem first_of_sq (hp : P ∈ pointIdeal z ^ 2) (i : Fin 2) : first z i P = 0 := by
  rw [pow_two] at hp
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro a ha b hb
    simp only [first_mul, mem_pointIdeal.mp ha, mem_pointIdeal.mp hb, mul_zero, zero_mul,
      add_zero]
  · intro a b ha hb
    simp only [first, map_add] at ha hb ⊢
    rw [ha, hb, add_zero]

private theorem second_of_cube (hp : P ∈ pointIdeal z ^ 3) (i j : Fin 2) :
    second z i j P = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ] at hp
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro a ha b hb
    have ha' : a ∈ pointIdeal z := Ideal.pow_le_self (by decide : 2 ≠ 0) ha
    simp only [second_mul, mem_pointIdeal.mp ha', mem_pointIdeal.mp hb, first_of_sq ha,
      mul_zero, zero_mul, add_zero]
  · intro a b ha hb
    simp only [second, first, map_add] at ha hb ⊢
    rw [ha, hb, add_zero]

private theorem mem_sq_of_first (hp : P ∈ pointIdeal z)
    (h₀ : first z 0 P = 0) (h₁ : first z 1 P = 0) : P ∈ pointIdeal z ^ 2 := by
  rw [pointIdeal_eq z (by decide : (0 : Fin 2) ≠ 1), Ideal.mem_span_pair] at hp
  obtain ⟨a, b, rfl⟩ := hp
  have ha : a ∈ pointIdeal z := by
    simpa [mem_pointIdeal, first, coord, pderiv_mul, pderiv_C, Pi.single_apply] using h₀
  have hb : b ∈ pointIdeal z := by
    simpa [mem_pointIdeal, first, coord, pderiv_mul, pderiv_C, Pi.single_apply] using h₁
  rw [pow_two]
  exact add_mem (Ideal.mul_mem_mul ha (coord_mem _ _)) (Ideal.mul_mem_mul hb (coord_mem _ _))

variable [CharZero k]

/-- Compare the three quadratic coefficients of a square and a multiple of the equation. -/
private theorem proportional_of_square {a b p q u v s A B D : k}
    (h₀ : s * p = 0) (h₁ : s * q = 0)
    (h₀₀ : 2 * a ^ 2 = 2 * u * p + s * A)
    (h₁₀ : 2 * a * b = u * q + v * p + s * B)
    (h₁₁ : 2 * b ^ 2 = 2 * v * q + s * D)
    (node : p = 0 → q = 0 → D * A - B ^ 2 ≠ 0) :
    ∃ c : k, a = c * p ∧ b = c * q := by
  have hs : s = 0 := by
    by_contra hn
    have hp := (mul_eq_zero.mp h₀).resolve_left hn
    have hq := (mul_eq_zero.mp h₁).resolve_left hn
    simp only [hp, hq, mul_zero, zero_add] at h₀₀ h₁₀ h₁₁
    apply (mul_ne_zero (pow_ne_zero 2 hn) (node hp hq))
    calc
      s ^ 2 * (D * A - B ^ 2) = (s * D) * (s * A) - (s * B) ^ 2 := by ring
      _ = 0 := by rw [← h₀₀, ← h₁₁, ← h₁₀]; ring
  simp only [hs, zero_mul, add_zero] at h₀₀ h₁₀ h₁₁
  have h : a * q = b * p := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply (mul_eq_zero.mp (show 2 * (a * q - b * p) ^ 2 = 0 by
      linear_combination q ^ 2 * h₀₀ - 2 * p * q * h₁₀ + p ^ 2 * h₁₁)).resolve_left
    exact two_ne_zero
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · rw [hp, mul_zero] at h₀₀
      rw [hq, mul_zero] at h₁₁
      refine ⟨0, ?_, ?_⟩
      · rw [zero_mul]
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h₀₀).resolve_left two_ne_zero)
      · rw [zero_mul]
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h₁₁).resolve_left two_ne_zero)
    exact ⟨b / q, by rw [div_mul_eq_mul_div, eq_div_iff hq, h], (div_mul_cancel₀ _ hq).symm⟩
  exact ⟨a / p, (div_mul_cancel₀ _ hp).symm, by rw [div_mul_eq_mul_div, eq_div_iff hp, h]⟩

private theorem square_lift {W f H : MvPolynomial (Fin 2) k}
    (hw : W ∈ pointIdeal z) (hf : f ∈ pointIdeal z)
    (hr : W ^ 2 - H * f ∈ pointIdeal z ^ 3)
    (node : first z 0 f = 0 → first z 1 f = 0 →
      second z 1 1 f * second z 0 0 f - (second z 1 0 f) ^ 2 ≠ 0) :
    ∃ c : k, W - C c * f ∈ pointIdeal z ^ 2 := by
  have h₁ (i : Fin 2) : eval z H * first z i f = 0 := by
    have h := first_of_sq (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) hr) i
    have he : first z i (W * W) - first z i (H * f) = 0 := by
      simpa only [pow_two, first, map_sub] using h
    simpa only [first_mul, mem_pointIdeal.mp hw, mem_pointIdeal.mp hf, mul_zero, zero_mul,
      zero_add, zero_sub, neg_eq_zero] using he
  have h₂ (i j : Fin 2) :
      2 * first z j W * first z i W = first z j H * first z i f +
        first z i H * first z j f + eval z H * second z i j f := by
    have he : second z i j (W * W) = second z i j (H * f) := by
      apply sub_eq_zero.mp
      simpa only [pow_two, second, first, map_sub] using second_of_cube hr i j
    simp only [second_mul, mem_pointIdeal.mp hw, mem_pointIdeal.mp hf, mul_zero,
      zero_mul, zero_add, add_zero] at he
    linear_combination he
  obtain ⟨c, hc₀, hc₁⟩ := proportional_of_square (h₁ 0) (h₁ 1)
    (A := second z 0 0 f) (B := second z 1 0 f) (D := second z 1 1 f)
    (u := first z 0 H) (v := first z 1 H) (a := first z 0 W) (b := first z 1 W)
    (by linear_combination h₂ 0 0) (h₂ 1 0) (by linear_combination h₂ 1 1) node
  refine ⟨c, mem_sq_of_first (sub_mem hw (Ideal.mul_mem_left _ _ hf)) ?_ ?_⟩
  · simpa only [first, map_sub, pderiv_C_mul, map_mul, eval_C, sub_eq_zero] using hc₀
  · simpa only [first, map_sub, pderiv_C_mul, map_mul, eval_C, sub_eq_zero] using hc₁

omit [CharZero k] in
private theorem second_cross (z : Fin 2 → k) (hij : i ≠ j) (P : MvPolynomial (Fin 2) k) :
    second z j j (coord z i * P) = 0 := by
  have hd : pderiv j (coord z i) = 0 := by
    rw [coord, map_sub, pderiv_X_of_ne hij, pderiv_C, sub_zero]
  simp only [second, first, pderiv_mul, hd, zero_mul, zero_add, map_mul,
    mem_pointIdeal.mp (coord_mem z i)]

omit [CharZero k] in
private theorem second_same (z : Fin 2 → k) (j : Fin 2) (P : MvPolynomial (Fin 2) k) :
    second z j j (coord z j * P) = 2 * first z j P := by
  have hd : pderiv j (coord z j) = 1 := by
    rw [coord, map_sub, pderiv_X_self, pderiv_C, sub_zero]
  simp only [second, first, pderiv_mul, hd, zero_mul, one_mul,
    map_add, map_mul, mem_pointIdeal.mp (coord_mem z j), add_zero, two_mul]

/-- Find a quadratic relation with nonzero pure coefficient in the other variable. -/
private theorem transverse_relation {f : MvPolynomial (Fin 2) k} (hf : f ∈ pointIdeal z)
    (node : first z 0 f = 0 → first z 1 f = 0 → second z 1 1 f ≠ 0) :
    ∃ i j : Fin 2, i ≠ j ∧ ∃ g ∈ pointIdeal z ^ 2, f ∣ g ∧ second z j j g ≠ 0 := by
  have smooth (j : Fin 2) (hj : first z j f ≠ 0) :
      ∃ g ∈ pointIdeal z ^ 2, f ∣ g ∧ second z j j g ≠ 0 := by
    refine ⟨coord z j * f, ?_, dvd_mul_left _ _, ?_⟩
    · rw [pow_two]
      exact Ideal.mul_mem_mul (coord_mem _ _) hf
    · rw [second_same]
      exact mul_ne_zero two_ne_zero hj
  by_cases h₁ : first z 1 f = 0
  · by_cases h₀ : first z 0 f = 0
    · exact ⟨0, 1, by decide, f, mem_sq_of_first hf h₀ h₁, dvd_refl _, node h₀ h₁⟩
    · exact ⟨1, 0, by decide, smooth 0 h₀⟩
  · exact ⟨0, 1, by decide, smooth 1 h₁⟩

omit [CharZero k] in
private theorem cancel_coord {f : MvPolynomial (Fin 2) k}
    (hn : ¬ coord z i ∣ f) (hp : f ∣ coord z i * P) : f ∣ P := by
  let e : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
    aeval (fun l => if l = i then C (z i) else X l)
  have hx : e (coord z i) = 0 := by simp [e, coord, algebraMap_eq]
  have hker (Q : MvPolynomial (Fin 2) k) (hq : e Q = 0) : coord z i ∣ Q := by
    have h := sub_image_mem e.toRingHom (Ideal.span {coord z i})
      (by intro c; simp [e, algebraMap_eq]) (by
        intro l
        by_cases hl : l = i
        · subst l
          change X i - e (X i) ∈ _
          simp [e, coord]
        · simp [e, hl]) Q
    change Q - e Q ∈ _ at h
    rw [hq, sub_zero] at h
    exact Ideal.mem_span_singleton.mp h
  obtain ⟨H, hH⟩ := hp
  have he := congrArg e hH
  rw [map_mul, hx, zero_mul, map_mul] at he
  obtain ⟨R, rfl⟩ := hker H ((mul_eq_zero.mp he.symm).resolve_left (fun h => hn (hker f h)))
  have hx' : coord z i ≠ 0 := by
    intro h
    have hd : pderiv i (coord z i) = 1 := by
      rw [coord, map_sub, pderiv_X_self, pderiv_C, sub_zero]
    rw [h, map_zero] at hd
    exact zero_ne_one hd
  refine ⟨R, mul_left_cancel₀ hx' ?_⟩
  rw [hH, mul_left_comm]

private theorem transverse_remainder (hij : i ≠ j) (hp : P ∈ pointIdeal z ^ 2)
    (hd : second z j j P = 0) :
    P ∈ Ideal.span {coord z i} * pointIdeal z ⊔ pointIdeal z ^ 3 := by
  rw [pow_two] at hp
  have hn : pointIdeal z = Ideal.span {coord z i} ⊔ Ideal.span {coord z j} :=
    (pointIdeal_eq z hij).trans (Ideal.span_insert _ _)
  have hs : P ∈ Ideal.span {coord z i} * pointIdeal z ⊔
      Ideal.span {coord z j} * pointIdeal z := by
    rw [← Ideal.sup_mul, ← hn]
    exact hp
  obtain ⟨_, hxr, _, hyt, rfl⟩ := Submodule.mem_sup.mp hs
  obtain ⟨R, hr, rfl⟩ := Ideal.mem_span_singleton_mul.mp hxr
  obtain ⟨T, ht, rfl⟩ := Ideal.mem_span_singleton_mul.mp hyt
  have hd' : second z j j (coord z i * R) + second z j j (coord z j * T) = 0 := by
    simpa only [second, first, map_add] using hd
  rw [second_cross z hij, zero_add, second_same] at hd'
  have ht' := (mul_eq_zero.mp hd').resolve_left two_ne_zero
  rw [pointIdeal_eq z hij, Ideal.mem_span_pair] at ht
  obtain ⟨a, b, rfl⟩ := ht
  have hb : b ∈ pointIdeal z := by
    simpa [mem_pointIdeal, first, coord, pderiv_mul, pderiv_C, Pi.single_apply, hij, hij.symm]
      using ht'
  rw [show coord z i * R + coord z j * (a * coord z i + b * coord z j) =
      coord z i * (R + a * coord z j) + (b * coord z j) * coord z j by ring]
  refine add_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_mul.mpr
    ⟨_, add_mem hr (Ideal.mul_mem_left _ a (coord_mem z j)), rfl⟩)) (Ideal.mem_sup_right ?_)
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hb (coord_mem _ _)) (coord_mem _ _)

private theorem transverse_subtract (hij : i ≠ j) {g : MvPolynomial (Fin 2) k}
    (hg : g ∈ pointIdeal z ^ 2) (hd : second z j j g ≠ 0) (hp : P ∈ pointIdeal z ^ 2) :
    ∃ c : k, P - C c * g ∈ Ideal.span {coord z i} * pointIdeal z ⊔ pointIdeal z ^ 3 := by
  refine ⟨second z j j P / second z j j g,
    transverse_remainder hij (sub_mem hp (Ideal.mul_mem_left _ _ hg)) ?_⟩
  simp only [second, first, map_sub, pderiv_C_mul, map_mul, eval_C, sub_eq_zero]
  exact (div_mul_cancel₀ _ hd).symm

end

/-- The square test on the cotangent space and a transverse parameter
for descent. At smooth points choose the parameter according to the
nonzero first partial. At a node use the first coordinate. -/
theorem plane_tangent {k A : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [Algebra k A] (f : MvPolynomial (Fin 2) k)
    (π : MvPolynomial (Fin 2) k →ₐ[k] A) (surj : Function.Surjective π)
    (ker : RingHom.ker π.toRingHom = Ideal.span {f})
    (ordinary : ∀ z : Fin 2 → k, eval z f = 0 →
      eval z (pderiv 0 f) = 0 → eval z (pderiv 1 f) = 0 →
      let d := fun i j => eval z (pderiv i (pderiv j f))
      d 1 1 ≠ 0 ∧ d 1 1 * d 0 0 - (d 1 0) ^ 2 ≠ 0)
    (m : Ideal A) (hm : m.IsMaximal) :
    (∀ w ∈ m, w ^ 2 ∈ m ^ 3 → w ∈ m ^ 2) ∧
      ∃ t ∈ m, Function.Injective (fun x : A => t * x) ∧
        m ^ 2 ≤ Ideal.span {t} * m ⊔ m ^ 3 := by
  obtain ⟨z, hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal k
    (Ideal.comap_isMaximal_of_surjective π surj (K := m))
  have hn : Ideal.comap π m = pointIdeal z := by
    rw [hz]
    ext P
    rw [mem_vanishingIdeal_singleton_iff, mem_pointIdeal, aeval_eq_eval]
  have hmap : Ideal.map π (pointIdeal z) = m := by
    rw [← hn, Ideal.map_comap_of_surjective π surj]
  have hpow (r : ℕ) : Ideal.map π (pointIdeal z ^ r) = m ^ r := by
    rw [Ideal.map_pow, hmap]
  have hk (P : MvPolynomial (Fin 2) k) : π P = 0 ↔ f ∣ P := by
    change P ∈ RingHom.ker π.toRingHom ↔ _
    rw [ker, Ideal.mem_span_singleton]
  have hπf := (hk f).mpr (dvd_refl _)
  have hf : f ∈ pointIdeal z := by
    rw [← hn, Ideal.mem_comap, hπf]
    exact m.zero_mem
  have node := ordinary z (mem_pointIdeal.mp hf)
  constructor
  · intro w hw hw₂
    obtain ⟨W, rfl⟩ := surj w
    have hw' : W ∈ pointIdeal z := by rwa [← hn, Ideal.mem_comap]
    rw [← hpow 3, Ideal.mem_map_iff_of_surjective π surj] at hw₂
    obtain ⟨Q, hq, he⟩ := hw₂
    have hd : f ∣ W ^ 2 - Q := (hk _).mp (by rw [map_sub, map_pow, he, sub_self])
    obtain ⟨H, hH⟩ := hd
    have hr : W ^ 2 - H * f ∈ pointIdeal z ^ 3 := by
      rw [mul_comm H, ← hH, sub_sub_cancel]
      exact hq
    obtain ⟨c, hc⟩ := square_lift hw' hf hr (fun h₀ h₁ => (node h₀ h₁).2)
    rw [← hpow 2]
    simpa only [map_sub, map_mul, hπf, mul_zero, sub_zero] using Ideal.mem_map_of_mem π hc
  · obtain ⟨i, j, hij, g, hg, hfg, hd⟩ :=
      transverse_relation hf (fun h₀ h₁ => (node h₀ h₁).1)
    have hnondvd : ¬ coord z i ∣ f := by
      intro h
      obtain ⟨P, he⟩ := h.trans hfg
      exact hd (he.symm ▸ second_cross z hij P)
    refine ⟨π (coord z i), ?_, ?_, ?_⟩
    · rw [← Ideal.mem_comap, hn]
      exact coord_mem _ _
    · intro a b hab
      change π (coord z i) * a = π (coord z i) * b at hab
      obtain ⟨P, hp⟩ := surj (a - b)
      apply sub_eq_zero.mp
      rw [← hp, hk]
      apply cancel_coord hnondvd
      rw [← hk, map_mul, hp, mul_sub, hab, sub_self]
    · intro w hw
      rw [← hpow 2, Ideal.mem_map_iff_of_surjective π surj] at hw
      obtain ⟨P, hp, rfl⟩ := hw
      obtain ⟨c, hc⟩ := transverse_subtract hij hg hd hp
      have he := Ideal.mem_map_of_mem π hc
      rw [map_sub, map_mul, (hk g).mpr hfg, mul_zero, sub_zero, Ideal.map_sup, Ideal.map_mul,
        Ideal.map_span, Set.image_singleton, hmap, hpow] at he
      exact he

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
