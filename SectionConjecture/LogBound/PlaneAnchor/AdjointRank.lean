import SectionConjecture.LogBound.PlaneAnchor.AdjointInfinity
import SectionConjecture.LogBound.PlaneAnchor.AdjointLabels
import SectionConjecture.LogBound.PlaneAnchor.AdjointTriangle
import SectionConjecture.LogBound.PlaneAnchor.SquareTests

/-!
# The square test for the two halves of the plane frame

On the central face the plane equation can be singular. We use its degree,
the simple roots at infinity and the polynomial split only.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open MvPolynomial PlaneAnchor PlaneAnchor.Adjoint

variable {d : ℕ} {A : Type} [CommRing A]

/-- All splits, one for each of the high columns. -/
abbrev Splits (F : MvPolynomial (Fin 3) A) (d : ℕ) :=
  ∀ e : PlaneEquation.Terms (d - 3), Numerators F d (e.val 2 + 1) (e.val 0 + 1)

abbrev FrameLabels (d : ℕ) := PlaneEquation.Terms (d - 3) ⊕ PlaneEquation.Terms (d - 3)

/-- Dehomogenization on the integration chart. -/
def dehom : MvPolynomial (Fin 3) A →+* MvPolynomial (Fin 2) A :=
  eval₂Hom C ![X 1, 1, X 0]

variable {B : Type} [CommRing B] in
theorem map_dehom (φ : A →+* B) (P : MvPolynomial (Fin 3) A) :
    MvPolynomial.map φ (dehom P) = dehom (MvPolynomial.map φ P) := by
  unfold dehom
  rw [map_eval₂Hom, eval₂Hom_map_hom]
  apply eval₂Hom_congr _ _ rfl
  · ext a
    simp
  · funext i
    fin_cases i <;> simp

def lowExp (e : PlaneEquation.Terms (d - 3)) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![e.val 2, e.val 0]

theorem low_degree (e : PlaneEquation.Terms (d - 3)) :
    (lowExp (d := d) e).degree = e.val 2 + e.val 0 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  rfl

/-- The two polynomial families sent to the affine test. -/
def frameColumn {F : MvPolynomial (Fin 3) A} (N : Splits F d) :
    FrameLabels d → MvPolynomial (Fin 2) A :=
  Sum.elim (fun e => monomial (lowExp (d := d) e) 1) (fun e => dehom (-(N e).L))

private abbrev Poly := MvPolynomial (Fin 2) ℂ

private def mult (g : Polynomial ℂ) (d k : ℕ) : AdjoinRoot g :=
  if k ≤ d - 2 then 1 else
    ((k + 2 - d : ℕ) : AdjoinRoot g) * AdjoinRoot.mk g g.derivative

private theorem mult_unit {g : Polynomial ℂ}
    (hu : IsUnit (AdjoinRoot.mk g g.derivative)) (d k : ℕ) : IsUnit (mult g d k) := by
  unfold mult
  split
  · exact isUnit_one
  · have h : 0 < k + 2 - d := by omega
    have hc : IsUnit ((k + 2 - d : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast h.ne')
    exact (by simpa only [map_natCast] using
      (hc.map (algebraMap ℂ (AdjoinRoot g))).mul hu)

private theorem mult_pos (g : Polynomial ℂ) (hd : 3 ≤ d) {b : ℕ} (hb : 0 < b) :
    mult g d (b + d - 2) = (b : AdjoinRoot g) * AdjoinRoot.mk g g.derivative := by
  unfold mult
  rw [ite_eq_right (by omega), show b + d - 2 + 2 - d = b by omega]

private theorem mono_far (e : Fin 2 →₀ ℕ) :
    atInfinity (monomial e (1 : ℂ)) = Polynomial.X ^ e 1 := by
  simp [atInfinity, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

private def Block (g : Polynomial ℂ) (d : ℕ) (P : Poly) (mj : ℕ × ℕ) : Prop :=
  P.totalDegree ≤ mj.1 ∧
  AdjoinRoot.mk g (atInfinity (homogeneousComponent mj.1 P)) =
    mult g d mj.1 * AdjoinRoot.mk g (Polynomial.X ^ mj.2)

private theorem mono_block (g : Polynomial ℂ) (e : Fin 2 →₀ ℕ) {m : ℕ}
    (hm : m ≤ d - 2) (he : e.degree = m) : Block g d (monomial e 1) (m, e 1) := by
  have h := isHomogeneous_monomial (1 : ℂ) he
  refine ⟨h.totalDegree_le, ?_⟩
  change AdjoinRoot.mk g (atInfinity (homogeneousComponent m _)) = mult g d m * _
  rw [homogeneousComponent_of_mem h, ite_eq_left rfl, mono_far, mult, ite_eq_left hm, one_mul]

private theorem exact_block (hd : 3 ≤ d) {f : Poly} (hf : f.totalDegree ≤ d)
    {g : Polynomial ℂ} (hg : atInfinity (homogeneousComponent d f) = g)
    (e : Primitives d d) :
    Block g d (auxColumn f d d (.inl e)) (e.val.degree + d - 2, e.val 1) := by
  have hm : 0 < e.val.degree :=
    Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff e.val).mp e.property.2)
  have h := isHomogeneous_monomial (1 : ℂ) (rfl : e.val.degree = e.val.degree)
  have tj := top_jacobian hm (by omega : 0 < d) h.totalDegree_le hf
  refine ⟨tj.1, ?_⟩
  dsimp only [auxColumn, Sum.elim_inl]
  rw [tj.2, homogeneousComponent_of_mem h, ite_eq_left rfl, mult_pos g hd hm]
  have lead := LeadingJacobian.leadingJacobian_eq g _ _ (homogeneousComponent_isHomogeneous d f) h hg
  unfold leadingJacobian at lead
  rw [lead, mono_far, map_mul, map_mul, map_natCast]
  ring

variable {F : MvPolynomial (Fin 3) ℂ} (N : Splits F d) (hd : 3 ≤ d)
    (hF : F.IsHomogeneous d)

private theorem weight_bound (e : PlaneEquation.Terms (d - 3)) :
    e.val 2 + e.val 0 ≤ d - 3 := by
  have h := e.property
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h
  omega

include hd hF in
private theorem column_block (hf : (dehom F).totalDegree ≤ d)
    (i : ColumnIndex d d (FrameLabels d)) :
    Block (far F) d (Sum.elim (auxColumn (dehom F) d d) (frameColumn N) i)
      (adjointLabel d i) := by
  rcases i with (e | j) | (e | e)
  · exact exact_block hd hf (g := far F) (affine_leading hF) e
  · exact mono_block _ (residueExp j) (le_refl _) (residueExp_degree j)
  · exact mono_block _ (lowExp (d := d) e)
      ((weight_bound (d := d) e).trans (by omega)) (low_degree (d := d) e)
  · obtain ⟨h, t⟩ := (N e).top hF (Nat.succ_pos _)
    refine ⟨h, ?_⟩
    have w := mult_pos (far F) hd (Nat.succ_pos (e.val 0))
    rw [Nat.add_comm _ d] at w
    exact t.trans (by rw [← w]; rfl)

include hF in
theorem frame_bound (e : FrameLabels d) :
    (frameColumn N e).totalDegree ≤ d + d - 2 := by
  rcases e with e | e
  · refine (totalDegree_monomial_le _ _).trans ?_
    refine (low_degree (d := d) e).le.trans ?_
    exact (weight_bound (d := d) e).trans (by omega)
  · have h := weight_bound (d := d) e
    exact ((N e).top hF (Nat.succ_pos _)).1.trans (by omega)

include hd hF in
/-- Independence modulo the affine equation, keeping both auxiliary
families. There is no nonsingularity hypothesis away from infinity. -/
theorem adjoint_detect (hf : (dehom F).totalDegree = d)
    (hdeg : (far F).natDegree = d) (hu : IsUnit (AdjoinRoot.mk (far F) (far F).derivative))
    (a : AuxIndex d d → ℂ) (b : FrameLabels d → ℂ)
    (rel : dehom F ∣ (∑ i, a i • auxColumn (dehom F) d d i) + ∑ j, b j • frameColumn N j) :
    ∀ j, b j = 0 := by
  have block := column_block N hd hF hf.le
  have out := adjoint_triangle (d := d) (by omega) (dehom F) hf (far F) (affine_leading hF)
    hdeg (Sum.elim (auxColumn (dehom F) d d) (frameColumn N))
    (fun i => (adjointLabel d i).1) (fun i => (adjointLabel d i).2)
    (adjointLabel_bound d hd) (adjointLabel_injective d hd)
    (mult (far F) d) (mult_unit hu d) (fun i => (block i).1) (fun i => (block i).2)
    (Sum.elim a b) (by rw [Fintype.sum_sum_type]; exact rel)
  exact fun j => out (.inr j)

include hd hF in
/-- The full square matrix on any fibre satisfying the infinity tests. -/
theorem adjoint_det (hf : (dehom F).totalDegree = d)
    (hdeg : (far F).natDegree = d) (hu : IsUnit (AdjoinRoot.mk (far F) (far F).derivative))
    {ρ : Poly →ₗ[ℂ] Poly} (hρ : Reduces (dehom F) d ρ)
    (e : ColumnIndex d d (FrameLabels d) ≃ Terms d (d + d - 2)) :
    IsUnit (planeMatrix (dehom F) ρ (frameColumn N) e).det := by
  have lead : atInfinity (homogeneousComponent d (dehom F)) = far F := affine_leading hF
  exact hρ.det_of_face (by omega) (by omega) hf (frame_bound N hF) e
    (by rw [lead]; exact hdeg) (by rw [lead]; exact hu) (adjoint_detect N hd hF hf hdeg hu)

end SectionConjecture.LogBound.PlaneTest
