import SectionConjecture.LogBound.CurveAnchor.HomBasis
import SectionConjecture.LogBound.CurveAnchor.Residue
import SectionConjecture.LogBound.KummerPanel.Panel

/-!
# The de Rham projection and the limit on the tensor basis

The two de Rham rows use the rational numerator at zero. The positive
Hodge step has a single surviving coordinate, which projects to the
first column of the Kummer period matrix.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems IteratedPeriods
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open Matrix Filter KummerPanel
open scoped unitInterval Topology Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Panel 2 (line E).H Ix} (F : Frame V)

theorem Frame.ne_zero : F.N ≠ 0 := by
  intro h
  have h0 := F.complex_N.trans F.residue
  rw [h, Matrix.map_zero _ (map_zero _)] at h0
  have eq := congrArg (fun X : Sq => F.A.C⁻¹.val * X * F.A.C.val) h0
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc F.A.C⁻¹.val F.A.C.val, Units.inv_mul,
    Matrix.one_mul, Matrix.mul_one] at eq
  apply tatePeriod_ne_zero
  simpa [num, tatePeriod] using congrArg (fun X : Sq => X 1 0) eq.symm

theorem Frame.onto (A B : GL Ix ℚ) :
    Function.Surjective (projection F.N A B).mulVec :=
  projection_onto _ F.ne_zero F.square_N _ _

/-- De Rham trace rows for the Legendre system at zero, over any base. -/
def deRham (R : Type) [CommRing R] [Algebra ℚ R] : Matrix Ix PairIx R :=
  (tracePair (!![-1/3, -1/9; 1, 1/3] : Square ℚ)).map (algebraMap ℚ R)

lemma deRham_eval {R : Type} [CommRing R] [Algebra ℚ R] (ev : R →+* ℂ) :
    (deRham R).map ev = tracePair (-num 0) := by
  have he : ev.comp (algebraMap ℚ R) = algebraMap ℚ ℂ := Subsingleton.elim _ _
  unfold deRham
  rw [Matrix.map_map, ← RingHom.coe_comp, he, map_pair]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [num]

private lemma by_columns {M : I → Matrix Ix PairIx ℂ} {L : Matrix Ix PairIx ℂ}
    (h : ∀ X : Sq, Tendsto (fun i => M i *ᵥ flat X) (𝓝[>] 0) (𝓝 (L *ᵥ flat X))) :
    Tendsto M (𝓝[>] 0) (𝓝 L) := by
  change Tendsto (fun i => fun a b => M i a b) _ (𝓝 (fun a b => L a b))
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  obtain ⟨X,hX⟩ := flat_surj (Pi.single b (1 : ℂ))
  have hb := h X
  simp only [hX, mulVec_single_one] at hb
  exact tendsto_pi_nhds.mp hb a

/-- Promote the limit of the two rows to the limit of the full matrix. -/
theorem Frame.comparison (A B : GL Ix ℚ) (X Y : I → GL Ix ℂ) (z : ℂ)
    (h : ∀ Z : Sq, Tendsto (fun i => rows F.A.N
      ((GeneralLinearGroup.map (algebraMap ℚ ℂ) B * Y i).val * Z *
        (GeneralLinearGroup.map (algebraMap ℚ ℂ) A * X i)⁻¹.val))
      (𝓝[>] 0) (𝓝 ((periodGL z).val *ᵥ rows (-num 0) Z))) :
    Tendsto (fun i => (projection F.N A B).map (algebraMap ℚ ℂ) * (action (X i) (Y i)).val)
      (𝓝[>] 0) (𝓝 ((periodGL z).val * tracePair (-num 0))) := by
  apply by_columns
  intro Z
  simp only [map_projection, F.complex_N]
  simp only [projection, Matrix.mul_assoc, ← Units.val_mul,
    ← action_pair]
  simp only [← mulVec_mulVec, action_apply, tracePair_apply]
  exact h Z

/-- Grade in the tensor product with the dual of the first pullback. -/
def homGrade (i : PairIx) : ℤ := ![1,0] i.1 + - ![1,0] i.2

private lemma high_coordinate {v : PairIx → ℂ} (h : v ∈ standardFiltration homGrade 1) :
    v = v (0,1) • Pi.single (0,1) 1 := by
  change ∀ i, homGrade i < 1 → v i = 0 at h
  ext ⟨i,j⟩
  by_cases he : (i,j) = ((0,1) : PairIx)
  · rw [he]; simp
  rw [h _ (by fin_cases i <;> fin_cases j <;> first | decide | exact (he rfl).elim)]
  simp [he]

theorem filtration (z : ℂ) (k : ℤ) :
    (standardFiltration homGrade k).map
      ((periodGL z).val * tracePair (-num 0)).mulVecLin ≤ kF z k := by
  by_cases h : k ≤ 0
  · rw [kF_of_nonpos h]
    exact le_top
  rintro _ ⟨v,hv,rfl⟩
  by_cases e : k = 1
  · subst k
    rw [kF_one, Submodule.mem_span_singleton]
    refine ⟨v (0,1), ?_⟩
    conv_rhs => arg 2; rw [high_coordinate hv]
    rw [map_smul, mulVecLin_apply, mulVec_single_one]
    congr 1
    ext i
    fin_cases i <;> simp [col_apply, vecHead, vecTail, tracePair, num, one_apply]
  have hv0 : v = 0 := by
    ext ⟨i,j⟩
    apply hv
    have : homGrade (i,j) ≤ 1 := by fin_cases i <;> fin_cases j <;> decide
    omega
  rw [hv0, map_zero]
  exact Submodule.zero_mem _

end SectionConjecture.LogBound.CurveAnchor.Legendre
