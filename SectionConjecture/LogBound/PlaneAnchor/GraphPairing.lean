import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# The waist pairing and its integral index

This file proves the rational waist isomorphism and a common integral multiplier
for C2.5 of the curve construction plan on issue #2721, as stated in issue #3104.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Graph

open Matrix

variable {V E : Type} [Fintype V] [Fintype E]

/-- Crossing a node adds its waist. The map on the graph cycles
modulo the component relations is an isomorphism over ℚ. -/
theorem waist_equiv (B : Matrix V E ℚ) (d : E → ℚ) (hd : ∀ i, 0 < d i) :
    ∃ e : LinearMap.ker B.mulVecLin ≃ₗ[ℚ]
          ((E → ℚ) ⧸ LinearMap.range B.transpose.mulVecLin),
      ∀ z, e z = Submodule.Quotient.mk (fun i => d i * z.val i) := by
  classical
  let K := LinearMap.ker B.mulVecLin
  let R := LinearMap.range B.transpose.mulVecLin
  let D := (Matrix.diagonal d).mulVecLin
  let f : K →ₗ[ℚ] ((E → ℚ) ⧸ R) := R.mkQ ∘ₗ D ∘ₗ K.subtype
  have hf (z : K) : f z = Submodule.Quotient.mk (fun i => d i * z.val i) := by
    change Submodule.Quotient.mk (Matrix.diagonal d *ᵥ z.val) = _
    congr 1
    funext i
    exact Matrix.mulVec_diagonal d z.val i
  -- Pair a putative relation with its cycle to obtain a positive sum of squares.
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro z hz
    have hzq : Submodule.Quotient.mk (fun i => d i * z.val i) = (0 : (E → ℚ) ⧸ R) := by
      rw [← hf]
      exact hz
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero R).mp hzq
    change B.transpose *ᵥ u = (fun i => d i * z.val i) at hu
    have hzB : B *ᵥ z.val = 0 := z.property
    have hsum : ∑ i, d i * z.val i ^ 2 = 0 := by
      calc
        _ = dotProduct z.val (fun i => d i * z.val i) := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp
          ring
        _ = dotProduct z.val (B.transpose *ᵥ u) := by rw [hu]
        _ = 0 := by rw [dotProduct_transpose_mulVec, hzB, dotProduct_zero]
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ d i * z.val i ^ 2 :=
      fun i _ => mul_nonneg (hd i).le (sq_nonneg _)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
    change z = 0
    apply Subtype.ext
    funext i
    have hi := hzero i (Finset.mem_univ i)
    have hsq := (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hd i))
    exact sq_eq_zero_iff.mp hsq
  have hr : Module.finrank ℚ R = Module.finrank ℚ (LinearMap.range B.mulVecLin) :=
    B.rank_transpose
  have hdim : Module.finrank ℚ K = Module.finrank ℚ ((E → ℚ) ⧸ R) := by
    have h1 := B.mulVecLin.finrank_range_add_finrank_ker
    have h2 := R.finrank_quotient_add_finrank
    change Module.finrank ℚ (LinearMap.range B.mulVecLin) + Module.finrank ℚ K = _ at h1
    rw [hr] at h2
    omega
  exact ⟨f.linearEquivOfInjective hinj hdim, hf⟩

/-- Rational nondegeneracy gives a common integral multiplier.
No integral unimodularity is asserted. -/
theorem waist_index (B : Matrix V E ℤ) (d : E → ℤ) (hd : ∀ i, 0 < d i) :
    ∃ m : ℤ, 0 < m ∧ ∀ y : E → ℤ, ∃ (z : E → ℤ) (u : V → ℤ),
      B *ᵥ z = 0 ∧ ∀ i, m * y i = d i * z i + (B.transpose *ᵥ u) i := by
  classical
  let A : Matrix V E ℚ := B.map (↑)
  let dq : E → ℚ := fun i => d i
  obtain ⟨e, he⟩ := waist_equiv A dq (fun i => by
    dsimp [dq]
    exact_mod_cast hd i)
  -- Choose rational decompositions of the coordinate vectors.
  have hdecomp (j : E) : ∃ (z : E → ℚ) (u : V → ℚ),
      A *ᵥ z = 0 ∧ ∀ i, (Pi.single j (1 : ℚ) : E → ℚ) i =
        dq i * z i + (A.transpose *ᵥ u) i := by
    obtain ⟨z, hz⟩ := e.surjective (Submodule.Quotient.mk (Pi.single j (1 : ℚ)))
    rw [he] at hz
    obtain ⟨u, hu⟩ := (Submodule.Quotient.eq _).mp hz.symm
    refine ⟨z.val, u, z.property, fun i => ?_⟩
    have hui := congrFun hu i
    change (A.transpose *ᵥ u) i = (Pi.single j (1 : ℚ) : E → ℚ) i - dq i * z.val i at hui
    linarith
  choose z u hz hu using hdecomp
  -- A single matrix denominator clears every cycle and row-space witness.
  let q : Matrix E (E ⊕ V) ℚ := fun j => Sum.elim (z j) (u j)
  let m : ℤ := q.den
  let Z : E → E → ℤ := fun j i => q.num j (Sum.inl i)
  let U : E → V → ℤ := fun j v => q.num j (Sum.inr v)
  have hscale (j : E) (s : E ⊕ V) : (q.num j s : ℚ) = (m : ℚ) * q j s := by
    have h := (div_eq_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp (q.num_div_den j s)
    simpa only [m, Int.cast_natCast, mul_comm] using h
  have hZ (j i : E) : (Z j i : ℚ) = (m : ℚ) * z j i := hscale j (Sum.inl i)
  have hU (j : E) (v : V) : (U j v : ℚ) = (m : ℚ) * u j v := hscale j (Sum.inr v)
  have hZker (j : E) : B *ᵥ Z j = 0 := by
    ext v
    apply Int.cast_injective (α := ℚ)
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Pi.zero_apply,
      Int.cast_zero, hZ]
    have hk := congrFun (hz j) v
    change ∑ i, (B v i : ℚ) * z j i = 0 at hk
    calc
      _ = (m : ℚ) * ∑ i, (B v i : ℚ) * z j i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 0 := by rw [hk, mul_zero]
  have hcols (j i : E) : m * (Pi.single j (1 : ℤ) : E → ℤ) i =
      d i * Z j i + (B.transpose *ᵥ U j) i := by
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_mul, Int.cast_add, Matrix.mulVec, dotProduct, Int.cast_sum, hZ, hU]
    have hj := congrArg ((m : ℚ) * ·) (hu j i)
    simp only [Matrix.mulVec, dotProduct, A, Matrix.map_apply, Matrix.transpose_apply, dq] at hj
    simpa only [Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero,
      mul_add, Finset.mul_sum, mul_assoc, mul_left_comm, Matrix.transpose_apply] using hj
  -- Combine the integral decompositions with the coordinates of an arbitrary vector.
  refine ⟨m, Int.natCast_pos.mpr (Nat.pos_of_ne_zero q.den_ne_zero), fun y => ?_⟩
  refine ⟨∑ j, y j • Z j, ∑ j, y j • U j, ?_, ?_⟩
  · change B.mulVecLin (∑ j, y j • Z j) = 0
    simp only [map_sum, map_smul, Matrix.mulVecLin_apply, hZker, smul_zero,
      Finset.sum_const_zero]
  · intro i
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ =>
      congrArg (y j * ·) (hcols j i))
    simp only [mul_add, Finset.sum_add_distrib] at hs
    calc
      m * y i = ∑ j, y j * (m * (Pi.single j (1 : ℤ) : E → ℤ) i) := by
        simp [Pi.single_apply, Finset.sum_ite_eq, mul_comm]
      _ = (∑ j, y j * (d i * Z j i)) + ∑ j, y j * (B.transpose *ᵥ U j) i := hs
      _ = d i * (∑ j, y j • Z j) i +
          (B.transpose *ᵥ ∑ j, y j • U j) i := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
          dotProduct, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro j hj
          ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v hv
          apply Finset.sum_congr rfl
          intro j hj
          ring

end SectionConjecture.LogBound.PlaneAnchor.Graph
