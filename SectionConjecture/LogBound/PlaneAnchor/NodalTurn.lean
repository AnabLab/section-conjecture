import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Signed nodal turn and its rational kernel

This file reads the turn in the marked basis and computes its square, rank and kernel,
as in C2 step 5 of the plan on issue #2721 and the coordinate task #3342.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Matrix Module

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Smooth cohomology rows in order waist, component, graph.
The positive turn adds to graph periods the readings on the crossed waists. -/
def logRows (J : Type) (p : I → ℤ) :
    Matrix (I ⊕ (J ⊕ I)) (I ⊕ (J ⊕ I)) ℚ :=
  Matrix.of fun r c => match r, c with
    | .inr (.inr i), .inl j => (if i = j then 1 else 0) + (p i : ℚ) * (p j : ℚ)
    | _, _ => 0

/-- Cohomology pullback places zero in the waist rows. -/
def collapseRows (I J : Type) [DecidableEq I] [DecidableEq J] :
    Matrix (I ⊕ (J ⊕ I)) (J ⊕ I) ℚ :=
  Matrix.fromRows 0 1

omit [DecidableEq I] in
/-- Pairing with the return coefficients detects the kernel of the crossing block. -/
private theorem crossing_eq_zero (p z : I → ℚ)
    (h : ∀ i, z i + p i * (∑ j, p j * z j) = 0) : z = 0 := by
  have hs : (1 + ∑ i, p i * p i) * (∑ j, p j * z j) = 0 := by
    calc
      _ = ∑ i, p i * (z i + p i * (∑ j, p j * z j)) := by
        simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
          add_mul, one_mul]
      _ = 0 := by simp only [h, mul_zero, Finset.sum_const_zero]
  have hp : 0 < 1 + ∑ i, p i * p i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (p i))
  have hz : (∑ j, p j * z j) = 0 := (mul_eq_zero.mp hs).resolve_left (ne_of_gt hp)
  ext i
  simpa only [hz, mul_zero, add_zero, Pi.zero_apply] using h i

omit [DecidableEq J] in
/-- The graph coordinates of the logarithm read the crossing block on waist coordinates. -/
private theorem logRows_graph (p : I → ℤ) (v : I ⊕ (J ⊕ I) → ℚ) (i : I) :
    (logRows J p *ᵥ v) (.inr (.inr i)) =
      v (.inl i) + (p i : ℚ) * (∑ j, (p j : ℚ) * v (.inl j)) := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, logRows, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

omit [DecidableEq J] in
/-- Vanishing of the turn is equivalent to vanishing of every waist coordinate. -/
private theorem logRows_mulVec_eq_zero (p : I → ℤ) (v : I ⊕ (J ⊕ I) → ℚ) :
    logRows J p *ᵥ v = 0 ↔ ∀ i, v (.inl i) = 0 := by
  constructor
  · intro h
    have hz := crossing_eq_zero (fun i ↦ (p i : ℚ)) (fun i ↦ v (.inl i)) (fun i ↦ by
      rw [← logRows_graph p v i, h]
      rfl)
    exact fun i ↦ congrFun hz i
  · intro h
    ext (i | j)
    · simp [mulVec, dotProduct, logRows]
    · rcases j with j | i
      · simp [mulVec, dotProduct, logRows]
      · simp [logRows_graph, h]

/-- No integral inverse of the crossing matrix is required. -/
theorem logRows_spec (p : I → ℤ) :
    let N := logRows J p
    N * N = 0 ∧ N.rank = Fintype.card I ∧
      LinearMap.range (collapseRows I J).mulVecLin = LinearMap.ker N.mulVecLin := by
  dsimp only
  have hker : LinearMap.range (collapseRows I J).mulVecLin =
      LinearMap.ker (logRows J p).mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, mulVecLin_apply, logRows_mulVec_eq_zero]
    constructor
    · rintro ⟨w, rfl⟩ i
      simp [collapseRows]
    · intro h
      refine ⟨fun j ↦ v (.inr j), ?_⟩
      ext (i | j)
      · simp [collapseRows, h]
      · simp [collapseRows]
  refine ⟨?_, ?_, hker⟩
  · ext (i | j) c
    · simp [mul_apply, logRows]
    · rcases j with j | i <;>
        simp [mul_apply, Fintype.sum_sum_type, logRows]
  · have hinj : Function.Injective (collapseRows I J).mulVecLin := by
      intro v w h
      ext j
      have hj := congrFun h (.inr j)
      simpa [mulVecLin_apply, collapseRows] using hj
    have hdim := (logRows J p).mulVecLin.finrank_range_add_finrank_ker
    rw [← hker, LinearMap.finrank_range_of_inj hinj] at hdim
    simp only [Module.finrank_pi, Fintype.card_sum] at hdim
    unfold Matrix.rank
    omega

/-- Change of marking after identification of the underlying fibre.
The formula uses the negative return through the tree edge and the
negative component relation for its waist. -/
theorem shift_of_crossings {V : Type} [AddCommGroup V] [Module ℚ V]
    (p : I → ℤ) (b b' : Basis (I ⊕ (J ⊕ I)) ℚ V) (tree : V → ℚ)
    (rel : ∀ v, tree v = -∑ i, (p i : ℚ) * b.repr v (.inl i))
    (hw : ∀ v i, b'.repr v (.inl i) = b.repr v (.inl i))
    (hc : ∀ v j, b'.repr v (.inr (.inl j)) = b.repr v (.inr (.inl j)))
    (hg : ∀ v i, b'.repr v (.inr (.inr i)) =
      b.repr v (.inr (.inr i)) + b.repr v (.inl i) - (p i : ℚ) * tree v) :
    ∀ i, b i = ∑ j, (1 + logRows J p) j i • b' j := by
  intro i
  have hcoord : ∀ j, b'.repr (b i) j = (1 + logRows J p) j i := by
    intro j
    rcases j with j | j
    · rw [hw]
      simp [logRows, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    · rcases j with j | j
      · rw [hc]
        simp [logRows, Matrix.one_apply, Finsupp.single_apply, eq_comm]
      · rw [hg, rel]
        rcases i with i | i
        · simp [logRows, Finsupp.single_apply, eq_comm]
        · rcases i with i | i <;>
            simp [logRows, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  simpa only [hcoord] using (b'.sum_repr (b i)).symm

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
