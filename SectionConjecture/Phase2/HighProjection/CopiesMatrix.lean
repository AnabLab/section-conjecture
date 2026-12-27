import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Pi
import SectionConjecture.Phase2.HighProjection.Matrix

/-!
# The real matrix of the copies

The linear algebra in the proof of `lemma:fixed-low-point`, §5 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026). Let `A` be the endomorphism ring and `Φ` a matrix over `ℝ ⊗ A`
with one low column and `t` high columns. Take `c` copies of the high columns, and let `T` send
`(v₀, v₁, …, v_c)` to `(Φ (v₀, v_j))_j`. We construct a real matrix `P` whose kernel is the image
of `ker T` when the low coordinate is forgotten, and a real matrix `N` with `N T (v₀, v) = P v`.

The source takes orthogonal projectors for a polarization. Here generalized inverses of matrices
over the semisimple ring `ℝ ⊗ A` are enough.
-/

open scoped TensorProduct

namespace SectionConjecture.Phase2.HighProjection

section Semisimple

variable {S : Type*} [Ring S] [IsSemisimpleRing S] {ι κ α : Type*} [Fintype ι] [Fintype κ]
  [Fintype α]

/-- A rectangular matrix over a semisimple ring has a generalized inverse. -/
theorem exists_matrix_mul_mul_eq (X : Matrix ι κ S) : ∃ Y : Matrix κ ι S, X * Y * X = X := by
  classical
  obtain ⟨Z, hZ⟩ := exists_mul_mul_eq_of_isSemisimpleRing
    (Matrix.fromBlocks 0 X 0 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) S)
  refine ⟨Z.toBlocks₂₁, ?_⟩
  rw [← Matrix.fromBlocks_toBlocks Z, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hZ
  simpa using congrArg Matrix.toBlocks₁₂ hZ

/-- **Forgetting coordinates of a kernel.** Let `T` be a matrix over a semisimple ring whose
columns are divided into two groups. There is a square matrix `P` on the second group whose kernel
is the image of the kernel of `T` in the second group of coordinates: `P v = N T (u, v)` for all
`u` and `v`, and `T` vanishes on the vectors `(B v, v - P v)`. -/
theorem exists_matrix_ker_projection [DecidableEq κ] (T : Matrix ι (α ⊕ κ) S) :
    ∃ (P : Matrix κ κ S) (N : Matrix κ ι S) (B : Matrix α κ S),
      N * T = Matrix.fromCols 0 P ∧ T * Matrix.fromRows B (1 - P) = 0 := by
  classical
  obtain ⟨X, hX⟩ := exists_matrix_mul_mul_eq T
  let E : Matrix (α ⊕ κ) (α ⊕ κ) S := 1 - X * T
  have hTE : T * E = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hX, sub_self]
  -- The matrix that forgets the first group of coordinates.
  let π : Matrix κ (α ⊕ κ) S := Matrix.fromCols 0 1
  have hπ (Z : Matrix (α ⊕ κ) κ S) : π * Z = Z.toRows₂ := by
    conv_lhs => rw [← Matrix.fromRows_toRows Z]
    rw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
  obtain ⟨U, hU⟩ := exists_matrix_mul_mul_eq (π * E)
  let P : Matrix κ κ S := 1 - π * E * U
  have hP : P * (π * E) = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hU, sub_self]
  refine ⟨P, P * (π * X), (E * U).toRows₁, ?_, ?_⟩
  · have hXT : X * T = 1 - E := (sub_sub_cancel _ _).symm
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hXT, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub,
      hP, sub_zero, Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one]
  · have h1 : 1 - P = (E * U).toRows₂ := by rw [← hπ, ← Matrix.mul_assoc, sub_sub_cancel]
    rw [h1, Matrix.fromRows_toRows, ← Matrix.mul_assoc, hTE, Matrix.zero_mul]

end Semisimple

section Coordinates

variable {A : Type*} [Ring A] {ι κ ν : Type*} [Fintype ι] [Fintype κ]

/-- A finite rectangular matrix over `ℝ ⊗[ℤ] A` is a finite real combination of matrices
over `A`, with coefficients independent of the row and column. -/
theorem exists_real_matrix_coordinates (N : Matrix ι κ (ℝ ⊗[ℤ] A)) :
    ∃ (r : ℕ) (F : Fin r → ι → κ → A) (w : Fin r → ℝ),
      ∀ i j, N i j = ∑ c, w c ⊗ₜ F c i j := by
  classical
  let er := TensorProduct.piRight ℤ ℝ ℝ (fun _ : κ ↦ A)
  let e := TensorProduct.piRight ℤ ℝ ℝ (fun _ : ι ↦ κ → A)
  obtain ⟨r, w, F, h⟩ := TensorProduct.exists_sum_tmul_eq
    (e.symm (fun i ↦ er.symm (N i)))
  refine ⟨r, F, w, fun i j ↦ ?_⟩
  have he := congrArg (fun x ↦ er (e x i) j) h
  simp only [LinearEquiv.apply_symm_apply, map_sum, Finset.sum_apply] at he
  simpa only [e, er, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul] using he

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (D : A →+* Module.End ℂ V)

omit [Fintype ι] in
/-- The action of a product of rectangular matrices over `ℝ ⊗ A` on tuples of vectors of a
representation is the composition of the actions. -/
theorem sum_realLift_mul_apply [Fintype ν] (N : Matrix ι κ (ℝ ⊗[ℤ] A))
    (N' : Matrix κ ν (ℝ ⊗[ℤ] A)) (v : ν → V) (i : ι) :
    ∑ j, realLift D.toAddMonoidHom ((N * N') i j) (v j) =
      ∑ l, realLift D.toAddMonoidHom (N i l)
        (∑ j, realLift D.toAddMonoidHom (N' l j) (v j)) := by
  simp only [Matrix.mul_apply, map_sum, realLift_mul, LinearMap.sum_apply, Module.End.mul_apply]
  exact Finset.sum_comm

/-- Acting on a tuple by a real combination of rows over `A` equals summing the actions of
their real tensor coefficients. -/
theorem sum_sum_smul_apply_eq_sum_realLift {r : ℕ} (F : Fin r → κ → A) (w : Fin r → ℝ)
    (v : κ → V) :
    ∑ a, ∑ j, (w a : ℂ) • D (F a j) (v j) =
      ∑ j, realLift D.toAddMonoidHom (∑ a, w a ⊗ₜ F a j) (v j) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, LinearMap.sum_apply]
  rfl

/-- The real extension of an additive map sends a product of two finite real combinations
to the double sum of the images of their products, weighted by the products of coefficients. -/
theorem realLift_sum_mul_sum {T : Type*} [AddCommGroup T] [Module ℝ T] (g : A →+ T) {r m : ℕ}
    (μ : Fin r → ℝ) (M : Fin r → A) (w : Fin m → ℝ) (F : Fin m → A) :
    realLift g ((∑ b, μ b ⊗ₜ M b) * ∑ a, w a ⊗ₜ F a) =
      ∑ b, ∑ a, (μ b * w a) • g (M b * F a) := by
  simp only [Finset.sum_mul_sum, map_sum, Algebra.TensorProduct.tmul_mul_tmul, realLift_tmul]

end Coordinates

/-- **The real matrix of the copies**, §5 of *The Abelian Zilber–Pink Conjecture* (24 September
2026), proof of `lemma:fixed-low-point` (`05-minimal.tex`, lines 286–306), over a ring `A` which is
finite over `ℤ` and regular up to positive integers, so that `ℝ ⊗[ℤ] A` is semisimple. Let
`Φ = ∑ a, w a • F a` act on `t + 1` columns, the column `0` being low, and take `c` copies of the
high columns. There is a real matrix `P = ∑ a, w' a • F' a` whose kernel, in every complex
representation, consists of the tuples `(v₁, …, v_c)` for which some `v₀` puts every `(v₀, v_j)`
in the kernel of `Φ`. There is a real matrix `N = ∑ b, μ b • M b` with `P v = N (Φ (v₀, v_j))_j`.
The last identity is stated for additive maps `g j l` on `A` to a real module that do not depend
on the copy `j` in the low column. -/
theorem exists_copies_matrix {A : Type} [Ring A] [Module.Finite ℤ A]
    (h : ∀ x : A, ∃ (y : A) (N : ℕ), 0 < N ∧ x * y * x = N • x) {t m : ℕ}
    (F : Fin m → Fin (t + 1) → Fin (t + 1) → A) (w : Fin m → ℝ) (c : ℕ) :
    ∃ (m' : ℕ) (F' : Fin m' → Fin (c * t) → Fin (c * t) → A) (w' : Fin m' → ℝ) (r : ℕ)
      (M : Fin r → Fin (c * t) → Fin c → Fin (t + 1) → A) (μ : Fin r → ℝ),
      (∀ {V : Type} [AddCommGroup V] [Module ℂ V] (D : A →+* Module.End ℂ V)
        (v : Fin (c * t) → V),
        (∀ q, ∑ a, ∑ q', (w' a : ℂ) • D (F' a q q') (v q') = 0) ↔
          ∃ v₀ : V, ∀ (j : Fin c) (l : Fin (t + 1)), ∑ a, ∑ l', (w a : ℂ) • D (F a l l')
            ((Fin.cons v₀ fun ℓ => v (finProdFinEquiv (j, ℓ)) : Fin (t + 1) → V) l') = 0) ∧
      ∀ {T : Type} [AddCommGroup T] [Module ℝ T] (g : Fin c → Fin (t + 1) → A →+ T),
        (∀ j j', g j 0 = g j' 0) → ∀ q,
          ∑ a, ∑ q', w' a • g (finProdFinEquiv.symm q').1 (finProdFinEquiv.symm q').2.succ
              (F' a q q') =
            ∑ b, ∑ j, ∑ l, ∑ a, ∑ l', (μ b * w a) • g j l' (M b q j l * F a l l') := by
  have hS : IsSemisimpleRing (ℝ ⊗[ℤ] A) := isSemisimpleRing_real_of_regular h
  let Φ (l l' : Fin (t + 1)) : ℝ ⊗[ℤ] A := ∑ a, w a ⊗ₜ F a l l'
  let T₀ : Matrix (Fin c × Fin (t + 1)) (Unit ⊕ Fin (c * t)) (ℝ ⊗[ℤ] A) := fun p =>
    Sum.elim (fun _ => Φ p.2 0) fun q =>
      if (finProdFinEquiv.symm q).1 = p.1 then Φ p.2 (finProdFinEquiv.symm q).2.succ else 0
  have hT₀ (j j' : Fin c) (l : Fin (t + 1)) (ℓ : Fin t) :
      T₀ (j, l) (Sum.inr (finProdFinEquiv (j', ℓ))) = if j' = j then Φ l ℓ.succ else 0 := by
    simp only [T₀, Sum.elim_inr, Equiv.symm_apply_apply]
  obtain ⟨P, N, B, hN, hB⟩ := exists_matrix_ker_projection T₀
  obtain ⟨m', F', w', hP'⟩ := exists_real_matrix_coordinates P
  obtain ⟨r, M, μ, hN'⟩ := exists_real_matrix_coordinates N
  refine ⟨m', F', w', r, fun b q j l => M b q (j, l), μ, ?_, ?_⟩
  · intro V _ _ D v
    -- The action of `T₀` on `(v₀, v)`.
    have hT (x : Unit ⊕ Fin (c * t) → V) (j : Fin c) (l : Fin (t + 1)) :
        ∑ i, realLift D.toAddMonoidHom (T₀ (j, l) i) (x i) =
          ∑ a, ∑ l', (w a : ℂ) • D (F a l l') ((Fin.cons (x (Sum.inl ()))
            fun ℓ => x (Sum.inr (finProdFinEquiv (j, ℓ))) : Fin (t + 1) → V) l') := by
      rw [sum_sum_smul_apply_eq_sum_realLift, Fintype.sum_sum_type, Fin.sum_univ_succ,
        ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single j (fun j' _ hj' => by simp [hT₀, hj']) (by simp)]
      simp only [hT₀, ite_true, Fintype.sum_unique]
      rfl
    simp only [sum_sum_smul_apply_eq_sum_realLift D (fun a => F' a _), ← hP']
    constructor
    · intro h0
      let x : Unit ⊕ Fin (c * t) → V := fun i =>
        ∑ q, realLift D.toAddMonoidHom (Matrix.fromRows B (1 - P) i q) (v q)
      have hx (q : Fin (c * t)) : x (Sum.inr q) = v q := by
        have h1 : matAct D (1 - P) v q = v q := by
          rw [matAct_sub, matAct_one]
          exact (congrArg (v q - ·) (h0 q)).trans (sub_zero _)
        exact h1
      refine ⟨x (Sum.inl ()), fun j l => ?_⟩
      simp only [← hx]
      rw [← hT, ← sum_realLift_mul_apply, hB]
      simp
    · rintro ⟨v₀, hv₀⟩ q
      have h1 := sum_realLift_mul_apply D N T₀ (Sum.elim (fun _ => v₀) v) q
      have h2 (p : Fin c × Fin (t + 1)) : ∑ i, realLift D.toAddMonoidHom (T₀ p i)
          ((Sum.elim (fun _ => v₀) v : Unit ⊕ Fin (c * t) → V) i) = 0 :=
        (hT _ p.1 p.2).trans (hv₀ p.1 p.2)
      simp only [h2, map_zero, Finset.sum_const_zero] at h1
      rw [hN, Fintype.sum_sum_type] at h1
      simpa using h1
  · intro T _ _ g hg q
    have h0 : ∑ j, ∑ l, N q (j, l) * Φ l 0 = 0 := by
      have h2 := congrFun₂ hN q (Sum.inl ())
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h2
      exact h2
    have h1 (j : Fin c) (ℓ : Fin t) :
        ∑ l, N q (j, l) * Φ l ℓ.succ = P q (finProdFinEquiv (j, ℓ)) := by
      have h2 := congrFun₂ hN q (Sum.inr (finProdFinEquiv (j, ℓ)))
      rw [Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_eq_single j (fun j' _ hj' => by simp [hT₀, hj'.symm]) (by simp)] at h2
      simp only [hT₀, ite_true] at h2
      exact h2
    -- The low column contributes nothing.
    have h2 : ∑ j, ∑ l, realLift (g j 0) (N q (j, l) * Φ l 0) = 0 := by
      rcases isEmpty_or_nonempty (Fin c) with _ | ⟨⟨j₀⟩⟩
      · simp
      · simp only [hg _ j₀, ← map_sum, h0, map_zero]
    calc
      _ = ∑ q', realLift (g (finProdFinEquiv.symm q').1 (finProdFinEquiv.symm q').2.succ)
            (P q q') := by
        rw [Finset.sum_comm]
        simp only [hP', map_sum, realLift_tmul]
      _ = ∑ j, ∑ ℓ : Fin t, ∑ l, realLift (g j ℓ.succ) (N q (j, l) * Φ l ℓ.succ) := by
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply, ← h1, map_sum]
      _ = ∑ j, ∑ l, ∑ l', realLift (g j l') (N q (j, l) * Φ l l') := by
        refine Eq.symm (((Finset.sum_congr rfl fun j _ => (Finset.sum_congr rfl fun l _ =>
          Fin.sum_univ_succ _).trans Finset.sum_add_distrib).trans Finset.sum_add_distrib).trans ?_)
        rw [h2, zero_add]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j, ∑ l, ∑ l', ∑ b, ∑ a, (μ b * w a) • g j l' (M b q (j, l) * F a l l') := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun l' _ => ?_
        rw [hN']
        exact realLift_sum_mul_sum _ _ _ _ _
      _ = _ := by
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

end SectionConjecture.Phase2.HighProjection
