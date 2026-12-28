import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import SectionConjecture.Phase2.HighProjection.RealSemisimple

/-!
# A complementary real matrix

§2, `lemma:real-calculus`, and §3, `lemma:projection`, of *The Abelian Zilber–Pink Conjecture*
(24 September 2026). Let `A` be the endomorphism ring. A column of elements of `ℝ ⊗ A` has a
matrix `Φ` over `ℝ ⊗ A` whose kernel, in every complex representation, is the image of the
column. This is regularity of the matrix ring over the semisimple ring `ℝ ⊗ A`. The matrix is a
real combination of matrices over `A`.
-/

open scoped TensorProduct

namespace SectionConjecture.Phase2.HighProjection

noncomputable section

section RealExtension

variable {A : Type*} [Ring A] {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- Extension of an additive map to real coefficients. -/
def realLift (g : A →+ T) : ℝ ⊗[ℤ] A →+ T :=
  (g.toIntLinearMap.liftBaseChange ℝ).toAddMonoidHom

/-- The real extension sends a pure tensor to the corresponding scalar multiple. -/
@[simp] theorem realLift_tmul (g : A →+ T) (c : ℝ) (a : A) : realLift g (c ⊗ₜ a) = c • g a := rfl

/-- Multiplication by `c ⊗ a` gives `c` times the extension after right multiplication by `a`. -/
theorem realLift_mul_tmul (g : A →+ T) (x : ℝ ⊗[ℤ] A) (c : ℝ) (a : A) :
    realLift g (x * c ⊗ₜ a) = c • realLift (g.comp (AddMonoidHom.mulRight a)) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, smul_add]
  | tmul b a' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, realLift_tmul, realLift_tmul, smul_smul, mul_comm]
    rfl

/-- Elements of `ℝ ⊗ A` are real combinations of a finite family that spans `A`. -/
theorem exists_real_coordinates [Module.Finite ℤ A] :
    ∃ (q : ℕ) (s : Fin q → A), ∀ x : ℝ ⊗[ℤ] A, ∃ w : Fin q → ℝ, x = ∑ c, w c ⊗ₜ s c := by
  obtain ⟨q, f, hf⟩ := Module.Finite.exists_fin' ℤ A
  let s : Fin q → A := fun c => f (Pi.single c 1)
  have hs (a : A) : ∃ n : Fin q → ℤ, a = ∑ c, n c • s c := by
    obtain ⟨n, rfl⟩ := hf a
    refine ⟨n, ?_⟩
    simp only [s, ← map_smul, ← map_sum]
    congr 1
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨q, s, fun x => ?_⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨w', rfl⟩ := hy
    exact ⟨w + w', by simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]⟩
  | tmul c a =>
    obtain ⟨n, rfl⟩ := hs a
    refine ⟨fun i => n i • c, ?_⟩
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul _ _ _).symm

end RealExtension

section Representation

variable {A : Type*} [Ring A] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (D : A →+* Module.End ℂ V)

/-- The real extension of a ring representation preserves multiplication. -/
theorem realLift_mul (x y : ℝ ⊗[ℤ] A) :
    realLift D.toAddMonoidHom (x * y) =
      realLift D.toAddMonoidHom x * realLift D.toAddMonoidHom y := by
  let F := Algebra.TensorProduct.lift (Algebra.ofId ℝ (Module.End ℂ V)) D.toIntAlgHom
    (fun c a => Algebra.commutes c (D a))
  have he (z : ℝ ⊗[ℤ] A) : realLift D.toAddMonoidHom z = F z := by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']
    | tmul c a => exact (Algebra.smul_def c (D a))
  rw [he, he, he, map_mul]

variable {t : ℕ}

/-- The action of a matrix over `ℝ ⊗ A` on a power of the representation. -/
def matAct (N : Matrix (Fin t) (Fin t) (ℝ ⊗[ℤ] A)) (v : Fin t → V) (l : Fin t) : V :=
  ∑ j, realLift D.toAddMonoidHom (N l j) (v j)

/-- A product of matrices acts by successive application of the two matrix actions. -/
theorem matAct_mul (N N' : Matrix (Fin t) (Fin t) (ℝ ⊗[ℤ] A)) (v : Fin t → V) :
    matAct D (N * N') v = matAct D N (matAct D N' v) := by
  funext l
  simp only [matAct, Matrix.mul_apply, map_sum, realLift_mul, LinearMap.sum_apply,
    Module.End.mul_apply]
  exact Finset.sum_comm

/-- The identity matrix acts as the identity on tuples. -/
theorem matAct_one (v : Fin t → V) : matAct D (1 : Matrix (Fin t) (Fin t) (ℝ ⊗[ℤ] A)) v = v := by
  classical
  funext l
  rw [matAct, Finset.sum_eq_single l]
  · rw [Matrix.one_apply_eq, Algebra.TensorProduct.one_def, realLift_tmul, one_smul]
    exact LinearMap.congr_fun (map_one D) _
  · intro j _ hj
    rw [Matrix.one_apply_ne hj.symm, map_zero, LinearMap.zero_apply]
  · exact fun h => absurd (Finset.mem_univ l) h

/-- The action of a difference of matrices is the difference of their actions. -/
theorem matAct_sub (N N' : Matrix (Fin t) (Fin t) (ℝ ⊗[ℤ] A)) (v : Fin t → V) :
    matAct D (N - N') v = matAct D N v - matAct D N' v := by
  funext l
  simp only [matAct, Matrix.sub_apply, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib,
    Pi.sub_apply]

end Representation

/-- **The complementary matrix.** Let `a j b` be elements of `A` and `z b` real numbers. There
are matrices `F c` over `A` and real numbers `w c` such that `∑ c, w c • F c` annihilates the
column `∑ b, z b • a j b`, and such that its kernel is the image of the column in every complex
representation. -/
theorem exists_complementary_matrix {A : Type} [Ring A] [Module.Finite ℤ A]
    (h : ∀ x : A, ∃ (y : A) (N : ℕ), 0 < N ∧ x * y * x = N • x) {t m : ℕ} [Nonempty (Fin t)]
    (a : Fin t → Fin m → A) (z : Fin m → ℝ) :
    ∃ (r : ℕ) (F : Fin r → Fin t → Fin t → A) (w : Fin r → ℝ),
      (∀ {T : Type} [AddCommGroup T] [Module ℝ T] (g : A →+ T) (l : Fin t),
        ∑ j, ∑ b, ∑ c, (w c * z b) • g (F c l j * a j b) = 0) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (D : A →+* Module.End ℂ V) (v : Fin t → V),
        (∀ l, ∑ c, ∑ j, (w c : ℂ) • D (F c l j) (v j) = 0) ↔
          ∃ x : V, ∀ j, v j = ∑ b, (z b : ℂ) • D (a j b) x := by
  classical
  have hS : IsSemisimpleRing (ℝ ⊗[ℤ] A) := isSemisimpleRing_real_of_regular h
  let M : Matrix (Fin t) (Fin t) (ℝ ⊗[ℤ] A) := fun j _ => ∑ b, z b ⊗ₜ a j b
  obtain ⟨X, hX⟩ := exists_mul_mul_eq_of_isSemisimpleRing M
  let Φ : Matrix (Fin t) (Fin t) (ℝ ⊗[ℤ] A) := 1 - M * X
  have hΦM : Φ * M = 0 := by rw [sub_mul, one_mul, hX, sub_self]
  obtain ⟨q, s, hs⟩ := exists_real_coordinates (A := A)
  choose W hW using fun l j => hs (Φ l j)
  let I := Fin t × Fin t × Fin q
  let ε := Fintype.equivFin I
  let F₀ : I → Fin t → Fin t → A := fun c l j => if c.1 = l ∧ c.2.1 = j then s c.2.2 else 0
  let w₀ : I → ℝ := fun c => W c.1 c.2.1 c.2.2
  have key {T : Type} [AddCommGroup T] [Module ℝ T] (g : A →+ T) (l j : Fin t) :
      ∑ c, w₀ (ε.symm c) • g (F₀ (ε.symm c) l j) = realLift g (Φ l j) := by
    rw [Equiv.sum_comp ε.symm fun c => w₀ c • g (F₀ c l j), hW l j, map_sum,
      Fintype.sum_prod_type, Finset.sum_eq_single l, Fintype.sum_prod_type,
      Finset.sum_eq_single j]
    · simp [F₀, w₀]
    · intro j' _ hj'
      simp [F₀, hj']
    · exact fun h => absurd (Finset.mem_univ j) h
    · intro l' _ hl'
      simp [F₀, hl']
    · exact fun h => absurd (Finset.mem_univ l) h
  refine ⟨Fintype.card I, fun c => F₀ (ε.symm c), fun c => w₀ (ε.symm c), ?_, ?_⟩
  · intro T _ _ g l
    obtain ⟨i⟩ := ‹Nonempty (Fin t)›
    have h1 : realLift g ((Φ * M) l i) = 0 := by rw [hΦM, Matrix.zero_apply, map_zero]
    rw [← h1, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [M, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [realLift_mul_tmul, ← key, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, mul_comm]
    rfl
  · intro V _ _ D v
    have hM (v : Fin t → V) (j : Fin t) :
        matAct D M v j = ∑ b, (z b : ℂ) • D (a j b) (∑ i, v i) := by
      simp only [matAct, M, map_sum, realLift_tmul, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.smul_sum]
      rw [Finset.sum_comm]
      rfl
    have hΦ (l : Fin t) : ∑ c, ∑ j, (w₀ (ε.symm c) : ℂ) • D (F₀ (ε.symm c) l j) (v j) =
        matAct D Φ v l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← key, LinearMap.sum_apply]
      rfl
    simp only [hΦ]
    constructor
    · intro h0
      have h1 : v = matAct D M (matAct D X v) := by
        have h2 : matAct D Φ v = 0 := funext h0
        rw [matAct_sub, matAct_one, matAct_mul, sub_eq_zero] at h2
        exact h2
      exact ⟨∑ i, matAct D X v i, fun j => by rw [← hM, ← h1]⟩
    · rintro ⟨x, hx⟩ l
      obtain ⟨i⟩ := ‹Nonempty (Fin t)›
      have h1 : v = matAct D M (Pi.single i x) := by
        funext j
        rw [hM, hx, Finset.sum_pi_single']
        simp
      rw [h1, ← matAct_mul, hΦM]
      simp [matAct]

end

end SectionConjecture.Phase2.HighProjection
