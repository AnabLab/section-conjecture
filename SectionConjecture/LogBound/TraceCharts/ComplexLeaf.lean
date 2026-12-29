import SectionConjecture.LogBound.FullRows.Leaf
import SectionConjecture.LogBound.TraceCharts.StepBounds

/-!
# Complex leaf gates and their operator norms

addendum, proof of Proposition L22.1, item (W1); trmark 468–482. At a complex point of the
cover the leaf gate of a window is built over `ℂ` with the instructions of `FullRows.leafGate`.
Arrange the sampled operators of one marking (moving gate ⊗ seed gate at each sample and cusp
branch) in an array. Conjugate its block diagonal by the normalized discrete Fourier transform
on the sample index (openai/math's `Pump.prism`), take the identity on the spectator registers,
reindex to the ports of the modem, and multiply by the template permutation (`leafUnit`).

The Fourier transform is unitary (`op_dft`) and a block diagonal matrix has the largest operator
norm of its blocks (`op_rowBlockDiagonal`), so the leaf gate and its inverse are bounded by the
bounds of the sampled operators and of their inverses (`op_leafUnit`, `op_leafUnit_inv`,
`op_sampled`, `op_sampled_inv`), with
no factor for the number of samples, branches or labels. The prism is multiplicative
(`prism_mul`), so an array of units gives a unit (`prismUnit`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel.ThermalPrice Schanuel.Window
open PeriodBounds HodgeBounds FourierGates OAI.Analysis.MatrixNorm VolumeComparison Groups
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

/-- The normalized discrete Fourier transform is unitary, so its operator norm is at most one. -/
theorem op_dft (n : ℕ) : Op (dft n) 1 := by
  rw [op_iff]
  have h := l2_opNorm_conjTranspose_mul_self (dft n)
  rw [dft_conjTranspose_mul] at h
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := (op_iff _ _).mp Op.one
  nlinarith [norm_nonneg (dft n)]

/-- A block diagonal matrix has the largest operator norm of its blocks. -/
theorem op_rowBlockDiagonal {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [DecidableEq Y] {f : ι → Matrix X Y ℂ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, Op (f i) b) :
    Op (rowBlockDiagonal f) b := by
  rw [op_iff, l2_norm_rowBlockDiagonal]
  exact (pi_norm_le_iff_of_nonneg hb).mpr fun i => (op_iff _ _).mp (h i)

/-- A permutation matrix of `glPerm` has operator norm at most one. -/
theorem op_glPerm {X : Type} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    Op (glPerm ℂ σ).val 1 := by
  rw [glPerm_val]
  exact op_perm σ⁻¹

/-- **The sampled operator** at one sample and branch: the moving gate `gM` tensored with the seed
gate `gS`, as in `FullRows.sampledOp`. Its operator norm is at most the product of theirs. -/
theorem op_sampled {XM XS : Type} [Fintype XM] [DecidableEq XM] [Fintype XS] [DecidableEq XS]
    (gM : (Matrix XM XM ℂ)ˣ) (gS : (Matrix XS XS ℂ)ˣ) {a b : ℝ} (hM : Op gM.val a)
    (hS : Op gS.val b) : Op (glTens (gM, gS)).val (a * b) := by
  rw [glTens_val]
  exact hM.kronecker hS

/-- The inverse of the sampled operator is the tensor product of the inverses. -/
theorem op_sampled_inv {XM XS : Type} [Fintype XM] [DecidableEq XM] [Fintype XS]
    [DecidableEq XS] (gM : (Matrix XM XM ℂ)ˣ) (gS : (Matrix XS XS ℂ)ˣ) {a b : ℝ}
    (hM : Op gM⁻¹.val a) (hS : Op gS⁻¹.val b) : Op (glTens (gM, gS))⁻¹.val (a * b) := by
  rw [← map_inv, Prod.inv_mk, glTens_val]
  exact hM.kronecker hS

section Prism

variable {X : Type} [Fintype X] [DecidableEq X] {n d : ℕ}

/-- **The Fourier change of an array.** If every block is bounded by `b`, so is the prism. -/
theorem op_prism {A : Fin n → Fin d → Matrix X X ℂ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ l c, Op (A l c) b) : Op (Pump.prism A) b := by
  have hd : Op (dft n ⊗ₖ (1 : Matrix (Fin d × X) (Fin d × X) ℂ)) 1 := (op_dft n).kronecker_one
  have hd' : Op ((dft n)ᴴ ⊗ₖ (1 : Matrix (Fin d × X) (Fin d × X) ℂ)) 1 :=
    (op_dft n).conjTranspose.kronecker_one
  have hr : Op (rowBlockDiagonal fun l => rowBlockDiagonal (A l)) b :=
    op_rowBlockDiagonal hb fun l => op_rowBlockDiagonal hb (h l)
  simpa [Pump.prism] using (hd.mul hr).mul hd'

theorem prism_mul (A B : Fin n → Fin d → Matrix X X ℂ) :
    Pump.prism A * Pump.prism B = Pump.prism fun l c => A l c * B l c := by
  have hu : ((dft n)ᴴ ⊗ₖ (1 : Matrix (Fin d × X) (Fin d × X) ℂ)) * (dft n ⊗ₖ 1) = 1 := by
    rw [← mul_kronecker_mul, dft_conjTranspose_mul, Matrix.one_mul, one_kronecker_one]
  have hr : (rowBlockDiagonal fun l => rowBlockDiagonal (A l)) *
      (rowBlockDiagonal fun l => rowBlockDiagonal (B l)) =
      rowBlockDiagonal fun l => rowBlockDiagonal fun c => A l c * B l c := by
    rw [← rowBlockDiagonal_mul]
    congr 1
    funext l
    rw [← rowBlockDiagonal_mul]
  simp only [Pump.prism, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((dft n)ᴴ ⊗ₖ _), hu, Matrix.one_mul, ← Matrix.mul_assoc _ _ (_ ⊗ₖ _),
    hr]

theorem prism_one : Pump.prism (fun _ _ => (1 : Matrix X X ℂ) : Fin n → Fin d → _) = 1 := by
  simp only [Pump.prism, rowBlockDiagonal_one, Matrix.mul_one]
  rw [← mul_kronecker_mul, dft_mul_conjTranspose, Matrix.one_mul, one_kronecker_one]

/-- The prism of an array of units, as a unit. -/
def prismUnit (g : Fin n → Fin d → (Matrix X X ℂ)ˣ) :
    (Matrix (Pump.Hub n d X) (Pump.Hub n d X) ℂ)ˣ where
  val := Pump.prism fun l c => (g l c).val
  inv := Pump.prism fun l c => (g l c)⁻¹.val
  val_inv := by simp [prism_mul, prism_one]
  inv_val := by simp [prism_mul, prism_one]

variable {A P : Type} [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]

/-- **The complex leaf gate**: the prism of the sampled operators, the identity on the registers
`A`, reindexed to the ports `P` by `eM`, followed by the template permutation `τ`, as in
`FullRows.leafGate`. -/
def leafUnit (eM : Pump.Hub n d X × A ≃ P) (τ : Equiv.Perm P)
    (g : Fin n → Fin d → (Matrix X X ℂ)ˣ) : (Matrix P P ℂ)ˣ :=
  glPerm ℂ τ * glReindex eM (glTens (prismUnit g, 1))

/-- **The leaf gate is bounded** by the bound of the sampled operators. -/
theorem op_leafUnit (eM : Pump.Hub n d X × A ≃ P) (τ : Equiv.Perm P)
    {g : Fin n → Fin d → (Matrix X X ℂ)ˣ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ l c, Op (g l c).val b) :
    Op (leafUnit eM τ g).val b := by
  have hp : Op (prismUnit g).val b := op_prism hb h
  have ht : Op ((prismUnit g).val ⊗ₖ (1 : Matrix A A ℂ)) b := hp.kronecker_one
  have hre : Op (glReindex eM (glTens (prismUnit g, 1))).val b := by
    rw [glReindex_val, glTens_val]
    exact ht.reindex eM.symm eM.symm
  simpa [leafUnit] using (op_glPerm τ).mul hre

/-- **The inverse leaf gate is bounded** by the bound of the inverse sampled operators. -/
theorem op_leafUnit_inv (eM : Pump.Hub n d X × A ≃ P) (τ : Equiv.Perm P)
    {g : Fin n → Fin d → (Matrix X X ℂ)ˣ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ l c, Op (g l c)⁻¹.val b) :
    Op (leafUnit eM τ g)⁻¹.val b := by
  have hp : Op (prismUnit g)⁻¹.val b := op_prism hb h
  have ht : Op ((prismUnit g)⁻¹.val ⊗ₖ (1 : Matrix A A ℂ)) b := hp.kronecker_one
  have hre : Op (glReindex eM (glTens ((prismUnit g)⁻¹, 1))).val b := by
    rw [glReindex_val, glTens_val]
    exact ht.reindex eM.symm eM.symm
  have he : (leafUnit eM τ g)⁻¹ = glReindex eM (glTens ((prismUnit g)⁻¹, 1)) * glPerm ℂ τ⁻¹ := by
    have h1 : ((prismUnit g)⁻¹, (1 : (Matrix A A ℂ)ˣ)) = (prismUnit g, 1)⁻¹ := by simp
    rw [h1, map_inv glTens, map_inv (glReindex eM), map_inv (glPerm ℂ), leafUnit,
      _root_.mul_inv_rev]
  rw [he]
  simpa using hre.mul (op_glPerm τ⁻¹)

end Prism

end
end SectionConjecture.LogBound.TraceCharts
