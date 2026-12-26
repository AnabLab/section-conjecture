import SectionConjecture.LogBound.AbelianPanel.Betti
import Mathlib.Topology.Separation.Lemmas

/-!
# Boundary column and absolute rows of a two-section period matrix

The inclusion of the boundary line and the projection onto absolute
cohomology determine every entry except the relative periods.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Transcendence Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable (R : Type) [CommRing R] (ι : Type)

/-- Matrix of the boundary line in an adapted basis. -/
def inclusion : Matrix (Unit ⊕ ι) Unit R :=
  Matrix.of fun i _ => Sum.elim (fun _ => 1) (fun _ => 0) i

variable [DecidableEq ι]

/-- Matrix of restriction to absolute cohomology. -/
def projection : Matrix ι (Unit ⊕ ι) R :=
  Matrix.of fun i => Sum.elim (fun _ => 0) (fun j => if i = j then 1 else 0)

variable {R ι} [Fintype ι] {M : Type} [AddCommGroup M] [Module R M]

omit [DecidableEq ι] in
lemma expresses_inclusion {x : Unit → M} {b : Unit ⊕ ι → M}
    (h : b (.inl ()) = x ()) : Expresses (inclusion R ι) x b := by
  constructor
  rintro ⟨⟩
  simp [Fintype.sum_sum_type, inclusion, h]

lemma expresses_projection {x : Unit ⊕ ι → M} {b : ι → M}
    (h₀ : x (.inl ()) = 0) (h : ∀ j, x (.inr j) = b j) :
    Expresses (projection R ι) x b := by
  constructor
  rintro (⟨⟩ | j) <;> simp [projection, h₀, h]

/-- The measured row of relative periods is all that remains once the two
squares are known. -/
lemma block_form {P : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} {Ω : Matrix ι ι ℂ}
    {s : R →+* ℂ}
    (hi : P * (inclusion R ι).map s = (inclusion ℚ ι).map (algebraMap ℚ ℂ) * (1 : Matrix Unit Unit ℂ))
    (hp : Ω * (projection R ι).map s = (projection ℚ ι).map (algebraMap ℚ ℂ) * P) :
    P = Matrix.fromBlocks 1 (Matrix.of fun _ j => P (.inl ()) (.inr j)) 0 Ω := by
  ext i j
  rcases j with ⟨⟩ | j
  · have h := congrArg (fun M : Matrix (Unit ⊕ ι) Unit ℂ => M i ()) hi
    rcases i with ⟨⟩ | i <;>
      simpa [inclusion, Matrix.mul_apply, Fintype.sum_sum_type] using h
  · rcases i with ⟨⟩ | i
    · rfl
    · have h := congrArg (fun M : Matrix ι (Unit ⊕ ι) ℂ => M i (.inr j)) hp
      simpa [apply_ite Rat.cast, projection, Matrix.mul_apply, Fintype.sum_sum_type] using h.symm

section

variable {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {m n : Type}
  [Fintype n] [DecidableEq n]

/-- A continuous comparison whose Betti matrix is rational at every mark
has the same Betti matrix as it does at the base mark. -/
lemma fixed_square {U : X → Matrix m n ℂ} {P : X → GL n ℂ}
    (hu : Continuous U) (hp : Continuous P)
    (rat : ∀ x, ∃ B : Matrix m n ℚ, U x = B.map (algebraMap ℚ ℂ) * (P x).val)
    (x₀ : X) (B : Matrix m n ℚ) (h : U x₀ = B.map (algebraMap ℚ ℂ) * (P x₀).val)
    (x : X) : U x = B.map (algebraMap ℚ ℂ) * (P x).val := by
  let V (s : X) := U s * (P s)⁻¹.val
  have hc : Continuous V := hu.matrix_mul (Units.continuous_val.comp hp.inv)
  have hV (s : X) (A : Matrix m n ℚ) (hs : U s = A.map (algebraMap ℚ ℂ) * (P s).val) :
      V s = A.map (algebraMap ℚ ℂ) := by
    simp [V, hs, Matrix.mul_assoc]
  have he : V x = V x₀ := by
    ext i j
    let v (s : X) := V s i j
    have cv : Continuous v := (continuous_apply j).comp ((continuous_apply i).comp hc)
    have sub : Set.range v ⊆ Set.range (algebraMap ℚ ℂ) := by
      rintro _ ⟨s, rfl⟩
      obtain ⟨A, hA⟩ := rat s
      exact ⟨A i j, by unfold v; rw [hV s A hA]; rfl⟩
    have ss := (Set.countable_range _).isTotallyDisconnected _ sub (isPreconnected_range cv)
    exact ss (Set.mem_range_self x) (Set.mem_range_self x₀)
  rw [← hV x₀ B h, ← he]
  simp [V, Matrix.mul_assoc]

end

end SectionConjecture.LogBound.AbelianPanel
