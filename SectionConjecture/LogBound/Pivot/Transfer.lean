import SectionConjecture.LogBound.Pivot.Tags

/-!
# Changing the placement of the leaf ports

Lemma 22.2 (`lem:pivot`). The [S] column cost controls the transfer
between nested tags and a single synchronized label.
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation


namespace Slots

variable {M N P : PortLayout} {J : Type}
  (F : Slots M N J) (G : Slots M P J)

/-- Project to one copy of the common input. -/
def read (j : J) : Matrix M.port N.port ℂ := probe (F.pick j)

/-- Read the specified coordinates. -/
theorem read_apply (j : J) (v : N.port → ℂ) :
    F.read j *ᵥ v = v ∘ F.pick j := probe_mulVec ..

/-- A write to a different leaf has no effect. -/
theorem read_write_ne {i j : J} (h : i ≠ j) :
    F.read i * (F.read j)ᵀ = 0 := by
  classical
  rw [read, read, probe_mul]
  ext x y
  rw [submatrix_apply, transpose_apply, probe_apply, ite_eq_right]
  · rfl
  · exact fun e => h (congrArg Prod.fst (F.inj (a₁ := (i, x)) (a₂ := (j, y)) e.symm))

/-- A write to this leaf recovers its input exactly. -/
theorem read_write [DecidableEq M.port] (j : J) :
    F.read j * (F.read j)ᵀ = 1 := by
  classical
  rw [read, probe_mul]
  ext x y
  simp [probe_apply, one_apply, (F.injective j).eq_iff, eq_comm]

variable [Fintype J]

/-- Transfer between the two placements, zero off the selected coordinates. -/
def transfer : Matrix P.port N.port ℂ := ∑ j, (G.read j)ᵀ * F.read j

/-- A transfer preserves every input simultaneously. -/
theorem transfer_read (i : J) (v : N.port → ℂ) :
    (F.transfer G *ᵥ v) ∘ G.pick i = v ∘ F.pick i := by
  classical
  rw [← G.read_apply, ← F.read_apply, mulVec_mulVec, transfer, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc]
  rw [Finset.sum_eq_single i, G.read_write, Matrix.one_mul]
  · intro j _ h
    rw [G.read_write_ne (Ne.symm h), Matrix.zero_mul]
  · simp

/-- Cost per direction depends only on the radii and leaf count.
No dimension of the original register appears. -/
theorem transfer_cost [Nonempty J] {t : ℝ} (ht : 0 < t) :
    Cost t N P (F.transfer G) ((2 * max N.rad P.rad + t) * bits J) := by
  have one (j : J) : Cost t N M (F.read j) 0 :=
    Cost.probe t (F.injective j) (F.loc j)
  have two (j : J) : Cost t P M (G.read j) 0 :=
    Cost.probe t (G.injective j) (G.loc j)
  have each (j : J) : Cost t N P ((G.read j)ᵀ * F.read j) 0 := by
    simpa using (two j).transpose.mul (one j)
  simpa only [transfer, zero_add] using Cost.sum ht each

end Slots

end
end SectionConjecture.LogBound.Pivot
