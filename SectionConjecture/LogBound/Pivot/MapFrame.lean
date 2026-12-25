import SectionConjecture.LogBound.Pivot.Columns
import SectionConjecture.LogBound.Pivot.Gates

/-!
# Frames under a change of scalars

Lemma 22.2 (`lem:pivot`). The reduced row of a frame is built from the chosen scalar inverse,
the gates and the fills by sums and products. So it commutes with every ring homomorphism of the
blocks: evaluating the blocks at a point (on the series that converge there) gives the reduced
row of the evaluated frame, with the same chosen columns.

* `Frame.ext`: frames with the same matrix, chosen columns and inverse are equal.
* `Frame.map_map`, `Frame.map_congr`: changes of scalars compose; the change only depends on the
  homomorphism.
* `Frame.map_internal`: the internal row of the image is the image of the internal row.
* `Frame.gated_map`: gating and a change of scalars commute, for a homomorphism of the block
  rings that carries the scalar blocks to scalar blocks.
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

variable {I J Y : Type} [Fintype I] [DecidableEq I]

namespace Frame

section Ring

variable {R R' R'' : Type} [Ring R] [Ring R'] [Ring R'']

/-- Frames with the same matrix, chosen columns and inverse are equal. -/
theorem ext {F G : Frame R I J} (hA : F.A = G.A) (hj : F.j = G.j) (hQ : F.Q = G.Q) : F = G := by
  cases F
  cases G
  cases hA
  cases hj
  cases hQ
  rfl

/-- Two changes of scalars compose. -/
theorem map_map (F : Frame R I J) (f : R →+* R') (g : R' →+* R'') :
    (F.map f).map g = F.map (g.comp f) :=
  ext (Matrix.map_map ..) rfl (Units.ext (Matrix.map_map ..))

/-- The change of scalars depends only on the homomorphism. -/
theorem map_congr (F : Frame R I J) {f g : R →+* R'} (h : f = g) : F.map f = F.map g := by
  rw [h]

/-- **The internal row of the image is the image of the internal row.** -/
theorem map_internal (F : Frame R I J) (f : R →+* R') (D : Matrix I Y R) :
    (F.map f).internal (D.map f) = (F.internal D).map f := by
  rw [internal, internal, fromCols_map, Matrix.map_mul, Matrix.map_mul, map_inverse]
  rfl

end Ring

section Gated

variable {X X' K K' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [CommRing K] [CommRing K']

/-- **Gating and a change of scalars commute**, for a homomorphism `Ψ` of the block rings that
carries the scalar block of `k` to the scalar block of `f k`. -/
theorem gated_map (F : Frame K I J) (V : J → (Matrix X X K)ˣ) (f : K →+* K')
    (Ψ : Matrix X X K →+* Matrix X' X' K')
    (hΨ : ∀ k, Ψ (Matrix.scalar X k) = Matrix.scalar X' (f k)) :
    (F.gated V).map Ψ = (F.map f).gated fun j => Units.map Ψ.toMonoidHom (V j) := by
  refine ext ?_ rfl (Units.ext ?_)
  · funext i j
    change Ψ (F.A i j • (V j).val) = f (F.A i j) • Ψ (V j).val
    rw [Matrix.smul_eq_diagonal_mul, ← Matrix.scalar_apply, map_mul, hΨ, Matrix.scalar_apply,
      ← Matrix.smul_eq_diagonal_mul]
  · change ((F.Q.val.map (Matrix.scalar X)) * diagonal fun i => (V (F.j i)).val).map Ψ =
      (F.Q.val.map f).map (Matrix.scalar X') * diagonal fun i => Ψ (V (F.j i)).val
    rw [Matrix.map_mul, Matrix.map_map, Matrix.map_map, diagonal_map (map_zero Ψ)]
    congr 2
    funext k
    exact hΨ k

end Gated

end Frame

end

end SectionConjecture.LogBound.Pivot
