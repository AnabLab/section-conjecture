import SectionConjecture.AbelianVarieties.Cube.Parallelogram

/-!
# Theorem of the cube: height consequences

* `pullback_two`: `[2]^* L ≅ L^3 ⊗ [-1]^* L` (`AV.PullbackTwo.pullback_two`).
* `exists_abs_sym_parallelogram_le`: the parallelogram law up to `O(1)` for `h + h ∘ [-1]`
  (`AV.Parallelogram.exists_abs_sym_parallelogram_le`).
* `exists_abs_two_nsmul_le`: `h(2y) = 3 h(y) + h(-y) + O(1)`, from `pullback_two` and the Weil
  height machine (`SectionConjecture.Standard.WeilHeight`).
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence SectionConjecture
open scoped MonObj

namespace SectionConjecture.AV

/-- `[2]^* L ≅ L^3 ⊗ [-1]^* L` for every line bundle `L` on an abelian variety.

Mumford, *Abelian Varieties*, §6, Corollary 3; Milne, *Abelian Varieties*, Corollary 5.4. -/
theorem pullback_two {k : Type} [Field k] (A : AbVar k) (L : A.sch.left.Line) :
    (Scheme.Hom.lineMap (𝟙 A.sch * 𝟙 A.sch).left L).Isomorphic
      (L ^ 3 * Scheme.Hom.lineMap (GrpObj.inv : A.sch ⟶ A.sch).left L) :=
  PullbackTwo.pullback_two A L

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]} [FiniteDimensional ℚ F]
  (A : AbVar F) {σ : Type} [Finite σ] {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}

local notation "F̄" => algebraicClosure F ℂ_[p]

/-- For `h̃ = h + h ∘ [-1]` with `h` the Weil height of `s`,
`h̃(y+z) + h̃(y-z) = 2 h̃(y) + 2 h̃(z) + O(1)` on the algebraic points.

Mumford, *Abelian Varieties*, §6, Corollary 2; Hindry–Silverman, *Diophantine Geometry*,
proof of Theorem B.5.1. -/
theorem exists_abs_sym_parallelogram_le (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y z : A.Point F̄,
      let h := fun x : A.Point ℂ_[p] => AV.weilHeight s x + AV.weilHeight s (-x)
      |h (A.map F̄.val y + A.map F̄.val z) + h (A.map F̄.val y - A.map F̄.val z) -
        2 * h (A.map F̄.val y) - 2 * h (A.map F̄.val z)| ≤ C :=
  Parallelogram.exists_abs_sym_parallelogram_le A hs

/-- `h(2y) = 3 h(y) + h(-y) + O(1)` on the algebraic points, for the Weil height `h` of `s`.

Hindry–Silverman, *Diophantine Geometry*, proof of Theorem B.5.1. -/
theorem exists_abs_two_nsmul_le (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y : A.Point F̄,
      |AV.weilHeight s (2 • A.map F̄.val y) - 3 * AV.weilHeight s (A.map F̄.val y) -
        AV.weilHeight s (-A.map F̄.val y)| ≤ C := by
  have ht := hs.pull (𝟙 A.sch * 𝟙 A.sch).left
  have hi := hs.pull (GrpObj.inv : A.sch ⟶ A.sch).left
  have hu := ((hs.mul hs).mul hs).mul hi
  rw [← pow_three'] at hu
  obtain ⟨C, hC⟩ := Standard.exists_abs_weilHeight_sub_le A ht hu (pullback_two A L)
  refine ⟨C, fun y => ?_⟩
  have := hC y
  rw [Standard.weilHeight_mul A ((hs.mul hs).mul hs) hi, Standard.weilHeight_mul A (hs.mul hs) hs,
    Standard.weilHeight_mul A hs hs] at this
  have e2 : (Additive.ofMul (Additive.toMul (A.map F̄.val y) ≫ (𝟙 A.sch * 𝟙 A.sch)) :
      A.Point ℂ_[p]) = 2 • A.map F̄.val y := by
    rw [MonObj.comp_mul, Category.comp_id]
    exact (two_nsmul _).symm
  have ei : (Additive.ofMul (Additive.toMul (A.map F̄.val y) ≫ (GrpObj.inv : A.sch ⟶ A.sch)) :
      A.Point ℂ_[p]) = -A.map F̄.val y := by
    rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id]
    rfl
  have a1 : AV.weilHeight (fun i => (𝟙 A.sch * 𝟙 A.sch).left.rawMap (s i)) (A.map F̄.val y) =
      AV.weilHeight s (2 • A.map F̄.val y) := by
    rw [weilHeight_pull', e2]
    rfl
  have a2 : AV.weilHeight (fun i => (GrpObj.inv : A.sch ⟶ A.sch).left.rawMap (s i))
      (A.map F̄.val y) = AV.weilHeight s (-A.map F̄.val y) := by
    rw [weilHeight_pull', ei]
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

end SectionConjecture.AV
