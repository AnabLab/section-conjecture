import SectionConjecture.AbelianVarieties.Cube.PullbackTwo
import SectionConjecture.AbelianVarieties.Cube.Product

/-!
# The parallelogram law for the symmetrised Weil height

On `A × A`, with projections `p₁, p₂`, sum `m = p₁ p₂` and difference `d = p₁ p₂⁻¹`, the
theorem of the cube (`AV.CubeAlgebra.value_mul_mul_value_mul_inv` over `k̄`, carried back
by the bridge and descended by `AV.Descent`) gives
`m^* L ⊗ d^* L ≅ p₁^* L ⊗ p₁^* L ⊗ p₂^* L ⊗ (p₂⁻¹)^* L`. With the Weil height machine
this is `h(y+z) + h(y-z) = 2 h(y) + h(z) + h(-z) + O(1)`; adding the same at `(-y, -z)` gives
the law for `h + h ∘ [-1]`.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence SectionConjecture
open scoped MonObj

namespace SectionConjecture.AV.Parallelogram

open SectionConjecture.AV.AbVarBC SectionConjecture.AV.AbVarProd SectionConjecture.AV.PullbackTwo
open OAI.AlgebraicGeometry.Quotients.FiniteDescent

section Cube

variable {k : Type} [Field k] (A : AbVar k)

/-- `m^* L ⊗ d^* L ≅ p₁^* L ⊗ p₁^* L ⊗ p₂^* L ⊗ (p₂⁻¹)^* L` on `A × A`
(Mumford, *Abelian Varieties*, §6, Corollary 2). -/
theorem pullback_add_sub (L : A.sch.left.Line) :
    ((p₁ * p₂ : (prod A).sch ⟶ A.sch).left.lineMap L *
        (p₁ * p₂⁻¹ : (prod A).sch ⟶ A.sch).left.lineMap L).Isomorphic
      ((p₁ : (prod A).sch ⟶ A.sch).left.lineMap L * (p₁ : (prod A).sch ⟶ A.sch).left.lineMap L *
        (p₂ : (prod A).sch ⟶ A.sch).left.lineMap L *
        (p₂⁻¹ : (prod A).sch ⟶ A.sch).left.lineMap L) := by
  have h := CubeAlgebra.value_mul_mul_value_mul_inv (bc A)
    (Bridge.toLineBundle ((π A).lineMap L)) (bcHom (B := prod A) p₁) (bcHom (B := prod A) p₂)
  rw [← bcHom_inv, ← bcHom_mul, ← bcHom_mul, sq, value_bcHom, value_bcHom, value_bcHom,
    value_bcHom, value_bcHom, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul, ← map_mul, ← map_mul, Bridge.toPic_eq_iff] at h
  rw [isomorphic_iff_mul_inv]
  refine Descent.isomorphic_one_of_pullback (K := AlgebraicClosure k) (prod A).sch.hom _ ?_
  rw [map_mul, map_inv, ← isomorphic_iff_mul_inv]
  exact h

end Cube

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]} [FiniteDimensional ℚ F]
  (A : AbVar F) {σ : Type} [Finite σ] {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}

local notation "F̄" => algebraicClosure F ℂ_[p]

section Heights

variable {A}

omit [FiniteDimensional ℚ F] [Finite σ]

theorem wh_add (y z : A.Point F̄) :
    AV.weilHeight (fun i => (p₁ * p₂ : (prod A).sch ⟶ A.sch).left.rawMap (s i))
        ((prod A).map F̄.val (pt y z)) =
      AV.weilHeight s (A.map F̄.val y + A.map F̄.val z) := by
  rw [map_pt, weilHeight_pull', pt_add]

theorem wh_sub (y z : A.Point F̄) :
    AV.weilHeight (fun i => (p₁ * p₂⁻¹ : (prod A).sch ⟶ A.sch).left.rawMap (s i))
        ((prod A).map F̄.val (pt y z)) =
      AV.weilHeight s (A.map F̄.val y - A.map F̄.val z) := by
  rw [map_pt, weilHeight_pull', pt_sub]

theorem wh_p₁ (y z : A.Point F̄) :
    AV.weilHeight (fun i => (p₁ : (prod A).sch ⟶ A.sch).left.rawMap (s i))
        ((prod A).map F̄.val (pt y z)) = AV.weilHeight s (A.map F̄.val y) := by
  rw [map_pt, weilHeight_pull', pt_p₁]

theorem wh_p₂ (y z : A.Point F̄) :
    AV.weilHeight (fun i => (p₂ : (prod A).sch ⟶ A.sch).left.rawMap (s i))
        ((prod A).map F̄.val (pt y z)) = AV.weilHeight s (A.map F̄.val z) := by
  rw [map_pt, weilHeight_pull', pt_p₂]

theorem wh_neg (y z : A.Point F̄) :
    AV.weilHeight (fun i => (p₂⁻¹ : (prod A).sch ⟶ A.sch).left.rawMap (s i))
        ((prod A).map F̄.val (pt y z)) = AV.weilHeight s (-A.map F̄.val z) := by
  rw [map_pt, weilHeight_pull']
  congr 1
  change Additive.ofMul (Additive.toMul (pt (A.map F̄.val y) (A.map F̄.val z)) ≫ p₂⁻¹) =
    Additive.ofMul (Additive.toMul (A.map F̄.val z))⁻¹
  rw [GrpObj.comp_inv, toMul_pt_p₂]

end Heights

/-- `h(y+z) + h(y-z) = 2 h(y) + h(z) + h(-z) + O(1)` for the Weil height `h` of `s`. -/
theorem exists_abs_add_sub_le (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y z : A.Point F̄,
      |AV.weilHeight s (A.map F̄.val y + A.map F̄.val z) +
        AV.weilHeight s (A.map F̄.val y - A.map F̄.val z) -
        2 * AV.weilHeight s (A.map F̄.val y) - AV.weilHeight s (A.map F̄.val z) -
        AV.weilHeight s (-A.map F̄.val z)| ≤ C := by
  have hm := hs.pull (p₁ * p₂ : (prod A).sch ⟶ A.sch).left
  have hd := hs.pull (p₁ * p₂⁻¹ : (prod A).sch ⟶ A.sch).left
  have h₁ := hs.pull (p₁ : (prod A).sch ⟶ A.sch).left
  have h₂ := hs.pull (p₂ : (prod A).sch ⟶ A.sch).left
  have hn := hs.pull (p₂⁻¹ : (prod A).sch ⟶ A.sch).left
  obtain ⟨C, hC⟩ := Standard.exists_abs_weilHeight_sub_le (prod A) (hm.mul hd)
    (((h₁.mul h₁).mul h₂).mul hn) (pullback_add_sub A L)
  refine ⟨C, fun y z => ?_⟩
  have := hC (pt y z)
  rw [Standard.weilHeight_mul (prod A) hm hd,
    Standard.weilHeight_mul (prod A) ((h₁.mul h₁).mul h₂) hn,
    Standard.weilHeight_mul (prod A) (h₁.mul h₁) h₂, Standard.weilHeight_mul (prod A) h₁ h₁] at this
  have a1 := wh_add (s := s) y z
  have a2 := wh_sub (s := s) y z
  have a3 := wh_p₁ (s := s) y z
  have a4 := wh_p₂ (s := s) y z
  have a5 := wh_neg (s := s) y z
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

/-- The parallelogram law up to `O(1)` for `h + h ∘ [-1]`. -/
theorem exists_abs_sym_parallelogram_le (hs : L.Generates s) :
    ∃ C : ℝ, ∀ y z : A.Point F̄,
      let h := fun x : A.Point ℂ_[p] => AV.weilHeight s x + AV.weilHeight s (-x)
      |h (A.map F̄.val y + A.map F̄.val z) + h (A.map F̄.val y - A.map F̄.val z) -
        2 * h (A.map F̄.val y) - 2 * h (A.map F̄.val z)| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_add_sub_le A hs
  refine ⟨C + C, fun y z => ?_⟩
  dsimp only
  have h1 := hC y z
  have h2 := hC (-y) (-z)
  simp only [map_neg] at h2
  set Y := A.map F̄.val y
  set Z := A.map F̄.val z
  have e1 : -Y + -Z = -(Y + Z) := (neg_add Y Z).symm
  have e2 : -Y - -Z = -(Y - Z) := by abel
  rw [e1, e2, neg_neg] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end SectionConjecture.AV.Parallelogram
