import SectionConjecture.AbelianVarieties.ReductionKernel
import SectionConjecture.Standard.InfinitesimalLifting
import Mathlib.RingTheory.WittVector.Truncated

/-!
# Points of a good model over length-two Witt vectors

Draft §2, `intnorms.tex` l.259–267: "The kernel of `W₂(R) → R` is square-zero with scalar action
by `p`-th powers … For `jet(𝒜)` the kernel over zero is a vector group killed by `p`."

Let `R` be a ring of characteristic `p` and `𝒜` a good model over `O`. For an `O`-algebra
structure on `W₂(R)`, every point of `𝒜` over `R` lifts to `W₂(R)`
(`GoodModel.exists_wittLift`), and `p` times a lift depends only on the point over `R`
(`GoodModel.pow_eq_of_wittReduction`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace SectionConjecture

variable (p : ℕ) [Fact p.Prime]

local notation "W₂" => TruncatedWittVector p 2

/-- The zeroth Witt coordinate `W₂(R) → R`, a ring map. -/
def wittReduction (R : Type) [CommRing R] : W₂ R →+* R :=
  (WittVector.truncate 2).liftOfSurjective (WittVector.truncate_surjective p 2 R)
    ⟨WittVector.constantCoeff, fun x hx ↦ by
      rw [RingHom.mem_ker] at hx ⊢
      have h := WittVector.coeff_truncate (n := 2) x 0
      rw [hx, TruncatedWittVector.coeff_zero] at h
      exact h.symm⟩

/-- `wittReduction` reads the zeroth coordinate. -/
@[simp] theorem wittReduction_apply {R : Type} [CommRing R] (x : W₂ R) :
    wittReduction p R x = x.coeff 0 := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R x
  rw [wittReduction, RingHom.liftOfSurjective_comp_apply]
  rfl

/-- `W₂(R) → R` is surjective. -/
theorem wittReduction_surjective (R : Type) [CommRing R] :
    Function.Surjective (wittReduction p R) := fun r ↦
  ⟨TruncatedWittVector.mk p ![r, 0], by
    rw [wittReduction_apply, TruncatedWittVector.coeff_mk]
    rfl⟩

section Multiplication

open MvPolynomial in
private theorem wittMul_one : WittVector.wittMul p 1 =
    X (0, 0) ^ p * X (1, 1) + X (0, 1) * X (1, 0) ^ p + C (p : ℤ) * X (0, 1) * X (1, 1) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) * X 1 : MvPolynomial _ ℤ) 1
  change bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ 1) =
    bind₁ (fun i : Fin 2 ↦ rename (Prod.mk i) (wittPolynomial p ℤ 1)) (X 0 * X 1) at h
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_C_right, bind₁_X_right,
    rename_C, rename_X, WittVector.wittMul_zero, mul_pow] at h
  have hp : (C (p : ℤ) : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0 :=
    C_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  apply mul_left_cancel₀ hp
  linear_combination h

private theorem witt_mul_coeff_one {R : Type} [CommRing R] (x y : WittVector p R) :
    (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p + (p : R) * x.coeff 1 * y.coeff 1 := by
  rw [WittVector.mul_coeff, wittMul_one]
  simp [WittVector.peval, Function.uncurry]

private theorem mul_coeff_one {R : Type} [CommRing R] (x y : W₂ R) :
    (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p + (p : R) * x.coeff 1 * y.coeff 1 := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p 2 R x
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p 2 R y
  rw [← map_mul]
  simp only [WittVector.coeff_truncate]
  exact witt_mul_coeff_one p a b

end Multiplication

/-- In characteristic `p` the kernel of `W₂(R) → R` has square zero. -/
theorem wittReduction_mul_eq_zero {R : Type} [CommRing R] (hp : (p : R) = 0) {x y : W₂ R}
    (hx : wittReduction p R x = 0) (hy : wittReduction p R y = 0) : x * y = 0 := by
  apply TruncatedWittVector.ext
  intro i
  fin_cases i
  · change (x * y).coeff 0 = (0 : W₂ R).coeff 0
    rw [← wittReduction_apply p, map_mul, hx, zero_mul, TruncatedWittVector.coeff_zero]
  · change (x * y).coeff 1 = (0 : W₂ R).coeff 1
    rw [wittReduction_apply] at hx hy
    rw [mul_coeff_one, hx, hy, hp, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul, mul_zero,
      add_zero, zero_add, TruncatedWittVector.coeff_zero, zero_mul, zero_mul]

/-- In characteristic `p`, `p` kills the kernel of `W₂(R) → R`. -/
theorem natCast_mul_eq_zero_of_wittReduction {R : Type} [CommRing R] (hp : (p : R) = 0)
    {x : W₂ R} (hx : wittReduction p R x = 0) : (p : W₂ R) * x = 0 :=
  wittReduction_mul_eq_zero p hp (by rw [map_natCast, hp]) hx

variable {p} {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {R : Type} [CommRing R]

/-- **Points lift to `W₂`.** A point of a good model over a ring `R` of characteristic `p`
lifts to `W₂(R)`, as `𝒜` is smooth and `W₂(R) → R` is a first-order thickening. -/
theorem _root_.SAV.AbVar.GoodModel.exists_wittLift {f : O →+* TruncatedWittVector p 2 R}
    {f' : O →+* R} (h : (wittReduction p R).comp f = f') (hp : (p : R) = 0)
    (y : specOver f' ⟶ 𝒜.sch) : ∃ x : specOver f ⟶ 𝒜.sch, specOverMap _ h ≫ x = y := by
  have hy : y.left ≫ 𝒜.sch.hom =
      Spec.map (CommRingCat.ofHom (wittReduction p R)) ≫ Spec.map (CommRingCat.ofHom f) := by
    rw [Over.w y, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
    rfl
  obtain ⟨l, hl, hlf⟩ := Standard.exists_lift_of_smooth 𝒜.sch.hom (wittReduction p R)
    (wittReduction_surjective p R) (fun _ _ hs ht ↦ wittReduction_mul_eq_zero p hp hs ht) y.left
    (Spec.map (CommRingCat.ofHom f)) hy
  exact ⟨Over.homMk l hlf, Over.OverMorphism.ext hl⟩

/-- **`p` times a lift depends only on the reduction.** Two points of a good model over `W₂(R)`,
for `R` of characteristic `p`, with the same image over `R` have the same `p`-th multiple, since
the kernel of `𝒜(W₂(R)) → 𝒜(R)` is killed by `p` (`GoodModel.nsmul_eq_zero_of_pointMap_eq_zero`). -/
theorem _root_.SAV.AbVar.GoodModel.pow_eq_of_wittReduction
    {f : O →+* TruncatedWittVector p 2 R} {f' : O →+* R} (h : (wittReduction p R).comp f = f')
    (hp : (p : R) = 0) {x y : specOver f ⟶ 𝒜.sch}
    (hxy : specOverMap _ h ≫ x = specOverMap _ h ≫ y) : x ^ p = y ^ p := by
  let x' : 𝒜.PointOf f := Additive.ofMul x
  let y' : 𝒜.PointOf f := Additive.ofMul y
  have hd : 𝒜.pointMap (wittReduction p R) h (x' - y') = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Additive.ofMul hxy
  have hn := 𝒜.nsmul_eq_zero_of_pointMap_eq_zero (wittReduction p R) h
    (wittReduction_surjective p R) (fun _ _ hs ht ↦ wittReduction_mul_eq_zero p hp hs ht)
    (fun _ hs ↦ natCast_mul_eq_zero_of_wittReduction p hp hs) hd
  rw [nsmul_sub, sub_eq_zero] at hn
  exact congrArg Additive.toMul hn

end SectionConjecture
