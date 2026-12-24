import SectionConjecture.Foundations.CpExtensions
import SectionConjecture.Standard.AxSenTatePoints
import OAI.NumberTheory.ShaAV.Statement.AbVar

/-!
# Points of an abelian variety over `ℂ_p` fixed by the Galois group of a finite extension

Draft §2, `intnorms.tex` l.26–27 and l.443–444, lift prime-to-`p` torsion of the reduction to a
point over `L₀`. The lift over `ℂ_p` is unique, hence fixed by every automorphism of `ℂ_p` over
`L₀`; such a point is defined over `L₀`.

Searched Mathlib, TauCeti and openai/math for the Ax–Sen–Tate theorem, the Galois action on `ℂ_p`
and Galois descent of points: none has them.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **Standard result.** (Ax–Sen–Tate, and Galois descent of points.) Let `E/k` be a finite
extension inside `ℂ_p` and `A` an abelian variety over `k`. A point `x ∈ A(ℂ_p)` fixed by every
automorphism of `ℂ_p` over `k` that preserves `O_{ℂ_p}` and fixes `E` pointwise comes from
`A(E)`.

These automorphisms include the continuous extensions of all of `Gal(\bar{ℚ}_p/E)`, so their
fixed field is `ℂ_p^{G_E} = E` (J. Tate, *p-divisible groups*, Proc. Conf. Local Fields
(Driebergen, 1966), Springer, 1967, §3.3, Theorem 1; J. Ax, *Zeros of polynomials over local
fields — the Galois action*, J. Algebra 15 (1970), 417–428). They permute the `ℂ_p`-points of
each affine open of `A` defined over `k`, so the coordinates of `x` in one containing it are
fixed, hence lie in `E`. -/
theorem exists_map_val_eq_of_forall_map_eq (E : IntermediateField k ℂ_[p])
    [FiniteDimensional k E] (A : SAV.AbVar k) (x : A.Point ℂ_[p])
    (hx : ∀ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], (∀ y, σ y ∈ PadicComplexInt p ↔ y ∈ PadicComplexInt p) →
      (∀ y ∈ E, σ y = y) → A.map (σ : ℂ_[p] →ₐ[k] ℂ_[p]) x = x) :
    ∃ x' : A.Point E, A.map E.val x' = x := by
  have hint (z : ℂ_[p]) : z ∈ PadicComplexInt p ↔ ‖z‖ ≤ 1 := by
    rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, PadicComplex.norm_eq_norm]
    exact (@Valued.toNormedField.norm_le_one_iff ℂ_[p] _ NNReal _ _ _ z).symm
  have : FiniteDimensional ℚ_[p] E := Module.Finite.trans k E
  have : IsScalarTower ℚ_[p] E ℂ_[p] := .of_algebraMap_eq fun _ ↦ rfl
  let f : Spec (.of E) ⟶ Spec (.of k) := (SAV.spec k E).hom
  let X : Over (Spec (.of E)) := Over.mk (pullback.snd A.sch.hom f)
  let P : SAV.spec k ℂ_[p] ⟶ A.sch := Additive.toMul x
  have hw : P.left ≫ A.sch.hom = (SAV.spec E ℂ_[p]).hom ≫ f := by
    rw [Over.w P]
    simp only [SAV.spec, Over.mk_hom, f, ← Spec.map_comp]
    rfl
  let P' : SAV.spec E ℂ_[p] ⟶ X :=
    Over.homMk (pullback.lift P.left _ hw) (pullback.lift_snd _ _ _)
  have hP : ∀ σ : ℂ_[p] ≃ₐ[E] ℂ_[p], (∀ z, ‖σ z‖ = ‖z‖) →
      SAV.specMap (σ : ℂ_[p] →ₐ[E] ℂ_[p]) ≫ P' = P' := by
    intro σ hσ
    have h := congrArg (fun y ↦ (Additive.toMul y).left)
      (hx (σ.restrictScalars k) (fun y ↦ by simp [hint, hσ]) (fun y hy ↦ by
        simpa using σ.commutes ⟨y, hy⟩))
    ext1
    refine pullback.hom_ext ?_ ?_
    · simp only [P', Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_fst]
      exact h
    · simp only [P', Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_snd]
      exact Over.w (SAV.specMap (σ : ℂ_[p] →ₐ[E] ℂ_[p]))
  obtain ⟨Q, hQ⟩ := exists_comp_eq_of_isometric_fixed p X P' hP
  have hQw : (Q.left ≫ pullback.fst _ _) ≫ A.sch.hom = (SAV.spec k E).hom := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hQ' : Q.left ≫ pullback.snd A.sch.hom f = (SAV.spec E E).hom := Over.w Q
    rw [hQ']
    simp [SAV.spec, f]
  refine ⟨Additive.ofMul (Over.homMk (Q.left ≫ pullback.fst _ _) hQw), ?_⟩
  have h := congrArg (fun y ↦ y.left ≫ pullback.fst A.sch.hom f) hQ
  change Additive.ofMul (SAV.specMap E.val ≫ _) = x
  refine congrArg Additive.ofMul (Over.OverMorphism.ext ?_)
  simp only [P', Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_fst] at h
  exact h

end SectionConjecture.Standard
