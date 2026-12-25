import SectionConjecture.PartI.LocalPointSection
import SectionConjecture.PartI.PointSectionSurj
import SectionConjecture.PartI.MarkRigidity

/-!
# Twisting residue maps of the descended curve

For the descent of the marks in draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.163–167: "The marked
points descend as well"). Let `FE/E` be a curve function field over a number field with a
section `fE` that is multiplicative modulo `closure ⁅Δ, Δ⁆`, and `w` a finite place of `E`.

* `exists_conj_residue`: a residue map `r` on `W ⊆ Ω_{FE}` with values in `Ē_w` can be moved by
  `σ₀ ∈ Gal(Ω_{FE}/FE)` and `γ ∈ G_{E_w}` to `z ↦ γ (r (σ₀⁻¹ z))` on `σ₀ W`. Its decomposition
  elements are the conjugates by `σ₀` of those of `r`, acting through the conjugates by `γ`.
* `mul_mul_inv_mem_of_mem`: conjugation preserves "represents `fE` modulo `closure ⁅Δ, Δ⁆`".
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain _root_.ValuationSubring
open scoped Pointwise _root_.NumberField

section Twist

variable {E FE : Type} [Field E] [NumberField E] [Field FE] [Algebra E FE]

/-- **Moving a residue map by Galois elements on both sides.** Let `r` be a residue map, with
maximal domain, on a valuation subring `W` of `Ω_{FE}` containing `Ē`, with values in `Ē_w`.
For `σ₀ ∈ Gal(Ω_{FE}/FE)` and `γ ∈ G_{E_w}`, the map `s : z ↦ γ (r (σ₀⁻¹ z))` on `Z = σ₀ W` is
a residue map with maximal domain, containing `Ē`. It agrees with `γ ∘ r` on `FE`. If `τ` is a
decomposition element of `W` acting through `r` as `h`, then `σ₀ τ σ₀⁻¹` is one of `Z` acting
through `s` as `γ h γ⁻¹`. -/
theorem exists_conj_residue {w : HeightOneSpectrum (𝓞 E)}
    {W : ValuationSubring (Ω FE)} [Algebra E W] [IsScalarTower E W (Ω FE)]
    (r : W →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion)
    (c : Kbar E FE →ₐ[E] W) (hc : ∀ x, (c x : Ω FE) = x)
    (hmax : ∀ z : W, r z ≠ 0 → (z : Ω FE)⁻¹ ∈ W)
    (σ₀ : Gal(Ω FE / FE)) (γ : SAV.GK (SAV.Place.finite w).Completion) :
    ∃ (Z : ValuationSubring (Ω FE)) (_ : Algebra E Z) (_ : IsScalarTower E Z (Ω FE))
      (s : Z →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion)
      (cZ : Kbar E FE →ₐ[E] Z), (∀ x, (cZ x : Ω FE) = x) ∧
      (∀ x, s (cZ x) = γ (r (c (res E FE σ₀⁻¹ x)))) ∧
      (∀ z : Z, s z ≠ 0 → (z : Ω FE)⁻¹ ∈ Z) ∧
      (∀ (y : FE) (hy : algebraMap FE (Ω FE) y ∈ W),
        ∃ hyZ : algebraMap FE (Ω FE) y ∈ Z, s ⟨_, hyZ⟩ = γ (r ⟨_, hy⟩)) ∧
      ∀ (τ : decompositionSubgroup FE W) (h : SAV.GK (SAV.Place.finite w).Completion),
        (∀ z : W, r (τ • z) = h (r z)) →
        ∃ τ' : decompositionSubgroup FE Z, τ'.val = σ₀ * τ.val * σ₀⁻¹ ∧
          ∀ z : Z, s (τ' • z) = (γ * h * γ⁻¹) (s z) := by
  let Z : ValuationSubring (Ω FE) := σ₀ • W
  have hZ (x : Ω FE) : x ∈ Z ↔ σ₀⁻¹ x ∈ W := mem_pointwise_smul_iff_inv_smul_mem
  have hE (e : E) : σ₀⁻¹ (algebraMap E (Ω FE) e) = algebraMap E (Ω FE) e := by
    rw [IsScalarTower.algebraMap_apply E FE (Ω FE), AlgEquiv.commutes]
  have hEW (e : E) : algebraMap E (Ω FE) e ∈ W := by
    rw [IsScalarTower.algebraMap_apply E W (Ω FE)]
    exact (algebraMap E W e).2
  have hEZ (e : E) : algebraMap E (Ω FE) e ∈ Z := (hZ _).mpr ((hE e).symm ▸ hEW e)
  let _ : Algebra E Z := ((algebraMap E (Ω FE)).codRestrict Z.toSubring hEZ).toAlgebra
  have : IsScalarTower E Z (Ω FE) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let u : Z →ₐ[E] W :=
    { toFun := fun z ↦ ⟨σ₀⁻¹ z, (hZ z).mp z.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun e ↦ Subtype.ext
        ((hE e).trans (IsScalarTower.algebraMap_apply E W (Ω FE) e)) }
  let s : Z →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion :=
    (SAV.galHom E γ).comp (r.comp u)
  have hs (z : Z) : s z = γ (r (u z)) := rfl
  have hKZ (x : Kbar E FE) : (x : Ω FE) ∈ Z := by
    rw [hZ, ← res_apply_coe, ← hc]
    exact (c _).2
  let cZ : Kbar E FE →ₐ[E] Z :=
    { (Kbar E FE).val.toRingHom.codRestrict Z.toSubring hKZ with
      commutes' := fun e ↦ Subtype.ext ((Kbar E FE).val.commutes e) }
  refine ⟨Z, inferInstance, inferInstance, s, cZ, fun _ ↦ rfl, fun x ↦ ?_, fun z hz ↦ ?_,
    fun y hy ↦ ⟨(hZ _).mpr ((σ₀⁻¹.commutes y).symm ▸ hy), ?_⟩, fun τ h hτ ↦ ?_⟩
  · rw [hs]
    congr 2
    apply Subtype.ext
    change σ₀⁻¹ (x : Ω FE) = _
    rw [hc, res_apply_coe]
  · have h0 : r (u z) ≠ 0 := fun h ↦ hz (by rw [hs, h, map_zero])
    rw [hZ, map_inv₀]
    exact hmax (u z) h0
  · rw [hs]
    congr 2
    exact Subtype.ext (σ₀⁻¹.commutes y)
  · have hτZ : σ₀ * τ.val * σ₀⁻¹ ∈ decompositionSubgroup FE Z := by
      refine MulAction.mem_stabilizer_iff.mpr ?_
      change (σ₀ * τ.val * σ₀⁻¹) • (σ₀ • W) = σ₀ • W
      rw [← mul_smul, inv_mul_cancel_right, mul_smul, MulAction.mem_stabilizer_iff.mp τ.2]
    refine ⟨(⟨_, hτZ⟩ : decompositionSubgroup FE Z), rfl, fun z ↦ ?_⟩
    have hu : u ((⟨_, hτZ⟩ : decompositionSubgroup FE Z) • z) = τ • u z := by
      apply Subtype.ext
      change σ₀⁻¹ ((σ₀ * τ.val * σ₀⁻¹) (z : Ω FE)) = τ.val (σ₀⁻¹ (z : Ω FE))
      rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
      congr 1
      group
    rw [hs, hs, hu, hτ]
    change γ (h _) = (γ * h * γ⁻¹) (γ _)
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    change _ = γ (h (γ.symm (γ _)))
    rw [AlgEquiv.symm_apply_apply]

omit [NumberField E] in
/-- **Conjugation preserves representing a section modulo `closure ⁅Δ, Δ⁆`.** If `fE` is
multiplicative modulo `closure ⁅Δ, Δ⁆`, and `x`, `y` represent `fE` at `a`, `b` modulo it, then
`x y x⁻¹` represents `fE` at `a b a⁻¹`. -/
theorem mul_mul_inv_mem_of_mem {fE : GK E FE → Pi1 E FE}
    (hab : ∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure)
    {x y : Pi1 E FE} {a b : GK E FE}
    (hx : x * (fE a)⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure)
    (hy : y * (fE b)⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure) :
    x * y * x⁻¹ * (fE (a * b * a⁻¹))⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure := by
  set Δc := (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure
  have : Δc.Normal := Subgroup.is_normal_topologicalClosure _
  let q := QuotientGroup.mk' Δc
  have hq (a b : Pi1 E FE) : a * b⁻¹ ∈ Δc ↔ q a = q b := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem,
      div_eq_mul_inv]
  let fq : GK E FE →* Pi1 E FE ⧸ Δc :=
    MonoidHom.mk' (fun a ↦ q (fE a)) fun a b ↦ by
      rw [(hq _ _).mp (hab a b), map_mul]
  have ex : q x = fq a := (hq _ _).mp hx
  have ey : q y = fq b := (hq _ _).mp hy
  rw [hq]
  change q (x * y * x⁻¹) = fq (a * b * a⁻¹)
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, ex, ey]

end Twist

end SectionConjecture.PartI
