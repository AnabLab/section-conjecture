import SectionConjecture.PartI.FirstJets
import SectionConjecture.AbelianVarieties.FlatTorsion
import SectionConjecture.PartI.UnramifiedArc.WittEval

/-!
# First jets under finite multiplication

Draft §2, proof of Lemma 2.5 (`intnorms.tex`, lines 365–416).
-/

noncomputable section

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.Multiplication.Construction
  (multiplication_finite_flat)

/-- The pullback of a finite morphism along a finite affine parameter scheme is again finite over
the base field, as used in the proof of Lemma 2.5 (draft §2, equation `eq:unrclose`). -/
theorem exists_finite_pullback_param {F : Type} [Field F] {A : Type} [CommRing A]
    [Algebra F A] [Module.Finite F A] {Y Z : Scheme.{0}} (π : Y ⟶ Z) [IsFinite π]
    (ρ : Spec (.of A) ⟶ Z) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra F B) (_ : Module.Finite F B)
      (σ : Spec (.of B) ⟶ Y),
      ∀ (R : Type) [CommRing R] [Algebra F R] (f : Spec (.of R) ⟶ Y) (g : A →ₐ[F] R),
        Spec.map (CommRingCat.ofHom g.toRingHom) ≫ ρ = f ≫ π →
        ∃ h : B →ₐ[F] R, Spec.map (CommRingCat.ofHom h.toRingHom) ≫ σ = f := by
  let P := pullback π ρ
  let a : Spec (.of A) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom (algebraMap F A))
  have : IsFinite a := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsAffine P := isAffine_of_isAffineHom (pullback.snd π ρ)
  let ψ : CommRingCat.of F ⟶ Γ(P, ⊤) :=
    Spec.preimage (P.isoSpec.inv ≫ pullback.snd π ρ ≫ a)
  have hψ : Spec.map ψ = P.isoSpec.inv ≫ pullback.snd π ρ ≫ a := Spec.map_preimage _
  have hψfin : ψ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, hψ]
    infer_instance
  let : Algebra F Γ(P, ⊤) := ψ.hom.toAlgebra
  have : Module.Finite F Γ(P, ⊤) := hψfin
  refine ⟨Γ(P, ⊤), inferInstance, inferInstance, inferInstance,
    P.isoSpec.inv ≫ pullback.fst π ρ, ?_⟩
  intro R _ _ f g hg
  let ℓ : Spec (.of R) ⟶ P := pullback.lift f (Spec.map (CommRingCat.ofHom g.toRingHom)) hg.symm
  let φ : Γ(P, ⊤) ⟶ CommRingCat.of R := Spec.preimage (ℓ ≫ P.isoSpec.hom)
  have hφ : Spec.map φ = ℓ ≫ P.isoSpec.hom := Spec.map_preimage _
  have hψφ : ψ ≫ φ = CommRingCat.ofHom (algebraMap F R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ, hψ, Category.assoc, Iso.hom_inv_id_assoc]
    dsimp only [ℓ, a]
    rw [pullback.lift_snd_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun u : F →+* R ↦ Spec.map (CommRingCat.ofHom u)) g.comp_algebraMap
  let h : Γ(P, ⊤) →ₐ[F] R :=
    { φ.hom with commutes' := fun c ↦ congrArg (fun q ↦ q.hom c) hψφ }
  refine ⟨h, ?_⟩
  change Spec.map (CommRingCat.ofHom φ.hom) ≫ P.isoSpec.inv ≫ pullback.fst π ρ = f
  rw [CommRingCat.ofHom_hom, hφ, Category.assoc, Iso.hom_inv_id_assoc]
  exact pullback.lift_fst _ _ _


open scoped MonObj

variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

variable {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
  [IsScalarTower ℚ_[p] k ℂ_[p]] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- Lemma 2.5, draft §2, lines 400–410. The finite scheme of first jets can be pulled
back along multiplication by any positive integer. Its points over the truncated polynomial
ring become constant at a uniformly bounded loss of precision, even for inseparable
multiplication on the special fibre. -/
theorem firstJet_multiple (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p F̄) (d : ℕ) (hd : 0 < d) :
    ∃ (S : Finset (Spec (.of F̄) ⟶ 𝒢.jac.sch.left)) (c : ℕ),
      ∀ (N m : ℕ) (hmN : (c + 1) * m ≤ N) (Q : 𝒢.jac.PointOf (jetBase p θ N))
        (P : Spec (.of (truncPoly p N)) ⟶ 𝒢.jac.sch.left),
        (∃ x : Spec (.of (TruncatedWittVector p 2 (truncPoly p N))) ⟶ 𝒢.curve.sch.left,
          x ≫ 𝒢.abel.left = (Additive.toMul (p • Q)).left) →
        Spec.map (CommRingCat.ofHom (wittZero p (truncPoly p N))) ≫
          (Additive.toMul (p • Q)).left = P ≫ ((𝟙 𝒢.jac.sch) ^ d).left →
        ∃ s ∈ S,
          Spec.map (CommRingCat.ofHom (truncPolyMap p (le_trans (Nat.le_mul_of_pos_left m
              (Nat.succ_pos c)) hmN))) ≫ P =
          Spec.map (CommRingCat.ofHom (algebraMap F̄ (truncPoly p m))) ≫ s := by
  obtain ⟨A, _, _, _, ρ, hρ⟩ := firstJet_finite p 𝒥 z hp hk hg 𝒢 θ
  have := (multiplication_finite_flat 𝒢.jac.sch d
    (AV.torsionScheme_finite_flat 𝒢.jac.sch d hd).1).1
  obtain ⟨B, _, _, _, σ, hσ⟩ :=
    exists_finite_pullback_param (F := F̄) ((𝟙 𝒢.jac.sch) ^ d).left ρ
  let s₀ : Spec (.of F̄) ⟶ 𝒢.jac.sch.left :=
    (Additive.toMul (0 : 𝒢.jac.PointOf (WittVector.constantCoeff.comp θ))).left
  obtain ⟨S, c, hc⟩ := exists_constant_truncPoly p σ s₀
  refine ⟨S, c, fun N m hmN Q P hQ hP ↦ ?_⟩
  obtain ⟨g, hg⟩ := hρ N Q hQ
  obtain ⟨h, hh⟩ := hσ _ P g (hg.trans hP)
  exact hc N m hmN _ h hh

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory
open scoped MonObj


variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

variable {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
  [IsScalarTower ℚ_[p] k ℂ_[p]] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)


private theorem nsmul_point_left {K : Type} [Field K] {A : SAV.AbVar K}
    {O : ValuationSubring K} (𝒜 : A.GoodModel O) {R : Type} [CommRing R] {f : O →+* R}
    (P : 𝒜.PointOf f) (d : ℕ) :
    (Additive.toMul (d • P)).left =
      (Additive.toMul P).left ≫ ((𝟙 𝒜.sch) ^ d).left := by
  have h : Additive.toMul P ≫ (𝟙 𝒜.sch) ^ d = Additive.toMul (d • P) := by
    rw [MonObj.comp_pow, Category.comp_id]
    exact (toMul_nsmul (α := specOver f ⟶ 𝒜.sch) d P).symm
  exact congrArg Over.Hom.left h.symm

/-- Lemma 2.5, draft §2, lines 397–410. If the Witt jet of the multiple of an arc
is on the curve, the reduction of the arc is constant to shorter order. The finite set and
the loss of precision depend on the multiplier and the model alone. -/
theorem firstJet_arc (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p F̄) (d : ℕ) (hd : 0 < d) :
    ∃ (S : Finset (Spec (.of F̄) ⟶ 𝒢.jac.sch.left)) (c : ℕ),
      ∀ (R : Type) [CommRing R] (f : placeSubring p (algebraMap k ℂ_[p]) →+* R)
        (τ : R →+* WittVector p F̄), τ.comp f = θ →
      ∀ (N m : ℕ), (c + 1) * m ≤ N → ∀ (U : 𝒢.jac.PointOf (PowerSeries.C.comp f))
        (a : ℕ), p ∣ a →
        (∃ x : Spec (.of (TruncatedWittVector p 2 (truncPoly p N))) ⟶ 𝒢.curve.sch.left,
          x ≫ 𝒢.abel.left = Spec.map (CommRingCat.ofHom (jetEval p τ N)) ≫
            (Additive.toMul (d • a • U)).left) →
        ∃ s ∈ S, Spec.map (CommRingCat.ofHom
            ((wittZero p (truncPoly p m)).comp (jetEval p τ m))) ≫
            (Additive.toMul (a • U)).left =
          Spec.map (CommRingCat.ofHom (algebraMap F̄ (truncPoly p m))) ≫ s := by
  obtain ⟨S, c, hc⟩ := firstJet_multiple p 𝒥 z hp hk hg 𝒢 θ d hd
  refine ⟨S, c, fun R _ f τ hτ N m hmN U a ha hx ↦ ?_⟩
  have hj : (jetEval p τ N).comp (PowerSeries.C.comp f) = jetBase p θ N := by
    subst θ
    ext1 x
    simp only [RingHom.comp_apply, jetEval_C]
    rfl
  obtain ⟨b, hb⟩ := ha
  let Q := 𝒢.jac.pointMap (jetEval p τ N) hj (d • b • U)
  have he : (Additive.toMul (p • Q)).left = Spec.map (CommRingCat.ofHom (jetEval p τ N)) ≫
      (Additive.toMul (d • a • U)).left := by
    rw [show p • Q = 𝒢.jac.pointMap (jetEval p τ N) hj (d • a • U) by
      unfold Q
      rw [← map_nsmul, hb, mul_smul, smul_comm p d]]
    rfl
  let P := Spec.map (CommRingCat.ofHom ((wittZero p (truncPoly p N)).comp (jetEval p τ N))) ≫
    (Additive.toMul (a • U)).left
  obtain ⟨s, hs, h⟩ := hc N m hmN Q P (by rw [he]; exact hx) (by
    dsimp only [P]
    rw [he, nsmul_point_left, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
      Category.assoc])
  refine ⟨s, hs, ?_⟩
  have hm : m ≤ N := le_trans (Nat.le_mul_of_pos_left m (Nat.succ_pos c)) hmN
  have ht : (truncPolyMap p hm).comp ((wittZero p (truncPoly p N)).comp (jetEval p τ N)) =
      (wittZero p (truncPoly p m)).comp (jetEval p τ m) := by
    rw [← RingHom.comp_assoc, ← wittZero_comp_truncatedWittMap, RingHom.comp_assoc]
    exact congrArg (RingHom.comp (wittZero p (truncPoly p m)))
      (RingHom.ext (truncPolyMap_jetEval p τ hm))
  rw [← ht, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact h

end SectionConjecture.LocalCover
