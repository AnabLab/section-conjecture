import SectionConjecture.PartI.BoundedDifferent

/-!
# Limits of compatible points over the integers of `ℂ_p`

The successive corrections in the proof of division on the formal ball
(draft §4, `splitlocal.tex` l.264–268) converge by completeness of the integers
of `ℂ_p` and the common affine chart construction in `Foundations.PointsComplete`.
-/

noncomputable section

attribute [local instance 2000] Valued.completable

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory CpExt

/-- A sequence of points whose successive terms agree modulo increasing powers of `p`
has a limit with those reductions, as used in draft §4, `splitlocal.tex` l.264–268. -/
theorem exists_limit_padicComplex (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra k ℂ_[p]] {A : SAV.AbVar k}
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p]))) (y : ℕ → A.Point ℂ_[p])
    (hy : ∀ i, 𝒜.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (i + 1)}) (y (i + 1)) =
      𝒜.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (i + 1)}) (y i)) :
    ∃ z : A.Point ℂ_[p], ∀ i, 𝒜.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (i + 1)}) z =
      𝒜.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (i + 1)}) (y i) := by
  let I (i : ℕ) := Ideal.span {(p : PadicComplexInt p) ^ (i + 1)}
  let q (i : ℕ) := Ideal.Quotient.mk (I i)
  let : ∀ i, IsLocalRing (PadicComplexInt p ⧸ I i) :=
    isLocalRing_padicComplexInt_mod p (natCast_mem_maximalIdeal p)
  have hq (i : ℕ) : IsLocalHom (q i) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hc (s : ℕ → PadicComplexInt p) (hs : ∀ i, q i (s (i + 1)) = q i (s i)) :
      ∃! a : PadicComplexInt p, ∀ i, q i a = q i (s i) := by
    let E : IntermediateField k ℂ_[p] := ⊤
    have hE : IsClosed (E : Set ℂ_[p]) := by
      have hset : (E : Set ℂ_[p]) = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ IntermediateField.mem_top
      rw [hset]
      exact isClosed_univ
    let t (a : PadicComplexInt p) : intSubring p E :=
      ⟨⟨(a : ℂ_[p]), IntermediateField.mem_top⟩, a.property⟩
    obtain ⟨a, ha, hau⟩ := existsUnique_intSubringReduction_limit p E hE (t ∘ s) hs
    refine ⟨intSubringToPadicComplexInt p E a, ha, fun b hb ↦ ?_⟩
    exact congrArg (intSubringToPadicComplexInt p E) (hau (t b) hb)
  let hW := comap_padicComplexInt (k := k) p
  let F (x : A.Point ℂ_[p]) := (𝒜.integralPointEquiv hW).symm (𝒜.genericPoint x)
  let f (x : A.Point ℂ_[p]) := (Additive.toMul (F x)).left
  have hr (i : ℕ) (x : A.Point ℂ_[p]) :
      (Additive.toMul (𝒜.reductionMod hW (I i) x)).left =
        Spec.map (CommRingCat.ofHom (q i)) ≫ f x := rfl
  have hs (i : ℕ) : Spec.map (CommRingCat.ofHom (q i)) ≫ f (y (i + 1)) =
      Spec.map (CommRingCat.ofHom (q i)) ≫ f (y i) := by
    rw [← hr, ← hr]
    exact congrArg (fun z ↦ (Additive.toMul z).left) (hy i)
  obtain ⟨g, hg, heq⟩ := exists_limit_congruent q hc hq
    𝒜.sch.hom (specOver (integralMap hW)).hom (fun i ↦ f (y i))
    (fun i ↦ Over.w (Additive.toMul (F (y i)))) hs
  let t : 𝒜.PointOf (integralMap hW) := Additive.ofMul (Over.homMk g hg)
  obtain ⟨x, hx⟩ :=
    (𝒜.bijective_genericPoint (Ω := ℂ_[p])).surjective (𝒜.integralPointEquiv hW t)
  have hxt : F x = t := by
    unfold F
    rw [hx, AddEquiv.symm_apply_apply]
  refine ⟨x, fun i ↦ Additive.toMul.injective (Over.OverMorphism.ext ?_)⟩
  change (Additive.toMul (𝒜.reductionMod hW (I i) x)).left =
    (Additive.toMul (𝒜.reductionMod hW (I i) (y i))).left
  rw [hr, hr]
  change Spec.map _ ≫ (Additive.toMul (F x)).left = _
  rw [hxt]
  exact heq i

end SectionConjecture.LocalCover
