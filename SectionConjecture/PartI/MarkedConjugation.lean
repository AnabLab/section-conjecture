import SectionConjecture.PartI.MarkedComparison
import SectionConjecture.PartI.MarkedCompositum
import SectionConjecture.PartI.MarkedLocalComparison

/-!
# Local Galois compatibility for a twisted marked graph

For the common-field comparison of marks in draft §8
(`cutjoint.tex`, `lem:graph`), compatibility of the residue embeddings
identifies the two restrictions of a local Galois action on the constants.
-/

namespace SectionConjecture.PartI

open IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar)
open scoped _root_.NumberField

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra
  MarkedPlace.alg MarkedPlace.tower

/-- An integral local comparison of a marked graph with a compatible one at
a place of the enlarged coefficient field identifies the local closures.
An equivariant embedding of the enlarged algebraic constants then intertwines
the two restrictions to the old algebraic constants through the given twist. -/
theorem exists_equiv_and_conj_of_twistedMarkedGraph {K F L : Type}
    [Field K] [NumberField K] [Field F] [Algebra K F] [Field L] [NumberField L]
    {i : L →+* Kbar K F} (j : K →+* L)
    (hj : ∀ a, i (j a) = algebraMap K (Kbar K F) a) (B : MarkedConstantExtension i)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (Z : MarkedPlace φ f (SAV.Place.finite v)) (g : Gal(Ω F/F))
    {p : ℕ} [Fact p.Prime] (e : Kbar K F →+* Qpbar p)
    (β₀ : AlgebraicClosure (SAV.Place.finite v).Completion →+* Qpbar p)
    (hβ₀ : IsIntegralLocalEmbedding v β₀)
    (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p)
    (hβ : IsIntegralLocalEmbedding w β)
    (hβe : ∀ t : L, e (i t) = β (algebraMap (SAV.Place.finite w).Completion _
      (algebraMap L (SAV.Place.finite w).Completion t)))
    (he : ∀ x : Kbar K F, ((x : Ω F), e x) ∈ twistedMarkedGraph Z g β₀) :
    ∃ D : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
        AlgebraicClosure (SAV.Place.finite w).Completion,
      (∀ x, β (D x) = β₀ x) ∧
        (∀ s : SAV.GK (SAV.Place.finite w).Completion,
          ∃ s' : SAV.GK (SAV.Place.finite v).Completion, ∀ x, D (s' x) = s (D x)) ∧
        ∀ d : Kbar L B.fieldType →ₐ[L] AlgebraicClosure (SAV.Place.finite w).Completion,
          (∀ x : Kbar K F, β (d (B.w x)) = e x) →
          ∀ (s : SAV.GK (SAV.Place.finite w).Completion)
            (δ : GK L B.fieldType) (s' : SAV.GK (SAV.Place.finite v).Completion),
            (∀ x, D (s' x) = s (D x)) → (∀ y : Kbar L B.fieldType, d (δ y) = s (d y)) →
            res K F g * B.γ δ =
              φ.autCongr (((SAV.Place.finite v).lift K).res s') * res K F g := by
  let Kv := (SAV.Place.finite v).Completion
  let Lw := (SAV.Place.finite w).Completion
  let A := β.comp (algebraMap Lw (AlgebraicClosure Lw))
  let C := β₀.comp (algebraMap Kv (AlgebraicClosure Kv))
  have hw : ‖(p : Lw)‖ < 1 := norm_natCast_lt_one_of_isIntegralLocalEmbedding hβ
  have hbase (a : K) : C (algebraMap K Kv a) = A (algebraMap L Lw (j a)) := by
    have h := apply_algebraMap_of_twistedMarkedGraph Z g β₀ he a
    change e (algebraMap K (Kbar K F) a) = C (algebraMap K Kv a) at h
    rw [← h, ← hj a]
    exact hβe (j a)
  obtain ⟨ι, hι, _⟩ := exists_completion_map_of_base v w C
    (continuous_of_isIntegralLocalEmbedding hβ₀) A
    (isClosed_range_of_continuous w hw A (continuous_of_isIntegralLocalEmbedding hβ)) j hbase
  obtain ⟨D, hD⟩ := exists_closureEquiv_of_isIntegralLocalEmbedding hβ₀ hβ
  refine ⟨D, hD, ?_, ?_⟩
  · intro s
    let s₀ := D.trans (s.toRingEquiv.trans D.symm)
    have hs₀ (x : Kv) : s₀ (algebraMap Kv _ x) = algebraMap Kv _ x := by
      change D.symm (s (D (algebraMap Kv _ x))) = _
      apply D.injective
      rw [D.apply_symm_apply, closureEquiv_algebraMap D hD ι hι, s.commutes]
    exact ⟨AlgEquiv.ofRingEquiv (f := s₀) hs₀, fun x => D.apply_symm_apply (s (D x))⟩
  · intro d hd s δ s' hs hδ
    let u := D.toRingHom.comp (Z.r.toRingHom.comp Z.c.toRingHom)
    have hu (x : Kbar K F) : u (res K F g x) = d (B.w x) := by
      apply β.injective
      change β (D (Z.r (Z.c (res K F g x)))) = β (d (B.w x))
      rw [hD, hd]
      exact (apply_eq_of_twistedMarkedGraph Z g β₀ he x).symm
    apply AlgEquiv.ext
    intro x
    apply u.injective
    let dK := φ.autCongr (((SAV.Place.finite v).lift K).res s')
    change u (res K F g (B.γ δ x)) = u (dK (res K F g x))
    calc
      _ = d (B.w (B.γ δ x)) := hu _
      _ = s (d (B.w x)) := by rw [B.γ_apply, hδ]
      _ = s (D (Z.r (Z.c (res K F g x)))) := by rw [← hu]; rfl
      _ = D (s' (Z.r (Z.c (res K F g x)))) := (hs _).symm
      _ = _ := by
        apply congrArg D
        obtain ⟨y, hy⟩ := φ.surjective (res K F g x)
        rw [← hy]
        change s' (Z.r (Z.c (φ y))) =
          Z.r (Z.c (φ ((((SAV.Place.finite v).lift K).res s') (φ.symm (φ y)))))
        rw [φ.symm_apply_apply, Z.on_constants, Z.on_constants]
        exact (((SAV.Place.finite v).lift K).res_spec s' y).symm

/-- An integral comparison realizing the embedding of the coefficient field
extends it to the algebraic constants in the local closure. Normality gives
an induced automorphism of the algebraic constants for each local Galois element. -/
theorem MarkedConstantExtension.exists_constants_map {K F L : Type}
    [Field K] [NumberField K] [Field F] [Algebra K F] [Field L] [NumberField L]
    {i : L →+* Kbar K F} (B : MarkedConstantExtension i)
    {p : ℕ} [Fact p.Prime] {w : HeightOneSpectrum (𝓞 L)}
    (e : Kbar K F →+* Qpbar p)
    (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p)
    (hβ : IsIntegralLocalEmbedding w β)
    (hβe : ∀ t : L, e (i t) = β (algebraMap (SAV.Place.finite w).Completion _
      (algebraMap L (SAV.Place.finite w).Completion t))) :
    ∃ d : Kbar L B.fieldType →ₐ[L] AlgebraicClosure (SAV.Place.finite w).Completion,
      (∀ x : Kbar K F, β (d (B.w x)) = e x) ∧
        ∀ s : SAV.GK (SAV.Place.finite w).Completion,
          ∃ δ : GK L B.fieldType, ∀ y, d (δ y) = s (d y) := by
  let Lw := (SAV.Place.finite w).Completion
  let N := AlgebraicClosure Lw
  let b := RingEquiv.ofBijective β ⟨β.injective, surjective_of_isIntegralLocalEmbedding hβ⟩
  let d₀ := b.symm.toRingHom.comp (e.comp B.w.symm.toRingHom)
  let d : Kbar L B.fieldType →ₐ[L] N := ⟨d₀, fun t => by
    apply β.injective
    change b (b.symm (e (B.w.symm (algebraMap L (Kbar L B.fieldType) t)))) =
      β (algebraMap L N t)
    rw [b.apply_symm_apply, ← B.w_base t, B.w.symm_apply_apply,
      IsScalarTower.algebraMap_apply L Lw N]
    exact hβe t⟩
  refine ⟨d, ?_, ?_⟩
  · intro x
    change b (b.symm (e (B.w.symm (B.w x)))) = e x
    rw [b.apply_symm_apply, B.w.symm_apply_apply]
  · intro s
    let d' : Kbar L B.fieldType →ₐ[L] N := ⟨s.toRingHom.comp d.toRingHom, fun t => by
      change s (d (algebraMap L (Kbar L B.fieldType) t)) = algebraMap L N t
      rw [d.commutes, IsScalarTower.algebraMap_apply L Lw N, s.commutes]⟩
    let : Algebra (Kbar L B.fieldType) N := d.toRingHom.toAlgebra
    have : IsScalarTower L (Kbar L B.fieldType) N :=
      IsScalarTower.of_algebraMap_eq fun t => (d.commutes t).symm
    let δ := Normal.algHomEquivAut (E := Kbar L B.fieldType) L N
    exact ⟨δ d', fun y => DFunLike.congr_fun (δ.symm_apply_apply d') y⟩

open _root_.ValuationSubring
open scoped Pointwise

variable {K F L : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  [Field L] [NumberField L] {i : L →+* Kbar K F} (B : MarkedConstantExtension i)
  {p : ℕ} [Fact p.Prime] {w : HeightOneSpectrum (𝓞 L)}

omit [NumberField K] [NumberField L] in
/-- Only pointwise restriction of the section is needed to compare two marks. -/
theorem MarkedConstantExtension.exists_lift_map {f : GK K F → Pi1 K F}
    (hres : ∀ g, pi1Res K F (f g) = g) :
    ∃ fL : GK L B.fieldType → Pi1 L B.fieldType, ∀ g, B.ι (fL g) = f (B.γ g) := by
  have h (g : GK L B.fieldType) : f (B.γ g) ∈ B.ι.toMonoidHom.range := by
    rw [B.ι_range, Subgroup.mem_comap, hres]
    exact ⟨g, rfl⟩
  choose fL hfL using fun g ↦ show ∃ z, B.ι z = f (B.γ g) from h g
  exact ⟨fL, hfL⟩

/-- Pull a marked residue graph back to the common coefficient extension in §8.
After choosing a representative of the section for the twist, its decomposition
action agrees with the restricted section up to the closed geometric commutator. -/
theorem MarkedConstantExtension.exists_comparable_mark
    (j : K →+* L) (hj : ∀ a, i (j a) = algebraMap K (Kbar K F) a)
    {f : GK K F → Pi1 K F}
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {fL : GK L B.fieldType → Pi1 L B.fieldType} (hfL : ∀ g, B.ι (fL g) = f (B.γ g))
    (e : Kbar K F →+* Qpbar p)
    (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p)
    (hβ : IsIntegralLocalEmbedding w β)
    (hβe : ∀ t : L, e (i t) = β (algebraMap (SAV.Place.finite w).Completion _
      (algebraMap L (SAV.Place.finite w).Completion t)))
    (d : Kbar L B.fieldType →ₐ[L] AlgebraicClosure (SAV.Place.finite w).Completion)
    (hd : ∀ x : Kbar K F, β (d (B.w x)) = e x)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {G : Set (Ω F × Qpbar p)}
    (hG : G ∈ markedResidueGraphs φ f p)
    (he : ∀ x : Kbar K F, ((x : Ω F), e x) ∈ G) :
    ∃ (V : ValuationSubring (Ω B.fieldType)) (_ : Algebra L V)
      (_ : IsScalarTower L V (Ω B.fieldType))
      (r : V →ₐ[L] AlgebraicClosure (SAV.Place.finite w).Completion)
      (c : Kbar L B.fieldType →ₐ[L] V),
      (∀ z : V, r z ≠ 0 → (z : Ω B.fieldType)⁻¹ ∈ V) ∧
      (∀ x, (c x : Ω B.fieldType) = x) ∧ (∀ x, d x = r (c x)) ∧
      (∀ {x : Ω F}, x ∈ geomField K F → ∀ {y : B.fieldType},
        B.e x = algebraMap B.fieldType (Ω B.fieldType) y → ∀ z,
          (x, z) ∈ G ↔ ∃ h : algebraMap B.fieldType (Ω B.fieldType) y ∈ V,
            β (r ⟨_, h⟩) = z) ∧
      ∀ (s : SAV.GK (SAV.Place.finite w).Completion) (δ : GK L B.fieldType),
        (∀ y, d (δ y) = s (d y)) → ∀ σ : Gal(Ω B.fieldType / B.fieldType),
        (σ : Pi1 L B.fieldType) = fL δ → ∃ τ : decompositionSubgroup B.fieldType V,
          ((σ * τ.val⁻¹ : Gal(Ω B.fieldType / B.fieldType)) : Pi1 L B.fieldType) ∈
            (⁅(pi1Res L B.fieldType).ker, (pi1Res L B.fieldType).ker⁆ :
              Subgroup (Pi1 L B.fieldType)).topologicalClosure ∧
          ∀ z : V, r (τ • z) = s (r z) := by
  obtain ⟨v, Z, g, β₀, hZ, hβ₀, rfl⟩ := hG
  obtain ⟨D, hD, hrestrict, hconj⟩ :=
    exists_equiv_and_conj_of_twistedMarkedGraph j hj B Z g e β₀ hβ₀ β hβ hβe he
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (f (res K F g))
  have hag : res K F a = res K F g :=
    (congrArg (pi1Res K F) ha).trans (hres _)
  have hc (x : Kbar K F) : D (Z.r (Z.c (res K F a x))) = d (B.w x) := by
    apply β.injective
    rw [hD, hd, hag]
    exact (apply_eq_of_twistedMarkedGraph Z g β₀ (t := e) he x).symm
  obtain ⟨alg, tower, r, c, hm, hcoe, heq, hval, htrans⟩ :=
    B.exists_pullback_residue_of_constants Z hZ d D a hc
  refine ⟨_, alg, tower, r, c, hm, hcoe, heq, fun {_} hx {_} hy z ↦
    B.mem_twistedMarkedGraph_iff_pullback Z D a g hag β₀ β hD r hval hx hy z, ?_⟩
  intro s δ hδ σ hσ
  obtain ⟨s', hs⟩ := hrestrict s
  obtain ⟨u, hu, hur⟩ := Z.equivariant s'
  obtain ⟨τ, hτ, hστ⟩ := B.exists_restricted_conjugate hres hab hfL _ _ _
    (hconj d hd s δ s' hs hδ) a u.val ha hu σ hσ
  obtain ⟨hτV, hτr⟩ := htrans s s' hs u hur τ hτ
  exact ⟨⟨τ, hτV⟩, hστ, hτr⟩

end SectionConjecture.PartI
