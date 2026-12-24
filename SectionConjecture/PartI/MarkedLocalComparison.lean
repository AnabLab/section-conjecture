import SectionConjecture.PartI.GeometricValues
import SectionConjecture.PartI.LocalComparison
import SectionConjecture.PartI.MarkField
import SectionConjecture.PartI.MarkedExtension
import SectionConjecture.PartI.CurveRestriction

/-!
# Local comparison for constant extensions of marked curves

Draft §8 (`cutjoint.tex`, `sec:joint` and `lem:graph`) base extends each
mark to the places over its original place. This comparison aligns the
two towers of embeddings and restricts local Galois elements along them.
-/

namespace SectionConjecture.PartI

open IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar)
open scoped _root_.NumberField

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra

/-- At the place below an integral local comparison over the enlarged
constant field, the comparison of global closures can be chosen to commute
with the two embeddings into local closures. Every local automorphism over
the larger completion then transports to one over the original completion. -/
theorem exists_local_comparison_of_markedExtension {K F L : Type}
    [Field K] [NumberField K] [Field F] [Algebra K F] [Field L] [NumberField L]
    (i : L →+* Kbar K F) (B : MarkedConstantExtension i)
    (j : K →+* L) (hj : ∀ a, i (j a) = algebraMap K (Kbar K F) a)
    (φL : AlgebraicClosure L ≃ₐ[L] Kbar L B.fieldType) (p : Nat.Primes)
    (w : HeightOneSpectrum (𝓞 L))
    (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p)
    (hβ : IsIntegralLocalEmbedding w β) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
      (β₀ : AlgebraicClosure (SAV.Place.finite v).Completion →+* Qpbar p)
      (D : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
        AlgebraicClosure (SAV.Place.finite w).Completion),
      IsIntegralLocalEmbedding v β₀ ∧ (∀ x, β (D x) = β₀ x) ∧
        (∀ x : AlgebraicClosure K, D (((SAV.Place.finite v).lift K).top x) =
          ((SAV.Place.finite w).lift L).top (φL.symm (B.w (φ x)))) ∧
        ∀ g : SAV.GK (SAV.Place.finite w).Completion,
          ∃ g' : SAV.GK (SAV.Place.finite v).Completion, ∀ x, D (g' x) = g (D x) := by
  let Lw := (SAV.Place.finite w).Completion
  let A := β.comp (algebraMap Lw (AlgebraicClosure Lw))
  let f := A.comp ((algebraMap L Lw).comp j)
  obtain ⟨v, β₀, _, hβ₀, hbase⟩ := exists_integralLocalEmbedding_of_padicAlgebraicEmbedding p f
  let Kv := (SAV.Place.finite v).Completion
  let A₀ := β₀.comp (algebraMap Kv (AlgebraicClosure Kv))
  have hw : ‖(p.val : Lw)‖ < 1 := norm_natCast_lt_one_of_isIntegralLocalEmbedding hβ
  obtain ⟨ι, hι, _⟩ := exists_completion_map_of_base v w A₀
    (continuous_of_isIntegralLocalEmbedding hβ₀) A
    (isClosed_range_of_continuous w hw A (continuous_of_isIntegralLocalEmbedding hβ)) j hbase
  obtain ⟨D, hD⟩ := exists_closureEquiv_of_isIntegralLocalEmbedding hβ₀ hβ
  let θ : AlgebraicClosure K ≃ₐ[K] Kbar K K := IsAlgClosure.equiv K _ _
  let η : Kbar K K ≃ₐ[K] Kbar K F := IsAlgClosure.equiv K _ _
  let topK := ((SAV.Place.finite v).lift K).top
  let topL := ((SAV.Place.finite w).lift L).top
  let vK := β₀.comp (topK.toRingHom.comp θ.symm.toRingHom)
  let wK := β.comp (topL.toRingHom.comp (φL.symm.toRingHom.comp (B.w.toRingHom.comp η.toRingHom)))
  have he (a : K) :
      vK (algebraMap K (Kbar K K) a) = wK (algebraMap K (Kbar K K) a) := by
    change β₀ (topK (θ.symm (algebraMap K (Kbar K K) a))) =
      β (topL (φL.symm (B.w (η (algebraMap K (Kbar K K) a)))))
    rw [θ.symm.commutes, η.commutes, ← hj, B.w_base, φL.symm.commutes,
      topK.commutes, topL.commutes, IsScalarTower.algebraMap_apply K Kv (AlgebraicClosure Kv),
      IsScalarTower.algebraMap_apply L Lw (AlgebraicClosure Lw)]
    exact hbase a
  obtain ⟨τ, hτ⟩ := exists_aut_of_agree vK wK he
  let φ := θ.trans (τ.trans η)
  refine ⟨v, φ, β₀, D, hβ₀, hD, ?_, ?_⟩
  · intro x
    apply β.injective
    rw [hD]
    have h := hτ (θ x)
    change β₀ (topK (θ.symm (θ x))) = β (topL (φL.symm (B.w (η (τ (θ x)))))) at h
    rw [θ.symm_apply_apply] at h
    exact h
  · intro g
    let g₀ := D.trans (g.toRingEquiv.trans D.symm)
    have hg₀ (x : Kv) : g₀ (algebraMap Kv _ x) = algebraMap Kv _ x := by
      change D.symm (g (D (algebraMap Kv _ x))) = _
      apply D.injective
      rw [D.apply_symm_apply, closureEquiv_algebraMap D hD ι hι, g.commutes]
    exact ⟨AlgEquiv.ofRingEquiv (f := g₀) hg₀, fun x => D.apply_symm_apply (g (D x))⟩

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

/-- Two marks with compatible residue fields, domains, and evaluations
give a residue graph with any prescribed embedding of the algebraic
constants extending the comparison on the common coefficient field. -/
theorem exists_markedResidueGraph_of_pullback {K F L : Type}
    [Field K] [NumberField K] [Field F] [Algebra K F] [Field L] [NumberField L]
    (i : L →+* Kbar K F) (B : MarkedConstantExtension i) (p : Nat.Primes)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {φL : AlgebraicClosure L ≃ₐ[L] Kbar L B.fieldType} {fL : GK L B.fieldType → Pi1 L B.fieldType}
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (Z : MarkedPlace φ f (SAV.Place.finite v)) (T : MarkedPlace φL fL (SAV.Place.finite w))
    (hZ : Z.HasMaximalDomain)
    (D : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
      AlgebraicClosure (SAV.Place.finite w).Completion)
    (β₀ : AlgebraicClosure (SAV.Place.finite v).Completion →+* Qpbar p)
    (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p)
    (hβ₀ : IsIntegralLocalEmbedding v β₀) (hβD : ∀ x, β (D x) = β₀ x)
    (he : ∀ x : Ω F, x ∈ Z.W ↔ B.e x ∈ T.W)
    (hr : ∀ (x : Ω F) (hx : x ∈ Z.W), D (Z.r ⟨x, hx⟩) = T.r ⟨B.e x, (he x).mp hx⟩)
    (e : Kbar K F →+* Qpbar p)
    (hβe : ∀ t : L, e (i t) = β (algebraMap (SAV.Place.finite w).Completion _
      (algebraMap L (SAV.Place.finite w).Completion t))) :
    ∃ G ∈ markedResidueGraphs φ f p,
      (∀ a : Kbar K F, ((a : Ω F), e a) ∈ G) ∧
        ∀ (y : B.fieldType) (z : Qpbar p),
          (B.e.symm (algebraMap B.fieldType (Ω B.fieldType) y), z) ∈ G ↔
            ∃ h : algebraMap B.fieldType (Ω B.fieldType) y ∈ T.W, β (T.r ⟨_, h⟩) = z := by
  let e₀ := β₀.comp ((Z.r.comp Z.c).toRingHom)
  have he₀ (a : Kbar K F) : e₀ a = β (T.r (T.c (B.w a))) := by
    change β₀ (Z.r (Z.c a)) = _
    rw [← hβD]
    apply congrArg β
    refine (hr (Z.c a : Ω F) (Z.c a).property).trans (congrArg T.r (Subtype.ext ?_))
    change B.e (Z.c a : Ω F) = (T.c (B.w a) : Ω B.fieldType)
    rw [Z.coe_c, T.coe_c, B.e_constants]
  have hbase (t : L) : e (i t) = e₀ (i t) := by
    rw [he₀, B.w_base, T.c.commutes, T.r.commutes,
      IsScalarTower.algebraMap_apply L (SAV.Place.finite w).Completion]
    exact hβe t
  let ρ : Kbar L L ≃ₐ[L] Kbar L B.fieldType := IsAlgClosure.equiv L _ _
  let ν := B.w.symm.toRingHom.comp ρ.toRingHom
  obtain ⟨δ, hδ⟩ := exists_aut_of_agree (e.comp ν) (e₀.comp ν) (by
    intro t
    change e (B.w.symm (ρ (algebraMap L (Kbar L L) t))) =
      e₀ (B.w.symm (ρ (algebraMap L (Kbar L L) t)))
    rw [ρ.commutes, ← B.w_base, B.w.symm_apply_apply]
    exact hbase t)
  obtain ⟨σ, hσ⟩ := surjective_res_of_curve B.curve (ρ.autCongr δ)
  let g := B.j σ
  have hact (a : Kbar K F) : B.w (res K F g a) = res L B.fieldType σ (B.w a) := by
    apply Subtype.ext
    rw [← B.e_constants, res_apply_coe, B.j_apply, B.e_constants, res_apply_coe]
  have hval (a : Kbar K F) : e a = e₀ (res K F g a) := by
    let x := ρ.symm (B.w a)
    have h := hδ x
    change e (B.w.symm (ρ x)) = e₀ (B.w.symm (ρ (δ x))) at h
    have hh : B.w (res K F g a) = ρ (δ x) := by
      exact (hact a).trans (congrArg (fun γ : GK L B.fieldType => γ (B.w a)) hσ)
    rw [show ρ x = B.w a from ρ.apply_symm_apply _, B.w.symm_apply_apply, ← hh,
      B.w.symm_apply_apply] at h
    exact h
  let κ := B.e.symm.toRingHom.comp (algebraMap B.fieldType (Ω B.fieldType))
  have hg (y : B.fieldType) : g (κ y) = κ y := by
    apply B.e.injective
    rw [B.j_apply]
    change σ (B.e (B.e.symm (algebraMap B.fieldType (Ω B.fieldType) y))) =
      B.e (B.e.symm (algebraMap B.fieldType (Ω B.fieldType) y))
    rw [B.e.apply_symm_apply, σ.commutes]
  have hκ (y : B.fieldType) : κ y ∈ geomField K F := by
    have hy : κ y ∈ (algebraMap B.fieldType (Ω B.fieldType)).fieldRange.map B.e.symm.toRingHom :=
      ⟨_, ⟨y, rfl⟩, rfl⟩
    rw [B.base_range] at hy
    have hconst : ((Kbar K F).val.toRingHom.comp i).fieldRange ≤ (Kbar K F).toSubfield := by
      rintro _ ⟨t, rfl⟩
      exact (i t).property
    have hle : ((Kbar K F).val.toRingHom.comp i).fieldRange ⊔
        (algebraMap F (Ω F)).fieldRange ≤ geomField K F := sup_le_sup hconst le_rfl
    exact hle hy
  refine ⟨twistedMarkedGraph Z g β₀, ⟨v, Z, g, β₀, hZ, hβ₀, rfl⟩, ?_, ?_⟩
  · intro a
    have hconst : (Kbar K F).toSubfield ≤ geomField K F := le_sup_left
    have hca : (Z.c (res K F g a) : Ω F) = g a :=
      (Z.coe_c _).trans (res_apply_coe K F g a)
    have ha : g (a : Ω F) ∈ Z.W := hca ▸ (Z.c (res K F g a)).property
    refine ⟨hconst a.property, ha, ?_⟩
    change β₀ (Z.r ⟨g (a : Ω F), ha⟩) = e a
    rw [show (⟨g (a : Ω F), ha⟩ : Z.W) = Z.c (res K F g a) from Subtype.ext hca.symm]
    exact (hval a).symm
  · intro y z
    let yL := algebraMap B.fieldType (Ω B.fieldType) y
    change (κ y ∈ geomField K F ∧ ∃ hx : g (κ y) ∈ Z.W, β₀ (Z.r ⟨g (κ y), hx⟩) = z) ↔
      ∃ hy : yL ∈ T.W, β (T.r ⟨yL, hy⟩) = z
    have hy : B.e (κ y) = yL := B.e.apply_symm_apply _
    have hdom : g (κ y) ∈ Z.W ↔ yL ∈ T.W := by
      rw [hg, ← hy]
      exact he _
    have hvalue (hx : g (κ y) ∈ Z.W) :
        β₀ (Z.r ⟨g (κ y), hx⟩) = β (T.r ⟨yL, hdom.mp hx⟩) := by
      have hx₀ : κ y ∈ Z.W := hg y ▸ hx
      have h₁ : (⟨g (κ y), hx⟩ : Z.W) = ⟨κ y, hx₀⟩ := Subtype.ext (hg y)
      have h₂ : (⟨B.e (κ y), (he _).mp hx₀⟩ : T.W) = ⟨yL, hdom.mp hx⟩ := Subtype.ext hy
      rw [h₁, ← hβD, hr, h₂]
    constructor
    · rintro ⟨_, hx, hz⟩
      exact ⟨hdom.mp hx, (hvalue hx).symm.trans hz⟩
    · rintro ⟨hyT, hz⟩
      exact ⟨hκ y, hdom.mpr hyT, (hvalue (hdom.mpr hyT)).trans hz⟩

end SectionConjecture.PartI
