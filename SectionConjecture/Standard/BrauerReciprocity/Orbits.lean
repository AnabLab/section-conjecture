import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-! # Corestriction along the orbits of a continuous group homomorphism -/

noncomputable section

open TauCeti TauCeti.ContCohomology

namespace SectionConjecture.Standard.BrauerSupport

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  {I : Type} {U : Subgroup G} {V : I → Subgroup H}
  (φ : H →ₜ* G) (s : I → G)
  (e : (Σ i, H ⧸ V i) ≃ G ⧸ U)
  (he : ∀ i (h : H), e ⟨i, h⟩ = ((φ h * s i : G) : G ⧸ U))

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
include he in
private theorem lWord_orbit (t : G ⧸ U → G)
    (ht : ∀ i (w : H ⧸ V i), t (e ⟨i, w⟩) = φ w.out * s i)
    (i : I) (w : H ⧸ V i) (h : H) :
    lWord U t (e ⟨i, w⟩) (φ h) = (s i)⁻¹ * φ (lWord (V i) Quotient.out w h) * s i := by
  have he' : (φ h)⁻¹ • e ⟨i, w⟩ = e ⟨i, h⁻¹ • w⟩ := by
    induction w using Quotient.inductionOn with
    | _ g =>
      change (φ h)⁻¹ • e ⟨i, (g : H)⟩ = e ⟨i, (h⁻¹ * g : H)⟩
      rw [he, he, map_mul, map_inv, mul_assoc]
      rfl
  rw [lWord, he', ht, ht, lWord, map_mul, map_mul, map_inv, mul_inv_rev]
  simp only [mul_assoc]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable {M N P C : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Group C]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace C]
  [DiscreteTopology M] [DiscreteTopology N] [DiscreteTopology P] [IsTopologicalGroup C]
  [DistribMulAction G M] [DistribMulAction H N] [DistribMulAction C P]
  [ContinuousSMul G M] [ContinuousSMul H N] [ContinuousSMul C P]

include he in
/-- Degree-two corestriction commutes with pullback, summed over orbits of the source
group on the cosets. This is the cochain argument of NSW (1.5.6) with a homomorphism
in place of a subgroup inclusion, allowing a simultaneous change of coefficients. -/
theorem map_cor_orbits [Fintype I] [U.FiniteIndex] [∀ i, (V i).FiniteIndex]
    (hU : IsOpen (U : Set G)) (hV : ∀ i, IsOpen (V i : Set H))
    (f : M →+ N) (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (a : U →ₜ* C) (b : P →+ M) (hb : ∀ (u : U) (x : P), b (a u • x) = u • b x)
    (c : ∀ i, V i →ₜ* C) (d : I → P →+ N)
    (hd : ∀ i (v : V i) (x : P), d i (c i v • x) = v • d i x)
    (ha : ∀ i (v : V i) (u : U), (u : G) = (s i)⁻¹ * φ v * s i → a u = c i v)
    (hd' : ∀ i x, f (s i • b x) = d i x)
    (x : H2 C P) :
    explicitMap2 G M H N φ f continuous_of_discreteTopology hf
        (explicitCor2 G M U hU (explicitMap2 C P U M a b
          continuous_of_discreteTopology hb x)) =
      ∑ i, explicitCor2 H N (V i) (hV i) (explicitMap2 C P (V i) N (c i) (d i)
        continuous_of_discreteTopology (hd i) x) := by
  let lift (z : Σ j, H ⧸ V j) := φ z.2.out * s z.1
  let t (q : G ⧸ U) := lift (e.symm q)
  have ht (i : I) (w : H ⧸ V i) : t (e ⟨i, w⟩) = φ w.out * s i := by
    change lift (e.symm (e ⟨i, w⟩)) = lift ⟨i, w⟩
    rw [e.symm_apply_apply]
  have hmk (q : G ⧸ U) : (t q : G ⧸ U) = q := by
    obtain ⟨⟨i,w⟩, rfl⟩ := e.surjective q
    rw [ht, ← he]
    exact congrArg (fun u : H ⧸ V i ↦ e ⟨i,u⟩) (Quotient.out_eq w)
  let _ : ∀ i, Fintype (H ⧸ V i) := fun _ ↦ inferInstance
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    rw [explicitCor2_eq_transversal G M U t hmk hU, explicitMap2_mk,
      explicitCor2Transversal_mk, explicitMap2_mk]
    simp only [explicitMap2_mk, explicitCor2_mk]
    rw [← QuotientAddGroup.mk_sum]
    congr 1
    refine Subtype.ext (funext fun ⟨k,l⟩ => ?_)
    rw [AddSubgroup.val_finsetSum, Finset.sum_apply, cocyclesMap2_apply, coe_cocyclesCor2,
      cochainsCor2_apply, ← Equiv.sum_comp e, Fintype.sum_sigma, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, coe_cocyclesCor2, cochainsCor2_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have he' : (φ k)⁻¹ • e ⟨i, w⟩ = e ⟨i, k⁻¹ • w⟩ := by
      induction w using Quotient.inductionOn with
      | _ g =>
        change (φ k)⁻¹ • e ⟨i, (g : H)⟩ = e ⟨i, (k⁻¹ * g : H)⟩
        rw [he, he, map_mul, map_inv, mul_assoc]
        rfl
    rw [ht, mul_smul, hf, cocyclesMap2_apply, hd', cocyclesMap2_apply]
    refine congrArg (fun p : C × C ↦ w.out • d i (z.val p)) (Prod.ext (ha i _ _ ?_) (ha i _ _ ?_))
    · exact lWord_orbit φ s e he t ht i w k
    · change lWord U t ((φ k)⁻¹ • e ⟨i, w⟩) (φ l) = _
      rw [he']
      exact lWord_orbit φ s e he t ht i (k⁻¹ • w) l

end SectionConjecture.Standard.BrauerSupport
