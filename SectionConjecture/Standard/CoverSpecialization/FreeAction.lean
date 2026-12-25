import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic

/-!
# Quotients by free actions of finite groups are finite étale

Let a finite group `G` act on a ring `N` with ring of invariants `A`. If the action is free, i.e.
for `σ ≠ 1` the elements `σ x - x` generate the unit ideal, then `N` is finite étale over `A`
(Chase–Harrison–Rosenberg). No finiteness is assumed.
-/

namespace SectionConjecture.Standard.CoverSpecialization

open TensorProduct

variable {A N G : Type*} [CommRing A] [CommRing N] [Algebra A N] [Group G]
  [MulSemiringAction G N] [SMulCommClass G A N]

variable (A) in
/-- The ring homomorphism `N ⊗ N → N`, `x ⊗ y ↦ x * τ y`. -/
noncomputable def twist (τ : G) : N ⊗[A] N →ₐ[A] N :=
  Algebra.TensorProduct.lift (AlgHom.id A N) (MulSemiringAction.toAlgHom A N τ)
    fun _ _ ↦ Commute.all _ _

@[simp]
theorem twist_tmul (τ : G) (x y : N) : twist A τ (x ⊗ₜ y) = x * τ • y := by
  simp [twist]

/-- A separating idempotent for a free action. -/
theorem exists_twist_eq [Finite G]
    (hfree : ∀ σ : G, σ ≠ 1 → Ideal.span (Set.range fun x : N ↦ σ • x - x) = ⊤) :
    ∃ e : N ⊗[A] N, twist A (1 : G) e = 1 ∧ ∀ τ : G, τ ≠ 1 → twist A τ e = 0 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have h (σ : G) : ∃ e : N ⊗[A] N, twist A (1 : G) e = 1 ∧ (σ ≠ 1 → twist A σ e = 0) := by
    by_cases hσ : σ = 1
    · exact ⟨1, map_one _, fun h ↦ (h hσ).elim⟩
    have h1 : (1 : N) ∈ Ideal.span (Set.range fun x : N ↦ σ • x - x) :=
      hfree σ hσ ▸ Submodule.mem_top
    suffices ∀ s ∈ Ideal.span (Set.range fun x : N ↦ σ • x - x), ∃ e : N ⊗[A] N,
        twist A (1 : G) e = s ∧ twist A σ e = 0 by
      obtain ⟨e, h₁, h₂⟩ := this 1 h1
      exact ⟨e, h₁, fun _ ↦ h₂⟩
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨x, rfl⟩ := hs
      exact ⟨(σ • x) ⊗ₜ 1 - 1 ⊗ₜ x, by simp, by simp⟩
    | zero => exact ⟨0, map_zero _, map_zero _⟩
    | add s t _ _ hs ht =>
      obtain ⟨e, h₁, h₂⟩ := hs
      obtain ⟨e', h₁', h₂'⟩ := ht
      exact ⟨e + e', by rw [map_add, h₁, h₁'], by rw [map_add, h₂, h₂', add_zero]⟩
    | smul c s _ hs =>
      obtain ⟨e, h₁, h₂⟩ := hs
      exact ⟨c ⊗ₜ 1 * e, by simp [h₁], by simp [h₂]⟩
  choose e he₁ he₂ using h
  refine ⟨∏ σ, e σ, by simp [map_prod, he₁], fun τ hτ ↦ ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ τ) (he₂ τ hτ)

/-- **Free quotients are finite étale** (Chase–Harrison–Rosenberg). -/
theorem finite_and_etale_of_free [FaithfulSMul A N] [Finite G]
    (hinv : ∀ x : N, (∀ g : G, g • x = x) → x ∈ (algebraMap A N).range)
    (hfree : ∀ σ : G, σ ≠ 1 → Ideal.span (Set.range fun x : N ↦ σ • x - x) = ⊤) :
    Module.Finite A N ∧ Algebra.Etale A N := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hinj : Function.Injective (algebraMap A N) := FaithfulSMul.algebraMap_injective A N
  obtain ⟨e, he₁, he⟩ := exists_twist_eq (A := A) hfree
  -- the trace
  have htr (x : N) : ∃ a : A, algebraMap A N a = ∑ σ : G, σ • x := hinv _ fun g ↦ by
    rw [Finset.smul_sum]
    simp only [smul_smul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl
  choose t ht using htr
  let T : N →ₗ[A] A :=
    { toFun := t
      map_add' := fun x y ↦ hinj (by
        rw [map_add, ht, ht, ht, ← Finset.sum_add_distrib]; simp only [smul_add])
      map_smul' := fun a x ↦ hinj (by
        rw [ht, RingHom.id_apply, smul_eq_mul, map_mul, ht, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [smul_comm, Algebra.smul_def]) }
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset e
  have hdual (σ : G) : ∑ i ∈ S, σ • i.1 * i.2 = if σ = 1 then 1 else 0 := by
    have h := congrArg (twist A σ⁻¹) hS
    rw [map_sum] at h
    have h' := congrArg (σ • ·) h
    simp only [twist_tmul, Finset.smul_sum, smul_mul', smul_inv_smul] at h'
    rw [← h']
    split_ifs with hσ
    · rw [hσ, inv_one, he₁, smul_one]
    · rw [he _ (inv_ne_one.mpr hσ), smul_zero]
  have hy (y : N) : ∑ i ∈ S, T (i.1 * y) • i.2 = y := by
    have (i : N × N) : T (i.1 * y) • i.2 = ∑ σ : G, σ • y * (σ • i.1 * i.2) := by
      rw [Algebra.smul_def]
      change algebraMap A N (t _) * _ = _
      rw [ht, Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [smul_mul']; ring
    simp only [this]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hdual]
    simp
  have hfin : Module.Finite A N := by
    refine ⟨⟨S.image Prod.snd, top_unique fun y _ ↦ ?_⟩⟩
    rw [← hy y]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image_of_mem _ hi))
  have hproj : Module.Projective A N := by
    let i : N →ₗ[A] (S → A) := LinearMap.pi fun s ↦ T ∘ₗ LinearMap.mulLeft A s.1.1
    let p : (S → A) →ₗ[A] N := Fintype.linearCombination A fun s : S ↦ s.1.2
    refine Module.Projective.of_split i p (LinearMap.ext fun y ↦ ?_)
    simp only [LinearMap.comp_apply, i, p, Fintype.linearCombination_apply, LinearMap.pi_apply,
      LinearMap.mulLeft_apply, LinearMap.id_apply]
    exact (Finset.sum_coe_sort S (fun s ↦ T (s.1 * y) • s.2)).trans (hy y)
  -- the twists are jointly injective
  have hz (z : N ⊗[A] N) : z = ∑ i ∈ S, (∑ τ : G, τ • i.1 * twist A τ z) ⊗ₜ[A] i.2 := by
    induction z with
    | tmul x y =>
      conv_lhs => rw [← hy y, tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tmul_smul, smul_tmul', Algebra.smul_def]
      congr 1
      change algebraMap A N (t _) * _ = _
      rw [ht, Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [smul_mul', twist_tmul]; ring
    | add z w hz hw =>
      conv_lhs => rw [hz, hw]
      simp only [map_add, mul_add, Finset.sum_add_distrib, add_tmul]
  have hunr : Algebra.FormallyUnramified A N := by
    rw [Algebra.FormallyUnramified.iff_exists_tensorProduct]
    refine ⟨e, fun s ↦ ?_, ?_⟩
    · rw [hz (_ * e)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.sum_eq_zero, zero_tmul]
      intro τ _
      rw [map_mul]
      by_cases hτ : τ = 1
      · simp [hτ]
      · rw [he τ hτ, mul_zero, mul_zero]
    · rw [← he₁]
      congr 1
      ext x <;> simp [twist]
  have : Module.FinitePresentation A N := Module.finitePresentation_of_projective A N
  exact ⟨hfin, Algebra.Etale.of_formallyUnramified_of_flat⟩

end SectionConjecture.Standard.CoverSpecialization
