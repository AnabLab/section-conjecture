import OAI.AlgebraicGeometry.Quotients.FiniteDescent.FieldTensor
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Upper semicontinuity of the fibre dimension of a finite module

At a given prime choose elements of the module whose images are a basis of the fibre.
They still generate at every point outside the support of the quotient by their span.
-/

noncomputable section

open Module TensorProduct Filter Topology
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.FieldTensor.Construction

namespace SectionConjecture.Semicontinuity

variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- A submodule spans a given fibre precisely when the quotient vanishes there. -/
private lemma baseChange_eq_top_iff (K : Type) [Field K] [Algebra R K] (N : Submodule R M)
    (p : PrimeSpectrum R) (hp : p.asIdeal = RingHom.ker (algebraMap R K)) :
    N.baseChange K = ⊤ ↔ p ∉ Module.support R (M ⧸ N) := by
  rw [← FieldTensorSupport.nontrivial_iff K _ p hp, not_nontrivial_iff_subsingleton,
    ← (lTensor.equiv K (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective).subsingleton_congr,
    Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top, Submodule.baseChange,
    LinearMap.range_eq_top]
  rfl

/-- Choose the fewest possible elements of a finite module spanning one fibre. -/
private lemma exists_generators (K : Type) [Field K] [Algebra R K] (M : Type)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ v : Fin (finrank K (K ⊗[R] M)) → M,
      (Submodule.span R (Set.range v)).baseChange K = ⊤ := by
  let f : M →ₗ[R] K ⊗[R] M := TensorProduct.mk R K M 1
  have h : Submodule.span K (Set.range f) = ⊤ := by
    simpa only [Submodule.span_univ, Submodule.baseChange_top, Set.image_univ] using
      (Submodule.baseChange_span (R := R) K (Set.univ : Set M)).symm
  have H := Submodule.exists_fun_fin_finrank_span_eq K (Set.range f)
  rw [h, finrank_top] at H
  obtain ⟨w, hw, hspan, -⟩ := H
  choose v hv using hw
  refine ⟨v, ?_⟩
  rw [Submodule.baseChange_span, ← Set.range_comp, show f ∘ v = w from funext hv, hspan]

variable {K : PrimeSpectrum R → Type} [∀ p, Field (K p)] [∀ p, Algebra R (K p)]

/-- Upper semicontinuity for finite modules, with any choice of fields over the primes. -/
theorem eventually_finrank_le
    (hk : ∀ p, p.asIdeal = RingHom.ker (algebraMap R (K p)))
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] (p : PrimeSpectrum R) :
    ∀ᶠ q in 𝓝 p, finrank (K q) (K q ⊗[R] M) ≤ finrank (K p) (K p ⊗[R] M) := by
  obtain ⟨v, hv⟩ := exists_generators (R := R) (K p) M
  let N := Submodule.span R (Set.range v)
  have hp := (baseChange_eq_top_iff (K p) N p (hk p)).mp hv
  filter_upwards [(Module.isClosed_support (R := R) (M := M ⧸ N)).isOpen_compl.mem_nhds hp] with q hq
  have h := (baseChange_eq_top_iff (K q) N q (hk q)).mpr hq
  unfold N at h
  rw [Submodule.baseChange_span, ← Set.range_comp] at h
  have le := finrank_range_le_card (R := K q) (TensorProduct.mk R (K q) M 1 ∘ v)
  change finrank (K q) (Submodule.span (K q) (Set.range (TensorProduct.mk R (K q) M 1 ∘ v))) ≤ _ at le
  rwa [h, finrank_top, Fintype.card_fin] at le

end SectionConjecture.Semicontinuity
