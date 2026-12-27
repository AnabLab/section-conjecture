import SectionConjecture.Standard.HochschildSerreEdgeRational.Primitives
import SectionConjecture.Standard.HochschildSerreEdgeRational.Vanishing

/-!
# Continuous primitives after dimension shifting
-/

open CategoryTheory TauCeti Topology
open SectionConjecture.Foundations.ContinuousCoinduction

noncomputable section

namespace SectionConjecture.Standard

variable {p : ℕ} [Fact p.Prime]

private def HasPrimitives {G N : Type} [Group G] [TopologicalSpace G]
    [Group N] [TopologicalSpace N] (j : N →ₜ* G) (X : TopRep.{0} ℚ_[p] G) : Prop :=
    ∀ D : C(G × N, X.V),
      (∀ g : G, ∃ t : X.V, ∀ n : N, D (g, n) = X.ρ (j n) t - t) →
        ∃ A : C(G, X.V),
          ∀ (g : G) (n : N), D (g, n) = X.ρ (j n) (A g) - A g

variable {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    (j : N →ₜ* G)

omit [IsTopologicalGroup G] [T2Space G] in
private theorem primRes {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [IsUltrametricDist C(N, V)] [CompleteSpace V] (τ : ContRepresentation ℚ_[p] G V)
    (hτ : Continuous fun x : G × V ↦ τ x.1 x.2)
    (hfin : FiniteDimensional ℚ_[p]
      (continuousCohomology 1 (TopRep.res (j : N →* G) (TopRep.of τ)))) :
    HasPrimitives (p := p) j (TopRep.of τ) := by
  let Y := TopRep.res (j : N →* G) (TopRep.of τ)
  have hc : Continuous fun x : N × V ↦ τ (j x.1) x.2 :=
    hτ.comp ((j.continuous.comp continuous_fst).prodMk continuous_snd)
  exact exists_continuous_primitives_of_finiteDimensional (T := G) (V := V) Y.ρ hc

set_option maxHeartbeats 400000 in
private theorem primBanach {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    [IsUltrametricDist E] [CompleteSpace E] (ρ : ContRepresentation ℚ_[p] G E)
    (hρ : Continuous fun x : G × E ↦ ρ x.1 x.2)
    (hfin : FiniteDimensional ℚ_[p]
      (continuousCohomology 1 (TopRep.res (j : N →* G) (coindQuot (TopRep.of ρ))))) :
    HasPrimitives (p := p) j (coindQuot (TopRep.of ρ)) := by
  have : IsUltrametricDist C(G, E) := isUltrametricDist_continuousMap
  let S := LinearMap.range (ρ.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E))
  have : IsClosed (S : Set C(G, E)) := isClosed_range_coind₁ι ρ
  have : IsUltrametricDist (C(G, E) ⧸ S) := isUltrametricDist_quotient _
  have : IsUltrametricDist C(N, C(G, E) ⧸ S) := isUltrametricDist_continuousMap
  exact primRes (p := p) (V := C(G, E) ⧸ S) j (coindQuot (TopRep.of ρ)).ρ
    (continuous_coindQuot_action (TopRep.of ρ) hρ) hfin

/-- Continuous primitives for the dimension-shifted representation, when its first
cohomology on the kernel is finite-dimensional. -/
theorem exists_continuous_primitives_coindQuot
    (M : TopRep.{0} ℚ_[p] G) [FiniteDimensional ℚ_[p] M.V] [T2Space M.V]
    (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)
    (hfin : FiniteDimensional ℚ_[p]
      (continuousCohomology 1 (TopRep.res (j : N →* G) (coindQuot M)))) :
    ∀ D : C(G × N, (coindQuot M).V),
      (∀ g : G, ∃ t : (coindQuot M).V, ∀ n : N, D (g, n) = (coindQuot M).ρ (j n) t - t) →
        ∃ A : C(G, (coindQuot M).V),
          ∀ (g : G) (n : N), D (g, n) = (coindQuot M).ρ (j n) (A g) - A g := by
  refine of_forall_ultrametric_topRep (p := p) (G := G) (fun X ↦
    Continuous (fun x : G × X.V ↦ X.ρ x.1 x.2) →
    FiniteDimensional ℚ_[p] (continuousCohomology 1 (TopRep.res (j : N →* G) (coindQuot X))) →
    HasPrimitives (p := p) j (coindQuot X)) ?_ M hM hfin
  intro E _ _ _ _ _ ρ
  exact primBanach j ρ

end SectionConjecture.Standard
