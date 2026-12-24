import OAI.AlgebraicGeometry.Quotients.FiniteDescent.OrbitQuotientExists
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleKernelPair

/-! # Finite étale quotients of schemes -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.Invariant.Construction.InvariantCore

namespace SectionConjecture.LocalCover

/-- An affine morphism equalizing the relation supplies affine neighborhoods for all orbits.
The induced map from the quotient to its target is included. -/
theorem exists_etale_quotient_of_isAffineHom {H S R X Y : Scheme.{0}}
    (h : H ⟶ S) (a : X ⟶ S) (r : R ⟶ H) (s t : R ⟶ X)
    (hs : IsPullback r s h a) [IsFinite h] [Etale h]
    (e : CategoryTheory.EquivalenceRelation s t) (ha : s ≫ a = t ≫ a)
    (f : X ⟶ Y) [IsAffineHom f] (hf : s ≫ f = t ≫ f) :
    ∃ (Q : Scheme.{0}) (π : X ⟶ Q) (q : Q ⟶ Y),
      π ≫ q = f ∧ IsFinite π ∧ Etale π ∧ Surjective π ∧ IsKernelPair π s t ∧
        ∀ (T : Scheme.{0}) (g : X ⟶ T), s ≫ g = t ≫ g → ∃! q : Q ⟶ T, π ≫ q = g := by
  have hOrbit (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ ∀ y, Related s t x y → y ∈ U := by
    obtain ⟨U, hU, hx, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f x))
    refine ⟨f ⁻¹ᵁ U, hU.preimage f, ?_⟩
    rintro y ⟨z, rfl, rfl⟩
    change f (t z) ∈ U
    have hz : f (s z) = f (t z) := congrArg (fun g : R ⟶ Y ↦ g z) hf
    exact hz ▸ hx
  obtain ⟨Q, π, hfin, hflat, hfp, hsurj, hk, hdesc⟩ :=
    OAI.AlgebraicGeometry.Quotients.FiniteDescent.OrbitQuotientExists.Construction.OrbitQuotient.exists_quotient
      h a r s t hs e ha hOrbit
  obtain ⟨q, hq, -⟩ := hdesc Y f hf
  have : Etale s := MorphismProperty.of_isPullback (P := @Etale) hs inferInstance
  have het := OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleKernelPair.etale_of_etale_kernelPair
    s t π e hk
  exact ⟨Q, π, q, hq, hfin, het, hsurj, hk, hdesc⟩

end SectionConjecture.LocalCover
