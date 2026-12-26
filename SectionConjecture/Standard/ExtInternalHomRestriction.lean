import SectionConjecture.Standard.ExtInternalHom
import SectionConjecture.Standard.ExtRestriction

/-!
# The cohomology of the internal hom and restriction

Let `φ : H → G` be a continuous homomorphism of profinite groups, `A` a finite discrete `G`-module
killed by `n`, and `f : B → C` a map from a discrete `G`-module to a discrete `H`-module compatible
with `φ`, both divisible by `n`. The comparisons of `Ext` into a divisible module with the
cohomology of the internal hom (`ExtInternalHomComparison`) carry the restriction map
`Extʳ_G(A, B) → Extʳ_H(A, C)` to the map `Hʳ(G, Hom(A, B)) → Hʳ(H, Hom(A, C))` of continuous
cohomology (`ExtInternalHomComparison.iso_extRes`). The proof is by dimension shifting in `B`, as
for `ExtComparison.iso_res`.
-/

namespace SectionConjecture.Standard

open CategoryTheory Abelian TauCeti TauCeti.ContCohomology DiscreteMod

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] [DistribMulAction H A] [ContinuousSMul H A]

section Maps

variable {B C : Type} [AddCommGroup B] [DistribMulAction G B] [AddCommGroup C]
  [DistribMulAction H C]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H] [TopologicalSpace A] [DiscreteTopology A]
  [ContinuousSMul G A] [ContinuousSMul H A] in
/-- The map `Hom(A, B) → Hom(A, C)` given by `f : B → C`, for actions of two groups. -/
def internalHomPair (f : B →+ C) : InternalHom G A B →+ InternalHom H A C where
  toFun ψ := InternalHom.of H (f.comp ψ.toAddMonoidHom)
  map_zero' := InternalHom.ext (AddMonoidHom.ext fun _ ↦ _root_.map_zero f)
  map_add' _ _ := InternalHom.ext (AddMonoidHom.ext fun _ ↦ _root_.map_add f _ _)

omit [TopologicalSpace A] [DiscreteTopology A] [ContinuousSMul G A] [ContinuousSMul H A]
  [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup H] [CompactSpace H] in
theorem internalHomPair_smul (φ : H →ₜ* G) (hA : ∀ (h : H) (a : A), h • a = φ h • a) (f : B →+ C)
    (hf : ∀ (h : H) (b : B), f (φ h • b) = h • f b) (h : H) (ψ : InternalHom G A B) :
    (internalHomPair f (φ h • ψ) : InternalHom H A C) = h • internalHomPair f ψ := by
  refine InternalHom.ext (AddMonoidHom.ext fun a ↦ ?_)
  change f (φ h • ψ.toAddMonoidHom ((φ h)⁻¹ • a)) = h • f (ψ.toAddMonoidHom (h⁻¹ • a))
  rw [hf, hA, map_inv]

end Maps

/-- The identity of `A`, as a morphism from `A` over `H` to the restriction of `A` over `G`, when
`H` acts on `A` through `φ`. -/
def ofIsoRes (φ : H →ₜ* G) (hA : ∀ (h : H) (a : A), h • a = φ h • a) :
    of H A ⟶ (res φ).obj (of G A) :=
  ObjectProperty.homMk (Rep.ofHom ⟨LinearMap.id, fun h ↦ by ext a; exact hA h a⟩)

/-- **The comparison of `Ext` with the cohomology of the internal hom commutes with
restriction.** -/
theorem ExtInternalHomComparison.iso_extRes [Finite A] {cG : ExtComparison G} {cH : ExtComparison H}
    {n : ℕ} (hn : n ≠ 0) (hA : ∀ a : A, n • a = 0) (kG : ExtInternalHomComparison cG A n)
    (kH : ExtInternalHomComparison cH A n) (φ : H →ₜ* G) (hact : ∀ (h : H) (a : A), h • a = φ h • a)
    (r : ℕ) (B C : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B] [AddCommGroup C] [TopologicalSpace C]
    [DiscreteTopology C] [DistribMulAction H C] [ContinuousSMul H C]
    (hB : ∀ b : B, ∃ b₀, n • b₀ = b) (hC : ∀ b : C, ∃ b₀, n • b₀ = b) (f : B →+ C)
    (hf : ∀ (h : H) (b : B), f (φ h • b) = h • f b) (e : Ext (of G A) (of G B) r) :
    kH.iso r C hC ((Ext.mk₀ (ofIsoRes φ hact)).comp (extRes φ (of G A) f hf r e) (zero_add r)) =
      (_root_.ContinuousCohomology.map φ (ofDiscreteModulePair (φ : H →* G)
        (internalHomPair (G := G) (H := H) (A := A) f).toIntLinearMap
        (internalHomPair_smul φ hact f hf)) r).hom (kG.iso r B hB e) := by
  sorry

end SectionConjecture.Standard
