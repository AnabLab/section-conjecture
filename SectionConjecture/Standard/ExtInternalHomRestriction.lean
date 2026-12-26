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
open TauCeti.ContinuousCohomology (map_degreeZeroClass)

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

/-- The maps `internalHomPair` commute with the connecting maps. -/
private theorem delta_internalHomPair [Finite A] {n r : ℕ} {B I Q C J P : Type}
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B] [AddCommGroup I] [TopologicalSpace I] [DiscreteTopology I]
    [DistribMulAction G I] [ContinuousSMul G I] [AddCommGroup Q] [TopologicalSpace Q]
    [DiscreteTopology Q] [DistribMulAction G Q] [ContinuousSMul G Q] [AddCommGroup C]
    [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction H C] [ContinuousSMul H C]
    [AddCommGroup J] [TopologicalSpace J] [DiscreteTopology J] [DistribMulAction H J]
    [ContinuousSMul H J] [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction H P] [ContinuousSMul H P]
    (S : DiscreteShortExact G B I Q) (T : DiscreteShortExact H C J P) (φ : H →ₜ* G)
    (hact : ∀ (h : H) (a : A), h • a = φ h • a) (hA : ∀ a : A, n • a = 0)
    (hB : ∀ b : B, ∃ b₀, n • b₀ = b) (hC : ∀ b : C, ∃ b₀, n • b₀ = b)
    (f : B →+ C) (fI : I →+ J) (fQ : Q →+ P) (hf : ∀ (h : H) (b : B), f (φ h • b) = h • f b)
    (hI : ∀ (h : H) (b : I), fI (φ h • b) = h • fI b)
    (hQ : ∀ (h : H) (b : Q), fQ (φ h • b) = h • fQ b) (hincl : ∀ b, fI (S.incl b) = T.incl (f b))
    (hproj : ∀ b, fQ (S.proj b) = T.proj (fI b))
    (x : continuousCohomology r (ofDiscreteModule ℤ G (InternalHom G A Q))) :
    (_root_.ContinuousCohomology.map φ (ofDiscreteModulePair (φ : H →* G)
        (internalHomPair (G := G) (H := H) (A := A) f).toIntLinearMap
        (internalHomPair_smul φ hact f hf)) (r + 1)).hom
          (((internalHomShortExact S hA hB).delta r).hom x) =
      ((internalHomShortExact T hA hC).delta r).hom
        ((_root_.ContinuousCohomology.map φ (ofDiscreteModulePair (φ : H →* G)
          (internalHomPair (G := G) (H := H) (A := A) fQ).toIntLinearMap
          (internalHomPair_smul φ hact fQ hQ)) r).hom x) := by
  have h := (internalHomShortExact S hA hB).delta_map
    (internalHomShortExact T hA hC) φ (internalHomPair f) (internalHomPair fI)
    (internalHomPair fQ) (internalHomPair_smul φ hact f hf) (internalHomPair_smul φ hact fI hI)
    (internalHomPair_smul φ hact fQ hQ)
    (fun ψ ↦ InternalHom.ext (AddMonoidHom.ext fun a ↦ hincl (ψ.toAddMonoidHom a)))
    (fun ψ ↦ InternalHom.ext (AddMonoidHom.ext fun a ↦ hproj (ψ.toAddMonoidHom a))) r
  exact congrArg (fun u ↦ u.hom x) h

/-- The identity of `A`, as a morphism from `A` over `H` to the restriction of `A` over `G`, when
`H` acts on `A` through `φ`. -/
def ofIsoRes (φ : H →ₜ* G) (hA : ∀ (h : H) (a : A), h • a = φ h • a) :
    of H A ⟶ (res φ).obj (of G A) :=
  ObjectProperty.homMk (Rep.ofHom ⟨LinearMap.id, fun h ↦ by ext a; exact hA h a⟩)

private theorem iso_extConnecting [Finite A] {c : ExtComparison G} {n : ℕ} (hA : ∀ a : A, n • a = 0)
    (k : ExtInternalHomComparison c A n) (r : ℕ) (B : Type) [AddCommGroup B]
    [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B]
    (hB : ∀ b : B, ∃ b₀, n • b₀ = b) (hQ : ∀ b : InjCoindQuotient G B, ∃ b₀, n • b₀ = b)
    (w : Ext (of G A) (of G (InjCoindQuotient G B)) r) :
    k.iso (r + 1) B hB (extConnecting (of G A) (injCoindShortExact G B) r w) =
      ((internalHomShortExact (injCoindShortExact G B) hA hB).delta r).hom (k.iso r _ hQ w) :=
  k.iso_comp_extClass hA r B hB hQ w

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
  induction r generalizing B C with
  | zero =>
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
    let g' : A →+[G] B :=
      { toFun := fun a ↦ g.hom.hom a
        map_zero' := _root_.map_zero g.hom.hom
        map_add' := _root_.map_add g.hom.hom
        map_smul' := fun k a ↦ Rep.hom_comm_apply g.hom k a }
    have hg : g = ofHom g' := (smooth G).ι.map_injective (by ext a; rfl)
    let k : A →+[H] C := { f.comp g'.toAddMonoidHom with
      map_smul' := fun h a ↦ by
        change f (g' (h • a)) = h • f (g' a)
        rw [hact, map_smul, hf] }
    have hk : ofIsoRes φ hact ≫ (res φ).map g ≫ resOfHom φ f hf = ofHom k :=
      (smooth H).ι.map_injective (by ext a; rfl)
    rw [extRes_mk₀, Ext.mk₀_comp_mk₀, hk, kH.iso_mk₀, hg, kG.iso_mk₀]
    exact (map_degreeZeroClass φ (ofDiscreteModulePair (φ : H →* G)
      (internalHomPair (G := G) (H := H) (A := A) f).toIntLinearMap
      (internalHomPair_smul φ hact f hf)) _ _).symm
  | succ r ih =>
    let S := injCoindShortExact G B
    let T := injCoindShortExact H C
    obtain ⟨fI, fQ, hI, hQ, hincl, hproj⟩ := exists_extend_injCoindShortExact S φ f hf
    have hBQ := ExtInternalHom.exists_nsmul_eq_injCoindQuotient (G := G) B hn
    have hCQ := ExtInternalHom.exists_nsmul_eq_injCoindQuotient (G := H) C hn
    obtain ⟨q, rfl⟩ := extConnecting_surjective (of G A) S r e
    rw [extRes_extConnecting S T φ (of G A) f fI fQ hf hI hQ hincl hproj q,
      mk₀_comp_extConnecting T (ofIsoRes φ hact), iso_extConnecting hA kH r C hC hCQ,
      iso_extConnecting hA kG r B hB hBQ, ih _ _ hBQ hCQ fQ hQ q]
    exact (delta_internalHomPair S T φ hact hA hB hC f fI fQ hf hI hQ hincl hproj _).symm

end SectionConjecture.Standard
