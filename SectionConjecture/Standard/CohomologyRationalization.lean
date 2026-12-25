import Mathlib.NumberTheory.Padics.PadicIntegers
import SectionConjecture.PartI.CohomologySpecialization

/-!
# Continuous cohomology with coefficients in a rationalized lattice

For a compact group `G` and a `ℤ_p`-lattice `X` in a `ℚ_p`-representation `Y`, every class of
`Hⁿ(G, Y)` becomes, after multiplication by a power of `p`, the specialization of a class of
`Hⁿ(G, X)` (`exists_pow_smul_eq_cohomologySpecialization`), and the kernel of the specialization
is `p`-power torsion (`exists_pow_smul_eq_zero_of_cohomologySpecialization_eq_zero`). Draft §5
uses the first to pass from `ℚ_p`-coefficients to the integral edge classes of
`MetroClassesLim.lean` (splitglobal.tex l.352–375, through `exists_sub_eq_inflH2`).
-/

namespace SectionConjecture.Standard

open CategoryTheory PartI TopRep

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Aux

variable {X : TopRep ℤ_[p] G} {Y : TopRep ℚ_[p] G}

/-- The specialization on the coinduced resolution is equivariant. -/
private theorem resolutionSpec_equivariant' (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (i : ℕ) (g : G) (x : resolutionX X i) :
    resolutionSpec f i ((resolutionX X i).ρ g x) =
      (resolutionX Y i).ρ g (resolutionSpec f i x) := by
  induction i with
  | zero => exact hf g x
  | succ i ih => exact ContinuousMap.ext fun a ↦ ih (x (g⁻¹ * a))

/-- The specialization on the coinduced resolution commutes with its differentials. -/
private theorem resolutionSpec_d' (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y) (i : ℕ)
    (x : resolutionX X i) :
    resolutionSpec f (i + 1) ((d X i).hom x) = (d Y i).hom (resolutionSpec f i x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [hom_d_succ, ContIntertwiningMap.sub_apply, map_sub]
    congr 1
    exact ContinuousMap.ext fun g ↦ ih (x g)

/-- The specialization on homogeneous cochains commutes with the differentials. -/
private theorem cochainSpec_d' (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (i j : ℕ) (x : (homogeneousCochains X).X i) :
    cochainSpec f hf j (((homogeneousCochains X).d i j).hom x) =
      ((homogeneousCochains Y).d i j).hom (cochainSpec f hf i x) := by
  by_cases h : i + 1 = j
  · subst j
    refine Subtype.ext ?_
    rw [coe_cochainSpec, homogeneousCochains.d_apply, homogeneousCochains.d_apply,
      coe_cochainSpec]
    exact resolutionSpec_d' f (i + 1) x.val
  · rw [(homogeneousCochains X).shape i j h, (homogeneousCochains Y).shape i j h]
    simp

/-- The range of a `ℤ_p`-semilinear map into a `ℚ_p`-module is stable under `p`. -/
private theorem pow_smul_mem_range_mono {A B : Type*} [AddCommGroup A] [Module ℤ_[p] A]
    [AddCommGroup B] [Module ℚ_[p] B] (F : A →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] B) (y : B) :
    Monotone fun a : ℕ ↦ (p : ℚ_[p]) ^ a • y ∈ Set.range F := by
  refine monotone_nat_of_le_succ fun a ⟨x, hx⟩ ↦ ⟨(p : ℤ_[p]) • x, ?_⟩
  rw [F.map_smulₛₗ, hx, pow_succ', mul_smul, map_natCast]

/-- Open embeddings with `p`-power spanning image pass to the coinduced resolution, for compact
`G`. -/
private theorem resolutionSpec_isOpenEmbedding [CompactSpace G]
    (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y) (hfe : Topology.IsOpenEmbedding f)
    (hspan : ∀ y : Y, ∃ a : ℕ, (p : ℚ_[p]) ^ a • y ∈ Set.range f) (i : ℕ) :
    Topology.IsOpenEmbedding (resolutionSpec f i) ∧
      ∀ y : resolutionX Y i, ∃ a : ℕ, (p : ℚ_[p]) ^ a • y ∈ Set.range (resolutionSpec f i) := by
  induction i with
  | zero => exact ⟨hfe, hspan⟩
  | succ i ih =>
    obtain ⟨hF, hFs⟩ := ih
    set F := resolutionSpec f i
    let Fc : C(resolutionX X i, resolutionX Y i) := ⟨F, F.continuous⟩
    -- the range is the set of maps with values in the range of `F`
    have hrange : Set.range (resolutionSpec f (i + 1)) =
        {φ : C(G, resolutionX Y i) | Set.MapsTo φ Set.univ (Set.range F)} := by
      ext φ
      constructor
      · rintro ⟨ψ, rfl⟩ g _
        exact ⟨_, (resolutionSpec_succ_apply f i ψ g).symm⟩
      · intro h
        choose ψ hψ using fun g ↦ h (Set.mem_univ g)
        have hc : Continuous ψ := hF.isInducing.continuous_iff.2 (by
          simpa only [Function.comp_def, hψ] using φ.continuous)
        exact ⟨(⟨ψ, hc⟩ : C(G, resolutionX X i)), ContinuousMap.ext fun g ↦
          (resolutionSpec_succ_apply f i _ g).trans (hψ g)⟩
    refine ⟨⟨?_, ?_⟩, fun φ ↦ ?_⟩
    · exact ContinuousMap.isEmbedding_postcomp Fc hF.isEmbedding
    · rw [hrange]
      exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hF.isOpen_range
    · -- the compact image of `φ` lies in one of the increasing open sets `p^{-a} range F`
      obtain ⟨a, ha⟩ := (isCompact_range φ.continuous).elim_directed_cover
        (fun a : ℕ ↦ {y : resolutionX Y i | (p : ℚ_[p]) ^ a • y ∈ Set.range F})
        (fun a ↦ hF.isOpen_range.preimage (continuous_const_smul _))
        (fun y _ ↦ Set.mem_iUnion.2 (hFs y))
        (Monotone.directed_le fun a b hab y hy ↦
          pow_smul_mem_range_mono F.toLinearMap y hab hy)
      refine ⟨a, ?_⟩
      rw [hrange]
      rintro g -
      exact ha ⟨g, rfl⟩

end Aux

/-- **Standard result.** Let `G` be a compact group, `Y` a continuous `ℚ_p`-representation of `G`
and `X ⊆ Y` a `G`-stable open `ℤ_p`-lattice, given by an equivariant open embedding
`f : X → Y` whose image spans `Y` over `ℚ_p` (every `y` has `p^a y ∈ f(X)`). Then for every
class `c ∈ Hⁿ(G, Y)` some `p^a c` is the specialization of a class of `Hⁿ(G, X)`.

A continuous cochain `Gⁿ⁺¹ → Y` has compact image, which is covered by the increasing open sets
`p^{-a} f(X)`, so it has values in one of them; then `p^a` times the cochain is `f` composed
with a continuous cochain with values in `X`, which is a cocycle and equivariant when the
original one is, as `f` is injective. So `Hⁿ(G, Y) = Hⁿ(G, X) ⊗ ℚ_p` (J. Tate, *Relations
between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2). Mathlib and TauCeti
have only the specialization map itself (`cohomologySpecialization`, in this repository). -/
theorem exists_pow_smul_eq_cohomologySpecialization [CompactSpace G] {X : TopRep ℤ_[p] G}
    {Y : TopRep ℚ_[p] G} (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (hfe : Topology.IsOpenEmbedding f)
    (hspan : ∀ y : Y, ∃ a : ℕ, (p : ℚ_[p]) ^ a • y ∈ Set.range f) (n : ℕ)
    (c : continuousCohomology n Y) :
    ∃ (a : ℕ) (b : continuousCohomology n X),
      (p : ℚ_[p]) ^ a • c = cohomologySpecialization f hf n b := by
  set KX := homogeneousCochains X
  set KY := homogeneousCochains Y
  obtain ⟨z, rfl⟩ := KY.homologyπ_surjective n c
  set w := KY.iCycles n z
  obtain ⟨hE, hEs⟩ := resolutionSpec_isOpenEmbedding f hfe hspan (n + 1)
  obtain ⟨a, v, hv⟩ := hEs w.val
  -- the lift is invariant, as the specialization is injective and equivariant
  have hinv : ∀ g : G, (resolutionX X (n + 1)).ρ g v = v := fun g ↦ hE.injective (by
    rw [resolutionSpec_equivariant' f hf, hv, map_smul, w.prop g])
  let v' : KX.X n := ⟨v, hinv⟩
  have hv' : cochainSpec f hf n v' = (p : ℚ_[p]) ^ a • w := Subtype.ext hv
  -- and a cocycle
  have hd : (KX.d n (n + 1)).hom v' = 0 := by
    have h1 : cochainSpec f hf (n + 1) ((KX.d n (n + 1)).hom v') =
        (KY.d n (n + 1)).hom (cochainSpec f hf n v') := by
      refine Subtype.ext ?_
      rw [coe_cochainSpec, homogeneousCochains.d_apply, homogeneousCochains.d_apply,
        coe_cochainSpec]
      exact resolutionSpec_d' f (n + 1) v
    have h2 : (KY.d n (n + 1)).hom w = 0 := KY.d_iCycles_apply (n + 1) z
    have h3 : cochainSpec f hf (n + 1) ((KX.d n (n + 1)).hom v') = 0 := by
      rw [h1, hv', map_smul, h2, smul_zero]
    refine Subtype.ext ((resolutionSpec_isOpenEmbedding f hfe hspan (n + 2)).1.injective ?_)
    refine (congrArg Subtype.val h3).trans ?_
    simp
  refine ⟨a, KX.homologyπ n (KX.cyclesMkOfEq v' (n + 1) (CochainComplex.next ℕ n) hd), ?_⟩
  refine (cohomologySpecialization_π f hf n _).trans ?_ |>.symm
  rw [← map_smul]
  refine congrArg (KY.homologyπ n).hom (KY.iCycles_injective n ?_)
  rw [iCycles_cocyclesSpecialization, HomologicalComplex.iCycles_cyclesMkOfEq, hv', map_smul]

/-- **Standard result.** The kernel half of `exists_pow_smul_eq_cohomologySpecialization`: in the
same situation, a class of `Hⁿ(G, X)` whose specialization to `Hⁿ(G, Y)` vanishes is killed by a
power of `p`. With it, `Hⁿ(G, X) ⊗ ℚ_p ≅ Hⁿ(G, Y)`.

If the specialization of a cocycle `z` is the coboundary of a cochain `w` with values in `Y`, then
`p^a w` lifts to a cochain with values in `X`, as in the proof above, and its coboundary is `p^a z`
because `f` is injective (J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36
(1976), 257–274, §2). -/
theorem exists_pow_smul_eq_zero_of_cohomologySpecialization_eq_zero [CompactSpace G]
    {X : TopRep ℤ_[p] G} {Y : TopRep ℚ_[p] G} (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (hfe : Topology.IsOpenEmbedding f)
    (hspan : ∀ y : Y, ∃ a : ℕ, (p : ℚ_[p]) ^ a • y ∈ Set.range f) (n : ℕ)
    (b : continuousCohomology n X) (hb : cohomologySpecialization f hf n b = 0) :
    ∃ a : ℕ, (p : ℤ_[p]) ^ a • b = 0 := by
  set KX := homogeneousCochains X
  set KY := homogeneousCochains Y
  obtain ⟨z, rfl⟩ := KX.homologyπ_surjective n b
  obtain ⟨m, hm⟩ : ∃ m, (ComplexShape.up ℕ).prev n = m := ⟨_, rfl⟩
  rw [cohomologySpecialization_π] at hb
  obtain ⟨w, hw⟩ := (KY.homologyπ_eq_zero_iff n hm).1 hb
  obtain ⟨hE, hEs⟩ := resolutionSpec_isOpenEmbedding f hfe hspan (m + 1)
  obtain ⟨a, v, hv⟩ := hEs w.val
  have hinv : ∀ g : G, (resolutionX X (m + 1)).ρ g v = v := fun g ↦ hE.injective (by
    rw [resolutionSpec_equivariant' f hf, hv, map_smul, w.prop g])
  let v' : KX.X m := ⟨v, hinv⟩
  have hv' : cochainSpec f hf m v' = (p : ℚ_[p]) ^ a • w := Subtype.ext hv
  have htiX : ∀ u : KX.X m, KX.iCycles n ((KX.toCycles m n).hom u) = (KX.d m n).hom u :=
    fun u ↦ ConcreteCategory.congr_hom (KX.toCycles_i m n) u
  have htiY : ∀ u : KY.X m, KY.iCycles n ((KY.toCycles m n).hom u) = (KY.d m n).hom u :=
    fun u ↦ ConcreteCategory.congr_hom (KY.toCycles_i m n) u
  have hw' : (KY.d m n).hom w = KY.iCycles n (cocyclesSpecialization f hf n z) := by
    rw [← hw]
    exact (htiY w).symm
  refine ⟨a, ?_⟩
  rw [← map_smul]
  refine (KX.homologyπ_eq_zero_iff n hm).2 ⟨v', KX.iCycles_injective n (Subtype.ext
    ((resolutionSpec_isOpenEmbedding f hfe hspan (n + 1)).1.injective ?_))⟩
  change (cochainSpec f hf n _).val = (cochainSpec f hf n _).val
  refine congrArg Subtype.val ?_
  rw [htiX, cochainSpec_d' f hf, hv', map_smul, hw', iCycles_cocyclesSpecialization, map_smul,
    (cochainSpec f hf n).map_smulₛₗ, map_pow, map_natCast]

end SectionConjecture.Standard
