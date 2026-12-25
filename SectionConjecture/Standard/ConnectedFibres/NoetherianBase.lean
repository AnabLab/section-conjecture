import SectionConjecture.Standard.ConnectedFibres.Cech
import SectionConjecture.Standard.ConnectedFibres.KernelRank
import SectionConjecture.Standard.ConnectedFibres.ResidueExtension

/-!
# Constancy of the number of connected components over a Noetherian base

Let `f : X ⟶ S` be proper and flat over a Noetherian affine scheme. The dimension of the space of
global functions of the fibre is constant near every point of `S` whose fibre is geometrically
reduced (`exists_eventually_h0_eq`); see [EGA III₂, Proposition 7.8.6 and Corollaire 7.8.7].
-/

open CategoryTheory Limits AlgebraicGeometry TensorProduct IsLocalRing

universe u

namespace SectionConjecture.Standard.ConnectedFibres

section Dimension

variable {R D₀ D₁ : Type u} [CommRing R] [AddCommGroup D₀] [Module R D₀] [Module.Finite R D₀]
  [AddCommGroup D₁] [Module R D₁] [Module.Finite R D₁] (d : D₀ →ₗ[R] D₁)

/-- The dimension of the kernel does not change under field extensions. -/
theorem finrank_ker_baseChange_eq (K L : Type u) [Field K] [Field L] [Algebra R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] :
    Module.finrank L (LinearMap.ker (d.baseChange L)) =
      Module.finrank K (LinearMap.ker (d.baseChange K)) := by
  have h (M : Type u) [AddCommGroup M] [Module R M] :
      Module.finrank L (L ⊗[R] M) = Module.finrank K (K ⊗[R] M) := by
    rw [← (AlgebraTensorModule.cancelBaseChange R K L L M).finrank_eq, Module.finrank_baseChange]
  have h1 := finrank_ker_baseChange d K
  have h2 := finrank_ker_baseChange d L
  rw [h D₀, h (D₁ ⧸ LinearMap.range d), h D₁, h1] at h2
  exact (Nat.add_right_cancel h2).symm

theorem finrank_ker_residueField (L : Type u) [Field L] [Algebra R L] (p : Ideal R) [p.IsPrime]
    (hp : p = RingHom.ker (algebraMap R L)) :
    Module.finrank L (LinearMap.ker (d.baseChange L)) =
      Module.finrank p.ResidueField (LinearMap.ker (d.baseChange p.ResidueField)) := by
  let ψ : p.ResidueField →+* L := Ideal.ResidueField.lift p (algebraMap R L) hp.le
    fun x hx => IsUnit.mk0 _ fun h => hx (hp ▸ h)
  let : Algebra p.ResidueField L := ψ.toAlgebra
  have : IsScalarTower R p.ResidueField L := .of_algebraMap_eq fun r =>
    (Ideal.ResidueField.lift_algebraMap ..).symm
  exact finrank_ker_baseChange_eq d p.ResidueField L

end Dimension

variable {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S)

/-- The morphism to an affine scheme `S` given by an algebra over its functions. -/
noncomputable def specTo (S : Scheme.{u}) [IsAffine S] (B : Type u) [CommRing B]
    [Algebra Γ(S, ⊤) B] : Spec (.of B) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) B)) ≫ S.isoSpec.inv

theorem specMap_specTo {B B' : Type u} [CommRing B] [Algebra Γ(S, ⊤) B] [CommRing B']
    [Algebra Γ(S, ⊤) B'] (φ : B →+* B')
    (hφ : ∀ r, φ (algebraMap Γ(S, ⊤) B r) = algebraMap Γ(S, ⊤) B' r) :
    Spec.map (CommRingCat.ofHom φ) ≫ specTo S B = specTo S B' := by
  rw [specTo, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, specTo]
  congr 3
  exact RingHom.ext hφ

variable {f} in
theorem exists_isPullback {B B' : Type u} [CommRing B] [Algebra Γ(S, ⊤) B] [CommRing B']
    [Algebra Γ(S, ⊤) B'] (φ : B →+* B')
    (hφ : ∀ r, φ (algebraMap Γ(S, ⊤) B r) = algebraMap Γ(S, ⊤) B' r)
    {Y Y' : Scheme.{u}} {a : Y ⟶ X} {g : Y ⟶ Spec (.of B)} (h : IsPullback a g f (specTo S B))
    {a' : Y' ⟶ X} {g' : Y' ⟶ Spec (.of B')} (h' : IsPullback a' g' f (specTo S B')) :
    ∃ b : Y' ⟶ Y, IsPullback b g' g (Spec.map (CommRingCat.ofHom φ)) := by
  have hq := specMap_specTo φ hφ
  let b : Y' ⟶ Y := h.lift a' (g' ≫ Spec.map (CommRingCat.ofHom φ)) (by
    rw [Category.assoc, hq, h'.w])
  refine ⟨b, IsPullback.of_right (h₁₂ := a) (v₁₃ := f) (h₂₂ := specTo S B) ?_ (h.lift_snd ..) h⟩
  rw [h.lift_fst, hq]
  exact h'

/-- Partitions of the special fibre lift to infinitesimal thickenings. -/
theorem exists_isPartition_of_nilpotent {B B' : Type u} [CommRing B] [Algebra Γ(S, ⊤) B]
    [CommRing B'] [Algebra Γ(S, ⊤) B'] (φ : B →+* B')
    (hφ : ∀ r, φ (algebraMap Γ(S, ⊤) B r) = algebraMap Γ(S, ⊤) B' r)
    (hs : Function.Surjective φ) (hn : ∀ x ∈ RingHom.ker φ, IsNilpotent x)
    {Y Y' : Scheme.{u}} {a : Y ⟶ X} {g : Y ⟶ Spec (.of B)} (h : IsPullback a g f (specTo S B))
    {a' : Y' ⟶ X} {g' : Y' ⟶ Spec (.of B')} (h' : IsPullback a' g' f (specTo S B'))
    {ι : Type*} {U : ι → Y'.Opens} (hU : IsPartition U) :
    ∃ V : ι → Y.Opens, IsPartition V := by
  obtain ⟨b, hb⟩ := exists_isPullback φ hφ h h'
  have h1 : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ)) :=
    IsClosedImmersion.spec_of_surjective _ hs
  have h2 : Surjective (Spec.map (CommRingCat.ofHom φ)) := by
    refine ⟨fun x => ?_⟩
    have : x ∈ Set.range (PrimeSpectrum.comap φ) := by
      rw [range_comap_of_surjective _ _ hs]
      exact fun y hy => x.2.mem_of_pow_mem _ ((hn y hy).choose_spec ▸ zero_mem _)
    exact this
  have : IsClosedImmersion b := MorphismProperty.of_isPullback hb.flip h1
  have : Surjective b := MorphismProperty.of_isPullback hb.flip h2
  exact hU.exists_lift b

theorem isPartition_preimage_of_field {B B' : Type u} [Field B] [Algebra Γ(S, ⊤) B]
    [Field B'] [Algebra Γ(S, ⊤) B'] (φ : B →+* B')
    (hφ : ∀ r, φ (algebraMap Γ(S, ⊤) B r) = algebraMap Γ(S, ⊤) B' r)
    {Y Y' : Scheme.{u}} {a : Y ⟶ X} {g : Y ⟶ Spec (.of B)} (h : IsPullback a g f (specTo S B))
    {a' : Y' ⟶ X} {g' : Y' ⟶ Spec (.of B')} (h' : IsPullback a' g' f (specTo S B'))
    {ι : Type*} {U : ι → Y.Opens} (hU : IsPartition U) :
    ∃ V : ι → Y'.Opens, IsPartition V := by
  obtain ⟨b, hb⟩ := exists_isPullback φ hφ h h'
  have : Surjective b := MorphismProperty.of_isPullback (P := @Surjective) hb.flip
    ⟨fun x => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  exact ⟨_, hU.preimage b⟩

theorem exists_injective_of_isPartition {B : Type u} [CommRing B] [IsLocalRing B]
    (hB : IsNilpotent (maximalIdeal B)) {Y : Scheme.{u}} (g : Y ⟶ Spec (.of B)) [Flat g] {r : ℕ}
    {W : Fin r → Y.Opens} (hW : IsPartition W) {M : Type u} [AddCommGroup M] [Module B M]
    (e : M ≃+ Γ(Y, ⊤)) (he : ∀ (b : B) (x : M), e (b • x) = structureHom g b * e x) :
    ∃ j : (Fin r → B) →ₗ[B] M, Function.Injective j := by
  let j : (Fin r → B) →ₗ[B] M :=
    { e.symm.toAddMonoidHom.comp (hW.piece g) with
      map_smul' := fun b x => by
        apply e.injective
        change e (e.symm (hW.piece _ (b • x))) = e (b • e.symm (hW.piece _ x))
        rw [he, e.apply_symm_apply, e.apply_symm_apply, hW.piece_smul] }
  exact ⟨j, e.symm.injective.comp (hW.piece_injective _ hB)⟩

theorem h0_eq_finrank_ker {D₀ D₁ : Type u} [AddCommGroup D₀] [Module Γ(S, ⊤) D₀]
    [AddCommGroup D₁] [Module Γ(S, ⊤) D₁] (d : D₀ →ₗ[Γ(S, ⊤)] D₁)
    (hd : ∀ (B : Type u) [CommRing B] [Algebra Γ(S, ⊤) B] {Y : Scheme.{u}}
        (a : Y ⟶ X) (ρ : Y ⟶ Spec (.of B)) (_ : IsPullback a ρ f (specTo S B)),
        ∃ e : LinearMap.ker (d.baseChange B) ≃+ Γ(Y, ⊤),
          ∀ (b : B) (x), e (b • x) = structureHom ρ b * e x)
    (L : Type u) [Field L] [Algebra Γ(S, ⊤) L] {Y : Scheme.{u}} (a : Y ⟶ X)
    (g : Y ⟶ Spec (.of L)) (h : IsPullback a g f (specTo S L)) :
    h0 g = Module.finrank L (LinearMap.ker (d.baseChange L)) := by
  obtain ⟨e, he⟩ := hd L a g h
  let := (structureHom g).toAlgebra
  let e' : LinearMap.ker (d.baseChange L) ≃ₗ[L] Γ(Y, ⊤) := { e with map_smul' := he }
  exact e'.finrank_eq.symm

/-- Let `d` compute the global functions of `X` over all algebras. At every prime there is a flat
local extension `A` of the local ring such that the kernel of `d` over `A ⧸ 𝔪ⁿ` contains a free
module of the right rank. -/
theorem exists_local_extension [IsProper f] [Flat f] [IsNoetherianRing Γ(S, ⊤)]
    {D₀ D₁ : Type u} [AddCommGroup D₀] [Module Γ(S, ⊤) D₀] [AddCommGroup D₁] [Module Γ(S, ⊤) D₁]
    (d : D₀ →ₗ[Γ(S, ⊤)] D₁)
    (hd : ∀ (B : Type u) [CommRing B] [Algebra Γ(S, ⊤) B] {Y : Scheme.{u}}
        (a : Y ⟶ X) (ρ : Y ⟶ Spec (.of B)) (_ : IsPullback a ρ f (specTo S B)),
        ∃ e : LinearMap.ker (d.baseChange B) ≃+ Γ(Y, ⊤),
          ∀ (b : B) (x), e (b • x) = structureHom ρ b * e x)
    (p : PrimeSpectrum Γ(S, ⊤))
    [GeometricallyReduced (pullback.snd f (specTo S p.asIdeal.ResidueField))] :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsLocalRing A)
      (_ : IsNoetherianRing A) (_ : Algebra (Localization.AtPrime p.asIdeal) A)
      (_ : Module.Flat (Localization.AtPrime p.asIdeal) A)
      (_ : IsLocalHom (algebraMap (Localization.AtPrime p.asIdeal) A)) (_ : Algebra Γ(S, ⊤) A)
      (_ : IsScalarTower Γ(S, ⊤) (Localization.AtPrime p.asIdeal) A), ∀ n : ℕ, n ≠ 0 →
      ∃ j : (Fin (Module.finrank (ResidueField A) (LinearMap.ker (d.baseChange (ResidueField A)))) →
        A ⧸ maximalIdeal A ^ n) →ₗ[A ⧸ maximalIdeal A ^ n]
          LinearMap.ker (d.baseChange (A ⧸ maximalIdeal A ^ n)), Function.Injective j := by
  let R := Γ(S, ⊤)
  let A₀ := Localization.AtPrime p.asIdeal
  let K := ResidueField A₀
  have hK := IsPullback.of_hasPullback f (specTo S K)
  have : GeometricallyReduced (pullback.snd f (specTo S K)) := ‹_›
  obtain ⟨L, _, _, _, hL⟩ :=
    exists_finiteDimensional_isPartition (pullback.snd f (specTo S K))
  let : Algebra A₀ L := ((algebraMap K L).comp (algebraMap A₀ K)).toAlgebra
  have t1 : IsScalarTower A₀ K L := .of_algebraMap_eq fun _ => rfl
  let : Algebra R L := ((algebraMap A₀ L).comp (algebraMap R A₀)).toAlgebra
  have t2 : IsScalarTower R A₀ L := .of_algebraMap_eq fun _ => rfl
  have : IsLocalHom (algebraMap A₀ K) := inferInstanceAs (IsLocalHom (residue A₀))
  have : IsLocalHom (algebraMap A₀ L) :=
    RingHom.isLocalHom_comp (algebraMap K L) (algebraMap A₀ K)
  have : Module.Finite A₀ K := .of_surjective (Algebra.linearMap A₀ K) residue_surjective
  have : Module.Finite A₀ L := .trans K L
  obtain ⟨t, ht⟩ := (inferInstance : Algebra.FiniteType A₀ L).out
  obtain ⟨A, _, _, _, _, _, _, φ, hφ⟩ := exists_flat_local_of_finset t A₀
    (fun x _ => Algebra.IsIntegral.isIntegral x) ht
  let : Algebra R A := ((algebraMap A₀ A).comp (algebraMap R A₀)).toAlgebra
  have t3 : IsScalarTower R A₀ A := .of_algebraMap_eq fun _ => rfl
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun n hn => ?_⟩
  let k := ResidueField A
  let B := A ⧸ maximalIdeal A ^ n
  have h1 := IsPullback.of_hasPullback f (specTo S L)
  have h2 := IsPullback.of_hasPullback f (specTo S k)
  have h3 := IsPullback.of_hasPullback f (specTo S B)
  have hKL (r : R) : algebraMap K L (algebraMap R K r) = algebraMap R L r := rfl
  obtain ⟨b, hb⟩ := exists_isPullback (algebraMap K L) hKL hK h1
  obtain ⟨U, hU⟩ := hL _ _ _ hb
  have hLk (r : R) : φ (algebraMap R L r) = algebraMap R k r := hφ (algebraMap R A₀ r)
  obtain ⟨V, hV⟩ := isPartition_preimage_of_field f φ hLk h1 h2 hU
  let ψ : B →+* k := Ideal.Quotient.factor (Ideal.pow_le_self hn)
  have hψ : Function.Surjective ψ := Ideal.Quotient.factor_surjective _
  have hBk (r : R) : ψ (algebraMap R B r) = algebraMap R k r := rfl
  have hm : (maximalIdeal A).map (Ideal.Quotient.mk (maximalIdeal A ^ n)) ^ n = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have hker (x : B) (hx : x ∈ RingHom.ker ψ) : x ∈
      (maximalIdeal A).map (Ideal.Quotient.mk (maximalIdeal A ^ n)) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have hnil (x : B) (hx : x ∈ RingHom.ker ψ) : IsNilpotent x := by
    refine ⟨n, ?_⟩
    have := Ideal.pow_mem_pow (hker x hx) n
    rwa [hm] at this
  have hex := exists_isPartition_of_nilpotent f ψ hBk hψ hnil h3 h2 hV
  have : Nontrivial B := ψ.domain_nontrivial
  have : IsLocalRing B := .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hB : IsNilpotent (maximalIdeal B) := by
    refine ⟨n, le_bot_iff.mp ((Ideal.pow_right_mono (fun x hx => hker x ?_) n).trans hm.le)⟩
    by_contra h0
    obtain ⟨y, hy⟩ := hψ (ψ x)⁻¹
    have hu : ψ (x * y) = 1 := by rw [map_mul, hy, mul_inv_cancel₀ h0]
    have : IsUnit (x * y) := by
      have h5 : IsNilpotent (x * y - 1) := hnil _ (by
        rw [RingHom.mem_ker, map_sub, hu, map_one, sub_self])
      simpa using h5.isUnit_add_one
    exact hx (isUnit_of_mul_isUnit_left this)
  have hr : h0 (pullback.snd f (specTo S K)) =
      Module.finrank k (LinearMap.ker (d.baseChange k)) := by
    have : IsProper (pullback.snd f (specTo S K)) := inferInstance
    let : Algebra K k := (φ.comp (algebraMap K L)).toAlgebra
    have hKk (r : R) : algebraMap K k (algebraMap R K r) = algebraMap R k r := hLk r
    obtain ⟨b', hb'⟩ := exists_isPullback (algebraMap K k) hKk hK h2
    rw [← h0_eq_of_isPullback _ k _ _ hb', h0_eq_finrank_ker f d hd k _ _ h2]
  rw [hr] at hex
  obtain ⟨W, hW⟩ := hex
  obtain ⟨e, he⟩ := hd B _ _ h3
  exact exists_injective_of_isPartition (M := LinearMap.ker (d.baseChange B)) hB
    (pullback.snd f (specTo S B)) hW e he

/-- **Local constancy of `h⁰`** for proper flat families over a Noetherian affine base, near the
points with geometrically reduced fibre [EGA III₂, 7.8.6 and 7.8.7]. -/
theorem exists_eventually_h0_eq [IsNoetherianRing Γ(S, ⊤)] [IsProper f] [Flat f] :
    ∃ r : PrimeSpectrum Γ(S, ⊤) → ℕ, (∀ p : PrimeSpectrum Γ(S, ⊤),
      GeometricallyReduced (pullback.snd f (specTo S p.asIdeal.ResidueField)) →
        ∀ᶠ q in nhds p, r q = r p) ∧
      ∀ (L : Type u) [Field L] [Algebra Γ(S, ⊤) L] (Y : Scheme.{u}) (a : Y ⟶ X)
        (g : Y ⟶ Spec (.of L)) (_ : IsPullback a g f (specTo S L)),
          h0 g = r ⟨RingHom.ker (algebraMap Γ(S, ⊤) L), RingHom.ker_isPrime _⟩ := by
  obtain ⟨D₀, D₁, _, _, _, _, _, _, _, _, d, hd⟩ := exists_sections_model f
  refine ⟨_, fun p _ => eventually_finrank_ker_eq d p (exists_local_extension f d hd p),
    fun L _ _ Y a g h => ?_⟩
  rw [h0_eq_finrank_ker f d hd L a g h]
  have : (RingHom.ker (algebraMap Γ(S, ⊤) L)).IsPrime := RingHom.ker_isPrime _
  exact finrank_ker_residueField d L (RingHom.ker (algebraMap Γ(S, ⊤) L)) rfl

end SectionConjecture.Standard.ConnectedFibres
