import Mathlib.RingTheory.Invariant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import SectionConjecture.PartI.LevelChart
import SectionConjecture.Standard.GeometricBase

/-!
# Decomposition groups of the cover space

Families `g : Coord → levelDeck U` of deck transformations act on the coordinate ring
`LevelChartRing U s` of a chart of the cover space through `levelDeckMap`. When `U` is open and
its deck transformations include `Δ = Gal(Ω/K̄ F)`, the action factors through a finite group and
its invariants are the coordinate ring `ChartRing s` of the chart. So decomposition groups map
onto the automorphisms of the residue field extensions (layerfinite.tex l.41–44).

## Main statements

* `exists_residueHom_of_isInvariant`: for a group acting through finitely many automorphisms,
  decomposition groups map onto `Aut(L̄/L)` for every field `L` over the residue field below.
* `mem_range_piTensorProduct_map_of_forall`: invariants of a tensor product of vector spaces.
* `res_ker_le_levelDeck_coverSubgroup`: the covers of a continuous geometrically abelian section
  are Galois over `X_{K̄}`.
* `exists_levelResidue_of_res_ker_le`: decomposition groups of the cover space.
-/

noncomputable section

namespace SectionConjecture.PartI

open scoped Pointwise

section Decomposition

variable {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]

/-- **Decomposition groups map onto the automorphisms of the residue fields.** Let `G` act on
`B` over `A` through finitely many automorphisms, with invariants `A`, let `L` be a field over
`A`, and let `Q` be a prime of `B` over the kernel `P` of `A → L`. Then `B ⧸ Q` embeds in `L̄`
over `A`, by a map `e` with kernel `Q`, and every automorphism `σ` of `L̄` over `L` is induced by
an element of `G`: `e ∘ g = σ ∘ e`.

This is the classical surjectivity of decomposition groups (Bourbaki, *Commutative Algebra*,
Ch. V §2 no. 2), for the finite group through which `G` acts. The proof uses Mathlib's
`Ideal.Quotient.exists_algEquiv_fixedPoint_quotient_under` (`σ` restricts to an automorphism of
the image of `B ⧸ Q` in the domain `L̄`) and `Ideal.Quotient.stabilizerHom_surjective` (the
stabilizer of `Q` maps onto `Aut((B ⧸ Q)/(A ⧸ P))`), so the residue field form
`IsFractionRing.stabilizerHom_surjective` and the normality of `κ(Q)` over `κ(P)` are not
needed. -/
theorem exists_residueHom_of_isInvariant [Algebra.IsInvariant A B G]
    (hG : (Set.range fun g : G ↦ (g • · : B → B)).Finite) {L : Type*} [Field L] [Algebra A L]
    (Q : Ideal B) [Q.IsPrime] (hQ : Q.comap (algebraMap A B) = RingHom.ker (algebraMap A L)) :
    ∃ e : B →+* AlgebraicClosure L,
      RingHom.ker e = Q ∧
      e.comp (algebraMap A B) = (algebraMap L (AlgebraicClosure L)).comp (algebraMap A L) ∧
      ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, ∃ g : G, ∀ x : B, e (g • x) = σ (e x) := by
  classical
  set P := RingHom.ker (algebraMap A L)
  have : P.IsPrime := RingHom.ker_isPrime _
  have : Q.LiesOver P := ⟨hQ.symm⟩
  -- The finite group of automorphisms of `B` through which `G` acts.
  let H := (MulSemiringAction.toAlgAut G A B).range
  have : Finite H := by
    have := hG.to_subtype
    refine Finite.of_injective (β := Set.range fun g : G ↦ (g • · : B → B))
      (fun h ↦ ⟨⇑(h : B ≃ₐ[A] B), ?_⟩) fun h₁ h₂ h ↦ ?_
    · obtain ⟨g, hg⟩ := h.2
      exact ⟨g, by rw [← hg]; rfl⟩
    · exact Subtype.ext (AlgEquiv.ext fun x ↦ congrFun (congrArg Subtype.val h) x)
  have : Algebra.IsInvariant A B H :=
    ⟨fun b hb ↦ Algebra.IsInvariant.isInvariant (G := G) b fun g ↦
      hb ⟨_, g, rfl⟩⟩
  have hint : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B H
  have : Algebra.IsIntegral (A ⧸ P) (B ⧸ Q) := .tower_top A
  let Ω := AlgebraicClosure L
  let : Algebra (A ⧸ P) L := (RingHom.kerLift (algebraMap A L)).toAlgebra
  have hP : Function.Injective (algebraMap (A ⧸ P) Ω) := by
    rw [IsScalarTower.algebraMap_eq (A ⧸ P) L Ω]
    exact (algebraMap L Ω).injective.comp (RingHom.kerLift_injective _)
  have : Module.IsTorsionFree (A ⧸ P) Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr hP
  let ι : (B ⧸ Q) →ₐ[A ⧸ P] Ω := IsAlgClosed.lift
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hker : (RingHom.ker ι.toRingHom).under (A ⧸ P) = ⊥ := by
      refine eq_bot_iff.mpr fun a ha ↦ ?_
      rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.commutes] at ha
      exact (Ideal.mem_bot).mpr (hP (ha.trans (map_zero _).symm))
    have := Ideal.eq_bot_of_under_eq_bot hker
    have hx' : x ∈ RingHom.ker ι.toRingHom := hx
    rwa [this, Ideal.mem_bot] at hx'
  refine ⟨ι.toRingHom.comp (Ideal.Quotient.mk Q), ?_, ?_, fun σ ↦ ?_⟩
  · ext x
    simp [RingHom.mem_ker, map_eq_zero_iff ι hι, Ideal.Quotient.eq_zero_iff_mem]
  · ext a
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A (A ⧸ P) (B ⧸ Q), ι.commutes,
      IsScalarTower.algebraMap_apply (A ⧸ P) L Ω]
    rfl
  · let : Algebra (B ⧸ Q) Ω := ι.toRingHom.toAlgebra
    have : IsScalarTower (A ⧸ P) (B ⧸ Q) Ω := .of_algebraMap_eq fun a ↦ (ι.commutes a).symm
    have : FaithfulSMul (B ⧸ Q) Ω := (faithfulSMul_iff_algebraMap_injective _ _).mpr hι
    obtain ⟨τ, hτ⟩ := Ideal.Quotient.exists_algEquiv_fixedPoint_quotient_under H P Q
      (σ.restrictScalars (A ⧸ P))
    obtain ⟨h, hh⟩ := Ideal.Quotient.stabilizerHom_surjective H P Q τ
    obtain ⟨g, hg⟩ := h.1.2
    refine ⟨g, fun x ↦ ?_⟩
    have hgx : g • x = h • x := by
      change (MulSemiringAction.toAlgAut G A B g) x = (h.1 : B ≃ₐ[A] B) x
      rw [hg]
    have := hτ (Ideal.Quotient.mk Q x)
    rw [← hh, Ideal.Quotient.stabilizerHom_apply] at this
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, hgx]
    exact this

end Decomposition

section Invariants

open TensorProduct

variable {k : Type*} [Field k]

/-- Let `P` be an endomorphism of a vector space `V` that fixes every vector fixed by a set `T`
of endomorphisms. Then `1 ⊗ P` fixes every tensor of `N ⊗ V` fixed by all `1 ⊗ t`, `t ∈ T`: write
the tensor in a basis of `N`. -/
theorem lTensor_apply_eq_self_of_forall {N V : Type*} [AddCommGroup N] [Module k N]
    [AddCommGroup V] [Module k V] (T : Set (V →ₗ[k] V)) (P : V →ₗ[k] V)
    (hP : ∀ v, (∀ t ∈ T, t v = v) → P v = v) (x : N ⊗[k] V)
    (hx : ∀ t ∈ T, t.lTensor N x = x) : P.lTensor N x = x := by
  classical
  let φ := TensorProduct.equivFinsuppOfBasisLeft (N := V) (Module.Basis.ofVectorSpace k N)
  have hnat (t : V →ₗ[k] V) (y : N ⊗[k] V) (i) : φ (t.lTensor N y) i = t (φ y i) := by
    induction y using TensorProduct.inductionOn with
    | tmul n v => simp [φ]
    | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
  refine φ.injective (Finsupp.ext fun i ↦ ?_)
  rw [hnat]
  exact hP _ fun t ht ↦ by rw [← hnat, hx t ht]

/-- `lTensor_apply_eq_self_of_forall` for the `j`-th factor of a tensor product of a family of
vector spaces. -/
theorem piTensorProduct_map_update_eq_self {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (j : ι) (T : Set (V j →ₗ[k] V j))
    (P : V j →ₗ[k] V j) (hP : ∀ v, (∀ t ∈ T, t v = v) → P v = v) (x : ⨂[k] i, V i)
    (hx : ∀ t ∈ T, PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) j t) x = x) :
    PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) j P) x = x := by
  let e := PiTensorProduct.equivPiTensorComplSingletonTensor k V j
  have hnat (u : V j →ₗ[k] V j) (y : ⨂[k] i, V i) :
      e (PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) j u) y) =
        u.lTensor _ (e y) := by
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      simp only [map_smul, PiTensorProduct.map_tprod, e,
        PiTensorProduct.equivPiTensorComplSingletonTensor_tprod, LinearMap.lTensor_tmul,
        Function.update_self]
      congr 3
      ext i
      rw [Function.update_of_ne i.2]
      rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  apply e.injective
  rw [hnat]
  exact lTensor_apply_eq_self_of_forall T P hP _ fun t ht ↦ by rw [← hnat, hx t ht]

/-- **Invariants of a tensor product of vector spaces.** Let `T i` be a set of endomorphisms of
`V i` containing the identity, whose common fixed vectors lie in the range of `f i : W i → V i`.
Then a tensor of `⨂ V i` fixed by every `⨂ t i` with `t i ∈ T i` lies in the range of `⨂ f i`:
project the factors onto the ranges of the `f i` one at a time. -/
theorem mem_range_piTensorProduct_map_of_forall {ι : Type*} [Finite ι] {V W : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Module k (W i)] (f : ∀ i, W i →ₗ[k] V i) (T : ∀ i, Set (V i →ₗ[k] V i))
    (hT₁ : ∀ i, LinearMap.id ∈ T i)
    (hT : ∀ i (v : V i), (∀ t ∈ T i, t v = v) → v ∈ LinearMap.range (f i))
    (x : ⨂[k] i, V i)
    (hx : ∀ t : ∀ i, V i →ₗ[k] V i, (∀ i, t i ∈ T i) → PiTensorProduct.map t x = x) :
    x ∈ LinearMap.range (PiTensorProduct.map f) := by
  classical
  have := Fintype.ofFinite ι
  -- A linear map `g i` with `f i ∘ g i` the identity on the range of `f i`.
  have hsec (i : ι) : ∃ g : V i →ₗ[k] W i, ∀ v ∈ LinearMap.range (f i), f i (g v) = v := by
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (f i).rangeRestrict
      (LinearMap.range_rangeRestrict (f i))
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range (f i)).subtype
      (Submodule.ker_subtype _)
    refine ⟨s ∘ₗ r, fun v hv ↦ ?_⟩
    have h₁ : r v = ⟨v, hv⟩ := LinearMap.congr_fun hr ⟨v, hv⟩
    have h₂ := LinearMap.congr_fun hs ⟨v, hv⟩
    rw [LinearMap.comp_apply, h₁]
    exact congrArg Subtype.val h₂
  choose g hg using hsec
  let P (S : Finset ι) (i : ι) : V i →ₗ[k] V i := if i ∈ S then f i ∘ₗ g i else LinearMap.id
  have key (S : Finset ι) : PiTensorProduct.map (P S) x = x := by
    induction S using Finset.induction_on with
    | empty => simp [P, PiTensorProduct.map_id]
    | insert j S hj ih =>
      have hPj : P (insert j S) = fun i ↦
          Function.update (fun _ ↦ LinearMap.id) j (f j ∘ₗ g j) i ∘ₗ P S i := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp [P, hj]
        · simp [P, hij]
      rw [hPj, PiTensorProduct.map_comp, LinearMap.comp_apply, ih]
      refine piTensorProduct_map_update_eq_self j (T j) _ (fun v hv ↦ hg j v (hT j v hv)) x
        fun t ht ↦ hx _ fun i ↦ ?_
      by_cases hij : i = j
      · subst hij
        simpa using ht
      · simpa [Function.update_of_ne hij] using hT₁ i
  have hx' := key Finset.univ
  simp only [P, Finset.mem_univ, ite_true] at hx'
  rw [← hx', PiTensorProduct.map_comp, LinearMap.comp_apply]
  exact LinearMap.mem_range_self _ _

end Invariants

section Cover

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  {E : IntermediateField ℚ K}

open IntermediateField Standard.GeometricTower

/-- An element of a chart of the cover that is fixed by `Δ = Gal(Ω/K̄ F)` lies in the chart of
the curve: it lies in `K̄ F` and is integral over the chart, which is integrally closed. -/
theorem mem_geomChart_of_forall_res_ker (hF : IsCurveFunctionField K F) {U : Subgroup (Pi1 K F)}
    {b : Bool} {a : Ω F} (ha : a ∈ levelChart K F U b) (hfix : ∀ g ∈ (res K F).ker, g a = a) :
    a ∈ geomChart K F b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hbase : a ∈ base K F := (mem_fixedField_iff _ _).mpr fun g hg ↦ hfix g hg
  have hgeom : a ∈ geomField K F := by
    rw [base_eq_adjoin] at hbase
    have hk : (Kbar K F : Set (Ω F)) = ((Kbar K F).toSubfield : Set (Ω F)) := rfl
    have h := (adjoin_toSubfield F (Kbar K F : Set (Ω F))).symm ▸ (show a ∈
      (adjoin F (Kbar K F : Set (Ω F))).toSubfield from hbase)
    rw [Set.union_comm, hk, ← RingHom.coe_fieldRange, Subfield.closure_union,
      Subfield.closure_eq, Subfield.closure_eq] at h
    exact h
  let A := geomChart K F b
  let G := geomField K F
  let : Algebra A G := geomChartAlgebra K F b
  have : IsFractionRing A G := geomChart_isFractionRing hF b
  have : IsDedekindDomain A := geomChart_isDedekindDomain hF b
  let v : G →ₐ[A] Ω F := { G.subtype with commutes' := fun _ ↦ rfl }
  have hint : IsIntegral A (⟨a, hgeom⟩ : G) :=
    (isIntegral_algHom_iff v Subtype.val_injective).mp ha.1
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hya : (y : Ω F) = a := congrArg Subtype.val hy
  exact hya ▸ y.2

/-- **The covers of a geometrically abelian section are Galois over `X_{K̄}`** (splitglobal.tex
l.11: the geometric deck group of `C_n` is `Δ/Δ_n`). For a continuous geometrically abelian
section `f`, the geometric function field `levelGeom U = K̄ · F_n` of the cover at level `n` is
the fixed field of the preimage `N` of `Δ_n` in `Gal(Ω/F)` (`coverSubgroup_inf_ker`), and `N` is
normal. So every element of `Δ` fixes `K̄` and maps `levelGeom U` onto itself. -/
theorem res_ker_le_levelDeck_coverSubgroup (hF : IsCurveFunctionField K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) :
    (res K F).ker ≤ levelDeck K F (coverSubgroup f p n) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set U := coverSubgroup f p n
  let π := QuotientGroup.mk' (inertiaKernel K F)
  let N : Subgroup Gal(Ω F / F) := (abelianLevel K F p n).comap π
  have hN : N.Normal := Subgroup.Normal.comap inferInstance π
  have hNU : (res K F).ker ⊓ U.comap π = N := by
    ext σ
    rw [Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_comap,
      ← coverSubgroup_inf_ker f hres p n hab, Subgroup.mem_inf, MonoidHom.mem_ker,
      MonoidHom.mem_ker, and_comm]
    rfl
  have hUcl : IsClosed ((U.comap π : Subgroup Gal(Ω F / F)) : Set Gal(Ω F / F)) :=
    (Subgroup.isClosed_of_isOpen _ (isOpen_coverSubgroup hF f hcont hres p n hab)).preimage
      QuotientGroup.continuous_mk
  -- The geometric function field of the cover is the fixed field of `N`.
  have hfix : (fixedField N : Set (Ω F)) = levelGeom K F U := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · have hF' (x : Ω F) (hx : x ∈ levelFixedField K F U) : x ∈ levelGeom K F U :=
        Algebra.subset_adjoin hx
      let T : Subalgebra F (Ω F) :=
        { carrier := levelGeom K F U
          mul_mem' := (levelGeom K F U).mul_mem
          add_mem' := (levelGeom K F U).add_mem
          algebraMap_mem' := fun x ↦ hF' _ ((levelFixedField K F U).algebraMap_mem x) }
      have hT (x : Ω F) : x ∈ subalgebraEquivIntermediateField T ↔ x ∈ levelGeom K F U :=
        mem_subalgebraEquivIntermediateField
      have hM : (base K F ⊔ levelFixedField K F U).fixingSubgroup = N := by
        rw [fixingSubgroup_sup, fixing_base, ← hNU, levelFixedField,
          InfiniteGalois.fixingSubgroup_fixedField ⟨_, hUcl⟩]
      have hle : base K F ⊔ levelFixedField K F U ≤ subalgebraEquivIntermediateField T := by
        refine sup_le ?_ fun x hx ↦ (hT x).mpr (hF' x hx)
        rw [base_eq_adjoin, adjoin_le_iff]
        intro x hx
        exact (hT x).mpr ((levelGeom K F U).algebraMap_mem (⟨x, hx⟩ : Kbar K F))
      intro x hx
      rw [SetLike.mem_coe, ← hM, InfiniteGalois.fixedField_fixingSubgroup] at hx
      exact (hT x).mp (hle hx)
    · rw [SetLike.mem_coe, mem_fixedField_iff]
      intro σ hσ
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact (mem_fixedField_iff _ _).mp hx σ (Subgroup.mem_comap.mpr
          (abelianLevel_le_coverSubgroup f p n (Subgroup.mem_comap.mp hσ)))
      | algebraMap c =>
        have h1 : res K F σ = 1 := abelianLevel_le_ker p n (Subgroup.mem_comap.mp hσ)
        have := res_apply_coe K F σ c
        rw [h1] at this
        exact this.symm
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  -- `N` is normal, so its fixed field is stable under `Gal(Ω/F)`.
  have hstab (σ : Gal(Ω F / F)) (x : Ω F) (hx : x ∈ fixedField N) : σ x ∈ fixedField N := by
    rw [mem_fixedField_iff] at hx ⊢
    intro τ hτ
    have := hx (σ⁻¹ * τ * σ) (by simpa using hN.conj_mem τ hτ σ⁻¹)
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at this
    calc τ (σ x) = σ (σ⁻¹ (τ (σ x))) := (AlgEquiv.apply_symm_apply σ _).symm
      _ = σ x := by rw [this]
  intro g hg
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · have := res_apply_coe K F g ⟨a, ha⟩
    rw [show res K F g = 1 from hg] at this
    exact this.symm
  · rw [← hfix]
    ext x
    refine ⟨?_, fun hx ↦ ⟨g⁻¹ x, hstab g⁻¹ x hx, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact hstab g y hy
    · rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

omit [NumberField K] in
/-- The cover subgroup of a section depends on the section only modulo `Δ_n`. -/
theorem coverSubgroup_congr {f f' : GK K F → Pi1 K F} {p n : ℕ}
    (h : ∀ g, f' g * (f g)⁻¹ ∈ abelianLevel K F p n) :
    coverSubgroup f p n = coverSubgroup f' p n := by
  have key (f f' : GK K F → Pi1 K F) (h : ∀ g, f' g * (f g)⁻¹ ∈ abelianLevel K F p n) :
      coverSubgroup f' p n ≤ coverSubgroup f p n := by
    refine sup_le ((Subgroup.closure_le _).mpr ?_) (abelianLevel_le_coverSubgroup f p n)
    rintro _ ⟨g, rfl⟩
    have := (coverSubgroup f p n).mul_mem (abelianLevel_le_coverSubgroup f p n (h g))
      (mem_coverSubgroup f p n g)
    rwa [inv_mul_cancel_right] at this
  refine le_antisymm (key f' f fun g ↦ ?_) (key f f' h)
  simpa using (abelianLevel K F p n).inv_mem (h g)

section Deck

variable {U : Subgroup (Pi1 K F)}

/-- The identity acts on each chart as the identity. -/
theorem levelDeckRing_one (b : Bool) (ι : Coord K F E) :
    levelDeckRing (1 : levelDeck K F U) b ι = AlgHom.id _ _ :=
  AlgHom.ext fun _ ↦ rfl

/-- The action of deck transformations on each chart is multiplicative. -/
theorem levelDeckRing_mul (g h : levelDeck K F U) (b : Bool) (ι : Coord K F E) :
    levelDeckRing (g * h) b ι = (levelDeckRing g b ι).comp (levelDeckRing h b ι) :=
  AlgHom.ext fun _ ↦ rfl

/-- `levelDeckMap s g` is the tensor product of the actions on the charts. -/
theorem toLinearMap_levelDeckMap (s : Coord K F E → Bool) (g : Coord K F E → levelDeck K F U) :
    (levelDeckMap s g).toLinearMap =
      PiTensorProduct.map fun ι ↦ (levelDeckRing (g ι) (s ι) ι).toLinearMap :=
  rfl

/-- `levelChartMap U s` is the tensor product of the inclusions of the charts. -/
theorem toLinearMap_levelChartMap (s : Coord K F E → Bool) :
    (levelChartMap U s).toLinearMap =
      PiTensorProduct.map fun ι ↦ (conjRingToLevelRing U (s ι) ι).toLinearMap :=
  rfl

/-- The identity family acts as the identity. -/
theorem levelDeckMap_one (s : Coord K F E → Bool) :
    levelDeckMap s (1 : Coord K F E → levelDeck K F U) = AlgHom.id _ _ := by
  apply AlgHom.toLinearMap_injective
  rw [toLinearMap_levelDeckMap]
  simp only [Pi.one_apply, levelDeckRing_one, AlgHom.toLinearMap_id, PiTensorProduct.map_id]

/-- The action of families of deck transformations is multiplicative. -/
theorem levelDeckMap_mul (s : Coord K F E → Bool) (g h : Coord K F E → levelDeck K F U) :
    levelDeckMap s (g * h) = (levelDeckMap s g).comp (levelDeckMap s h) := by
  apply AlgHom.toLinearMap_injective
  rw [AlgHom.comp_toLinearMap, toLinearMap_levelDeckMap, toLinearMap_levelDeckMap,
    toLinearMap_levelDeckMap, ← PiTensorProduct.map_comp]
  simp only [Pi.mul_apply, levelDeckRing_mul, AlgHom.comp_toLinearMap]

/-- Deck transformations fix the chart of the curve. -/
theorem levelDeckMap_levelChartMap (s : Coord K F E → Bool) (g : Coord K F E → levelDeck K F U)
    (a : ChartRing K F E s) : levelDeckMap s g (levelChartMap U s a) = levelChartMap U s a := by
  have : (levelDeckMap s g).toLinearMap ∘ₗ (levelChartMap U s).toLinearMap =
      (levelChartMap U s).toLinearMap := by
    rw [toLinearMap_levelDeckMap, toLinearMap_levelChartMap, ← PiTensorProduct.map_comp]
    congr 1
    funext ι
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    exact levelDeck_apply_of_mem_geomChart (g ι).2 (show geomChart K F (s ι) from x).2
  exact LinearMap.congr_fun this a

/-- Families of deck transformations act on the coordinate ring of the cover space. -/
abbrev levelDeckAction (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) :
    MulSemiringAction (Coord K F E → levelDeck K F U) (LevelChartRing K F E U s) where
  smul g x := levelDeckMap s g x
  one_smul x := by
    change levelDeckMap s 1 x = x
    rw [levelDeckMap_one]
    rfl
  mul_smul g h x := by
    change levelDeckMap s (g * h) x = levelDeckMap s g (levelDeckMap s h x)
    rw [levelDeckMap_mul]
    rfl
  smul_zero g := map_zero (levelDeckMap s g)
  smul_add g := map_add (levelDeckMap s g)
  smul_one g := map_one (levelDeckMap s g)
  smul_mul g := map_mul (levelDeckMap s g)

/-- For `U` open, a deck transformation acts on a chart of the cover through one of finitely
many maps: it is determined by its restriction to the finite extension `levelFixedField U` of
`F`, as it fixes `K̄`. -/
theorem finite_range_levelDeckRing (hU : IsOpen (U : Set (Pi1 K F))) (b : Bool)
    (ι : Coord K F E) : (Set.range fun h : levelDeck K F U ↦ levelDeckRing h b ι).Finite := by
  have : FiniteDimensional F (levelFixedField K F U) := finiteDimensional_levelFixedField hU
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let r (h : levelDeck K F U) : levelFixedField K F U →ₐ[F] Ω F :=
    (h.1 : Ω F →ₐ[F] Ω F).comp (levelFixedField K F U).val
  have hr (h₁ h₂ : levelDeck K F U) (h : r h₁ = r h₂) :
      levelDeckRing h₁ b ι = levelDeckRing h₂ b ι := by
    refine AlgHom.ext fun x ↦ Subtype.ext ?_
    let x' : levelChart K F U b := x
    change h₁.1 (x' : Ω F) = h₂.1 (x' : Ω F)
    have hx : (x' : Ω F) ∈ levelGeom K F U := x'.2.2
    generalize (x' : Ω F) = z at hx ⊢
    induction hx using Algebra.adjoin_induction with
    | mem z hz => exact DFunLike.congr_fun h ⟨z, hz⟩
    | algebraMap c => exact (h₁.2.1 _ c.2).trans (h₂.2.1 _ c.2).symm
    | add z w _ _ hz hw => rw [map_add, map_add, hz, hw]
    | mul z w _ _ hz hw => rw [map_mul, map_mul, hz, hw]
  refine (Set.finite_range fun c : Set.range r ↦ levelDeckRing c.2.choose b ι).subset ?_
  rintro _ ⟨h, rfl⟩
  exact ⟨⟨r h, h, rfl⟩, hr _ _ (Set.mem_range.mp ⟨h, rfl⟩ : ∃ h', r h' = r h).choose_spec⟩

/-- **Decomposition groups of the cover space** (layerfinite.tex l.41–44), for an open `U` whose
deck transformations include `Δ = Gal(Ω/K̄ F)`. Let `y` be a point over the locus `η` of the chart,
and `L` a field over the chart with kernel `η`, such as `κ(η)`. There is a map `e` from the
coordinate ring of the cover to `L̄` with kernel `y` that extends `L ⊆ L̄` on the chart, and every
`σ ∈ Aut(L̄/L)` is induced on `e` by a family `g` of deck transformations.

The families of deck transformations act on the coordinate ring of the cover through finitely
many automorphisms (`finite_range_levelDeckRing`). Their invariants are the chart: an invariant
of the tensor product over `K̄` lies in the tensor product of the invariants of the factors
(`mem_range_piTensorProduct_map_of_forall`), and an element of a chart of the cover fixed by
`Δ` lies in the chart of the curve (`mem_geomChart_of_forall_res_ker`). Then
`exists_residueHom_of_isInvariant` applies. -/
theorem exists_levelResidue_of_res_ker_le (hF : IsCurveFunctionField K F)
    (hU : IsOpen (U : Set (Pi1 K F))) (hdeck : (res K F).ker ≤ levelDeck K F U)
    {s : Coord K F E → Bool} {η : PrimeSpectrum (ChartRing K F E s)}
    (y : LevelSpace K F E U s) (hy : PrimeSpectrum.comap (levelChartMap U s) y = η)
    {L : Type*} [Field L] [Algebra (ChartRing K F E s) L]
    (hL : RingHom.ker (algebraMap (ChartRing K F E s) L) = η.asIdeal) :
    ∃ e : LevelChartRing K F E U s →+* AlgebraicClosure L,
      RingHom.ker e = y.asIdeal ∧
      e.comp (levelChartMap U s).toRingHom =
        (algebraMap L (AlgebraicClosure L)).comp (algebraMap (ChartRing K F E s) L) ∧
      ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L,
        ∃ g : Coord K F E → levelDeck K F U,
          e.comp (levelDeckMap s g).toRingHom = (σ : _ →+* _).comp e := by
  classical
  let : Algebra (ChartRing K F E s) (LevelChartRing K F E U s) :=
    (levelChartMap U s).toRingHom.toAlgebra
  let := levelDeckAction U s
  have : SMulCommClass (Coord K F E → levelDeck K F U) (ChartRing K F E s)
      (LevelChartRing K F E U s) := ⟨fun g a x ↦ by
    change levelDeckMap s g (levelChartMap U s a * x) = levelChartMap U s a * levelDeckMap s g x
    rw [map_mul, levelDeckMap_levelChartMap]⟩
  have : Algebra.IsInvariant (ChartRing K F E s) (LevelChartRing K F E U s)
      (Coord K F E → levelDeck K F U) := by
    refine ⟨fun x hx ↦ ?_⟩
    have hT (ι : Coord K F E) (v : LevelRing K F E U (s ι) ι)
        (hv : ∀ t ∈ Set.range fun h : levelDeck K F U ↦ (levelDeckRing h (s ι) ι).toLinearMap,
          t v = v) : v ∈ LinearMap.range (conjRingToLevelRing U (s ι) ι).toLinearMap := by
      let v' : levelChart K F U (s ι) := v
      have hv' : (v' : Ω F) ∈ geomChart K F (s ι) :=
        mem_geomChart_of_forall_res_ker hF v'.2 fun g hg ↦
          congrArg Subtype.val (hv _ ⟨⟨g, hdeck hg⟩, rfl⟩)
      exact ⟨(⟨v', hv'⟩ : geomChart K F (s ι)), rfl⟩
    obtain ⟨a, ha⟩ := mem_range_piTensorProduct_map_of_forall
      (fun ι ↦ (conjRingToLevelRing U (s ι) ι).toLinearMap)
      (fun ι ↦ Set.range fun h : levelDeck K F U ↦ (levelDeckRing h (s ι) ι).toLinearMap)
      (fun ι ↦ ⟨1, by simp only [levelDeckRing_one, AlgHom.toLinearMap_id]⟩) hT x fun t ht ↦ by
        choose h hh using ht
        have : PiTensorProduct.map t = (levelDeckMap s h).toLinearMap := by
          rw [toLinearMap_levelDeckMap]
          exact congrArg PiTensorProduct.map (funext fun ι ↦ (hh ι).symm)
        rw [this]
        exact hx h
    exact ⟨a, ha⟩
  have hfin : (Set.range fun g : Coord K F E → levelDeck K F U ↦
      (g • · : LevelChartRing K F E U s → LevelChartRing K F E U s)).Finite := by
    refine ((Set.Finite.pi fun ι ↦ finite_range_levelDeckRing hU (s ι) ι).image
      fun φ ↦ ⇑(PiTensorProduct.map fun ι ↦ (φ ι).toLinearMap)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨fun ι ↦ levelDeckRing (g ι) (s ι) ι, fun ι _ ↦ ⟨g ι, rfl⟩, rfl⟩
  obtain ⟨e, hker, hcomp, hσ⟩ := exists_residueHom_of_isInvariant hfin (L := L) y.asIdeal
    (by rw [hL, ← hy]; rfl)
  refine ⟨e, hker, hcomp, fun σ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hσ σ
  exact ⟨g, RingHom.ext hg⟩

end Deck

end Cover

end SectionConjecture.PartI
