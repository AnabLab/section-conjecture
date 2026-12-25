import SectionConjecture.Curves.Pi1
import SectionConjecture.Standard.LocalDivisionAlgebraSplitting
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# Sylow subgroups in the image of a Brauer-detecting subgroup

Let `k` be a finite extension of `ℚ_p`, `D` a central division `k`-algebra of prime degree
`ℓ`, and `H` a closed subgroup of `Gal(Ω/F)` such that `D ⊗_k E` is a domain, `E` the fixed
field of `H`. Then `Q = res(H)` is a closed subgroup of `G_k` of index prime to `ℓ`: for an
open normal subgroup `U`, the fixed field `λ` of `Q ⊔ U` is a finite extension of `k` inside
`E`, so `D ⊗_k λ` is a domain and `ℓ ∤ [λ : k] = [G_k : Q ⊔ U]`
(`not_isDomain_tensor_of_dvd_finrank`). A Sylow pro-`ℓ` subgroup of `Q` is then one of `G_k`,
by multiplicativity of indices in the finite quotients of `G_k`.
-/

open scoped TensorProduct

namespace SectionConjecture.Standard.SectionBrauerSylow

open TauCeti

variable {k F : Type} [Field k] [Field F] [Algebra k F]

variable (k F) in
/-- `res σ` acts on `k̄ ⊆ Ω` as `σ`. -/
theorem res_apply_coe (σ : Gal(Ω F / F)) (c : Kbar k F) : (res k F σ c : Ω F) = σ c :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars k) (Kbar k F) c

variable (k F) in
/-- Restriction `Gal(Ω/F) → G_k` is continuous for the Krull topologies. -/
theorem continuous_res : Continuous (res k F) := by
  refine continuous_of_continuousAt_one (res k F) (continuousAt_def.mpr fun N hN => ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨E, hE, hEN⟩ := hN
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := k) (M := E)
  let U : Set Gal(Ω F / F) := ⋂ i, MulAction.stabilizer Gal(Ω F / F) ((b i : Kbar k F) : Ω F)
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  refine Filter.mem_of_superset (hU.mem_nhds (Set.mem_iInter.mpr fun i => one_mem _)) ?_
  intro σ hσ
  apply hEN
  have hfix : ((res k F σ).toLinearMap ∘ₗ E.val.toLinearMap) = E.val.toLinearMap := by
    refine LinearMap.ext_on_range hb fun i => Subtype.ext ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgHom.toLinearMap_apply, IntermediateField.coe_val, res_apply_coe]
    exact Set.mem_iInter.mp hσ i
  exact (IntermediateField.mem_fixingSubgroup_iff E _).mpr fun x hx =>
    LinearMap.congr_fun hfix ⟨x, hx⟩

/-- If `D ⊗_k E` is a domain for the fixed field `E` of `H`, then every open subgroup `V` of
`G_k` containing `res(H)` has index prime to `ℓ`: its fixed field is a finite extension of `k`
of degree `[G_k : V]` that embeds into `E`. -/
theorem not_dvd_index_of_map_res_le (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (ℓ : ℕ) [Fact ℓ.Prime] (D : Type) [DivisionRing D]
    [Algebra k D] [Algebra.IsCentral k D] [FiniteDimensional k D]
    (hD : Module.finrank k D = ℓ ^ 2) (H : Subgroup Gal(Ω F / F))
    (hE : IsDomain (D ⊗[k] IntermediateField.fixedField H)) (V : Subgroup (GK k F))
    (hV : IsOpen (V : Set (GK k F))) (hHV : H.map (res k F) ≤ V) : ¬ ℓ ∣ V.index := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let L : IntermediateField k (Kbar k F) := IntermediateField.fixedField V
  have hLfix : L.fixingSubgroup = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨V, Subgroup.isClosed_of_isOpen V hV⟩
  have : FiniteDimensional k L := (InfiniteGalois.isOpen_iff_finite L).mp (hLfix ▸ hV)
  have hidx : Module.finrank k L = V.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hLfix]
  have hmem : ∀ x : L, ((x : Kbar k F) : Ω F) ∈ IntermediateField.fixedField H := by
    intro x τ
    have h : res k F τ (x : Kbar k F) = x := x.2 ⟨res k F τ, hHV (Subgroup.mem_map_of_mem _ τ.2)⟩
    have h' := congrArg Subtype.val h
    rw [res_apply_coe] at h'
    exact h'
  let φ : L →ₐ[k] IntermediateField.fixedField H :=
    { toFun := fun x => ⟨((x : Kbar k F) : Ω F), hmem x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k D) φ) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := D) φ.toLinearMap φ.injective
  have : IsDomain (D ⊗[k] L) :=
    hinj.isDomain (Algebra.TensorProduct.map (AlgHom.id k D) φ).toRingHom
  intro hℓ
  exact not_isDomain_tensor_of_dvd_finrank p k D ℓ (Fact.out : ℓ.Prime).one_lt hD L
    (hidx ▸ hℓ) this

/-- **Pop–Stix, proof of Theorem 25 (i).** If `D ⊗_k E` is a domain for the fixed field `E` of
a closed subgroup `H` of `Gal(Ω/F)`, then `res(H)` contains a Sylow pro-`ℓ` subgroup of
`G_k`. -/
theorem exists_isProPSylow_le_map_res (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (ℓ : ℕ) [Fact ℓ.Prime] (D : Type) [DivisionRing D]
    [Algebra k D] [Algebra.IsCentral k D] [FiniteDimensional k D]
    (hD : Module.finrank k D = ℓ ^ 2) (H : Subgroup Gal(Ω F / F))
    (hH : IsClosed (H : Set Gal(Ω F / F)))
    (hE : IsDomain (D ⊗[k] IntermediateField.fixedField H)) :
    ∃ P : Subgroup (GK k F), IsProPSylow ℓ P ∧ P ≤ H.map (res k F) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsGalois F (Ω F) := {}
  set Q := H.map (res k F) with hQ
  have hQk : IsCompact (Q : Set (GK k F)) := by
    rw [Subgroup.coe_map]
    exact hH.isCompact.image (continuous_res k F)
  have hQc : IsClosed (Q : Set (GK k F)) := hQk.isClosed
  have : CompactSpace Q := isCompact_iff_compactSpace.mp hQk
  obtain ⟨P₀, hP₀⟩ := exists_isProPSylow ℓ Q
  let P := P₀.map Q.subtype
  have hPk : IsCompact (P : Set (GK k F)) := by
    rw [Subgroup.coe_map]
    exact hP₀.isClosed.isCompact.image continuous_subtype_val
  refine ⟨P, isProPSylow_iff.mpr ⟨hPk.isClosed, ?_, fun U => ?_⟩, Subgroup.map_subtype_le P₀⟩
  · exact hP₀.isProP.of_surjective (Q.subtype.subgroupMap P₀)
      (by
        rw [continuous_induced_rng]
        exact (continuous_subtype_val.comp continuous_subtype_val :
          Continuous fun x : P₀ => ((x : Q) : GK k F)))
      (Q.subtype.subgroupMap_surjective P₀)
  · -- In `G_k ⧸ U`, the image of `P` has index `[G_k : Q ⊔ U] · [Q : P₀ ⊔ (Q ∩ U)]`.
    let π := QuotientGroup.mk' U.toSubgroup
    let ψ : Q →* GK k F ⧸ U.toSubgroup := π.comp Q.subtype
    let V := OpenNormalSubgroup.comap U Q.subtype continuous_subtype_val
    have hker : ψ.ker = V.toSubgroup := by
      ext x
      simp only [MonoidHom.mem_ker, ψ, π, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      rfl
    have hB : P.map π = P₀.map ψ := Subgroup.map_map _ _ _
    have hA : Q.map π = (⊤ : Subgroup Q).map ψ := by
      rw [← Subgroup.map_map, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have hrel : (P.map π).relIndex (Q.map π) =
        (P₀.map (QuotientGroup.mk' V.toSubgroup)).index := by
      rw [hB, hA, Subgroup.relIndex_map_map, hker, top_sup_eq, Subgroup.relIndex_top_right,
        Subgroup.index_map_mk'_eq_index_sup]
    rw [← Subgroup.relIndex_mul_index (Subgroup.map_mono (Subgroup.map_subtype_le P₀)), hrel]
    intro h
    rcases (Nat.Prime.dvd_mul Fact.out).mp h with h | h
    · exact hP₀.not_dvd_index V h
    · rw [Subgroup.index_map_mk'_eq_index_sup] at h
      exact not_dvd_index_of_map_res_le p ℓ D hD H hE _
        (Subgroup.isOpen_mono le_sup_right U.isOpen) le_sup_left h

end SectionConjecture.Standard.SectionBrauerSylow
