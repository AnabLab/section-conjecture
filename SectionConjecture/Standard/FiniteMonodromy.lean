import Mathlib

/-!
# Finite generation from bounds on monodromy in finite quotients

Choose generators simultaneously by compactness, then apply Schreier's lemma
to pass to an open subgroup and take its image in a quotient.
-/

namespace SectionConjecture.Standard

variable {T M : Type} [Field T] [Field M] [Algebra T M] [IsGalois T M]

local notation "G" => Gal(M / T)

/-- Generators of the image of `D` in the Galois group of a finite normal subextension
lift to generators of `D` modulo the associated open normal subgroup. -/
theorem generators_mod_of_galois (D N : Subgroup G) (n : ℕ)
    (h : ∀ (E : IntermediateField T M) [FiniteDimensional T E] [IsGalois T E],
      N ≤ E.fixingSubgroup → ∃ s : Fin n → Gal(E / T),
        Subgroup.closure (Set.range s) = D.map (AlgEquiv.restrictNormalHom E)) :
    ∀ U : OpenNormalSubgroup G, N ≤ U.toSubgroup → ∃ s : Fin n → D,
      D ≤ Subgroup.closure (Set.range fun i ↦ (s i : G)) ⊔ U.toSubgroup := by
  intro U hU
  let E := IntermediateField.fixedField U.toSubgroup
  have hfix : E.fixingSubgroup = U.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩
  have : FiniteDimensional T E :=
    (InfiniteGalois.isOpen_iff_finite E).mp (by rw [hfix]; exact U.toOpenSubgroup.isOpen)
  have : IsGalois T E :=
    (InfiniteGalois.normal_iff_isGalois E).mp (by rw [hfix]; infer_instance)
  let ρ : G →* Gal(E / T) := AlgEquiv.restrictNormalHom E
  obtain ⟨t, ht⟩ := h E (by rwa [hfix])
  have hlift (i : Fin n) : ∃ a : D, ρ a = t i := by
    have hi : t i ∈ D.map ρ := by
      change t i ∈ D.map (AlgEquiv.restrictNormalHom E)
      rw [← ht]
      exact Subgroup.subset_closure (Set.mem_range_self i)
    obtain ⟨a, ha, heq⟩ := hi
    exact ⟨⟨a, ha⟩, heq⟩
  choose s hs using hlift
  refine ⟨s, ?_⟩
  let H := Subgroup.closure (Set.range fun i ↦ (s i : G))
  have hmap : H.map ρ = D.map ρ := by
    change (Subgroup.closure (Set.range fun i ↦ (s i : G))).map ρ = _
    rw [MonoidHom.map_closure, ← Set.range_comp']
    rw [show (fun i ↦ ρ (s i : G)) = t from funext hs]
    exact ht
  have hk : ρ.ker = U.toSubgroup := E.restrictNormalHom_ker.trans hfix
  change D ≤ H ⊔ U.toSubgroup
  rw [← hk, ← Subgroup.comap_map_eq, hmap]
  exact Subgroup.le_comap_map _ _

end SectionConjecture.Standard

open scoped Topology
namespace SectionConjecture.Standard

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
private theorem isClosed_generates_mod (D : Subgroup G) (U : OpenNormalSubgroup G) (n : ℕ) :
    IsClosed {s : Fin n → D | D ≤ Subgroup.closure (Set.range fun i ↦ (s i : G)) ⊔
      U.toSubgroup} := by
  let q := QuotientGroup.mk' U.toSubgroup
  have hd : DiscreteTopology (G ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology_iff.mpr U.isOpen'
  let r : (Fin n → D) → Fin n → G ⧸ U.toSubgroup := fun s i ↦ q (s i)
  have hc : Continuous r := continuous_pi fun i ↦
    continuous_quotient_mk'.comp (continuous_subtype_val.comp (continuous_apply i))
  have he : {s : Fin n → D | D ≤ Subgroup.closure (Set.range fun i ↦ (s i : G)) ⊔
      U.toSubgroup} = r ⁻¹' {v | D.map q ≤ Subgroup.closure (Set.range v)} := by
    ext s
    change _ ↔ D.map q ≤ Subgroup.closure (Set.range (r s))
    rw [show Set.range (r s) = q '' Set.range (fun i ↦ (s i : G)) from
      Set.range_comp q _, ← MonoidHom.map_closure,
      Subgroup.map_le_iff_le_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    rfl
  rw [he]
  exact (isClosed_discrete _).preimage hc

/-- Uniformly bounded generating sets of the images in finite quotients can be
chosen simultaneously. This gives topological generators modulo a prescribed
normal subgroup. -/
theorem exists_generators_mod_of_finite_images (D N : Subgroup G) [N.Normal]
    (hD : IsClosed (D : Set G)) (hN : N ≤ D) (n : ℕ)
    (h : ∀ U : OpenNormalSubgroup G, N ≤ U.toSubgroup →
      ∃ s : Fin n → D, D ≤ Subgroup.closure (Set.range fun i ↦ (s i : G)) ⊔ U.toSubgroup) :
    ∃ S : Set G, S.Finite ∧ (Subgroup.closure S ⊔ N).topologicalClosure = D := by
  let I := {U : OpenNormalSubgroup G // N ≤ U.toSubgroup}
  let C (U : I) := {s : Fin n → D | D ≤ Subgroup.closure (Set.range fun i ↦ (s i : G)) ⊔
    U.val.toSubgroup}
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  have hc (U : I) : IsClosed (C U) := isClosed_generates_mod D U.val n
  have ht : Nonempty I := ⟨⟨{ toSubgroup := ⊤, isOpen' := isOpen_univ }, le_top⟩⟩
  have hdir : Directed (· ⊇ ·) C := by
    intro U V
    refine ⟨⟨U.val ⊓ V.val, le_inf U.property V.property⟩, ?_, ?_⟩
    · intro s hs
      change D ≤ Subgroup.closure (Set.range fun i ↦ (s i : G)) ⊔ U.val.toSubgroup
      change D ≤ Subgroup.closure (Set.range fun i ↦ (s i : G)) ⊔ (U.val.toSubgroup ⊓ V.val.toSubgroup) at hs
      exact hs.trans (sup_le_sup_left inf_le_left _)
    · intro s hs
      change D ≤ Subgroup.closure (Set.range fun i ↦ (s i : G)) ⊔ V.val.toSubgroup
      change D ≤ Subgroup.closure (Set.range fun i ↦ (s i : G)) ⊔ (U.val.toSubgroup ⊓ V.val.toSubgroup) at hs
      exact hs.trans (sup_le_sup_left inf_le_right _)
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hdir (fun U ↦ h U.val U.property) (fun U ↦ (hc U).isCompact) hc
  let S := Set.range fun i ↦ (s i : G)
  refine ⟨S, Set.finite_range _, le_antisymm ?_ ?_⟩
  · apply Subgroup.topologicalClosure_minimal _ _ hD
    exact sup_le ((Subgroup.closure_le _).mpr (Set.range_subset_iff.mpr fun i ↦ (s i).property)) hN
  intro x hx
  change x ∈ closure (↑(Subgroup.closure S ⊔ N) : Set G)
  rw [mem_closure_iff]
  intro V hV hxV
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hV.preimage (continuous_const.mul continuous_id : Continuous fun g : G ↦ x * g))
    (show x * 1 ∈ V by simpa)
  let W : OpenNormalSubgroup G := {
    toSubgroup := N ⊔ U.toSubgroup
    isOpen' := Subgroup.isOpen_mono le_sup_right U.isOpen' }
  have hx' : x ∈ Subgroup.closure S ⊔ (N ⊔ U.toSubgroup) :=
    Set.mem_iInter.mp hs (⟨W, le_sup_left⟩ : I) hx
  rw [← sup_assoc] at hx'
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
  exact ⟨y, by simpa using (show y * z * z⁻¹ ∈ V from hU (U.inv_mem hz)), hy⟩

end SectionConjecture.Standard

namespace SectionConjecture.Standard

variable {A G B : Type*}
  [Group A] [Group G] [Group B]

/-- Pulling a finitely generated subgroup back through an embedding with finite-index
image gives a finitely generated subgroup, by Schreier's lemma. -/
private theorem fg_comap_of_finiteIndex {f : A →* G} (hfi : Function.Injective f)
    [f.range.FiniteIndex] (C : Subgroup G) (hC : C.FG) :
    (C.comap f).FG := by
  let : Group.FG C := (Group.fg_iff_subgroup_fg C).2 hC
  let H := f.range.subgroupOf C
  have hH : (H.map C.subtype) = (C.comap f).map f := by
    rw [Subgroup.subgroupOf_map_subtype, Subgroup.map_comap_eq]
  let e : H ≃* (C.comap f) :=
    ((H.equivMapOfInjective C.subtype C.subtype_injective).trans
      (MulEquiv.subgroupCongr hH)).trans ((C.comap f).equivMapOfInjective f hfi).symm
  exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective (f := e.toMonoidHom) e.surjective)

variable [TopologicalSpace A] [TopologicalSpace G] [TopologicalSpace B]
  [IsTopologicalGroup A] [IsTopologicalGroup G] [IsTopologicalGroup B]

/-- A finite generating set modulo a normal subgroup gives a finite topological generating
set in the image of an open subgroup, provided the target kills that normal subgroup.
Schreier's lemma is applied to the intersection of the algebraically generated subgroup
with the open range. -/
theorem exists_finite_topologicalGenerators_map_comap
    [CompactSpace G] [CompactSpace A] [T2Space G] [T2Space B]
    (f : A →* G) (hf : Continuous f) (hfi : Function.Injective f)
    (hopen : IsOpen (f.range : Set G)) (b : A →* B) (hb : Continuous b)
    (D N : Subgroup G) [N.Normal] (hN : N ≤ f.range)
    (hkill : ∀ x : A, f x ∈ N → b x = 1)
    (hgen : ∃ S : Set G, S.Finite ∧ (Subgroup.closure S ⊔ N).topologicalClosure = D) :
    ∃ U : Set B, U.Finite ∧ (Subgroup.closure U).topologicalClosure = (D.comap f).map b := by
  obtain ⟨S, hS, hD⟩ := hgen
  let C := Subgroup.closure S
  let : Finite (G ⧸ f.range) := f.range.quotient_finite_of_isOpen hopen
  let : f.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hCfg : C.FG := (Subgroup.fg_iff C).2 ⟨S, rfl, hS⟩
  have hfg := fg_comap_of_finiteIndex hfi C hCfg
  obtain ⟨V, hV, hVfin⟩ := (Subgroup.fg_iff _).1 hfg
  have himg : ((C ⊔ N).comap f).map b = (C.comap f).map b := by
    refine le_antisymm ?_ (Subgroup.map_mono (Subgroup.comap_mono le_sup_left))
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, z, hz, he⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show f x ∈ C ⊔ N from hx)
    obtain ⟨w, rfl⟩ := hN hz
    have hpre : f (x * w⁻¹) = y := by rw [map_mul, map_inv, ← he, mul_inv_cancel_right]
    refine ⟨x * w⁻¹, show f (x * w⁻¹) ∈ C from hpre.symm ▸ hy, ?_⟩
    rw [map_mul, map_inv, hkill w hz, inv_one, mul_one]
  have hfopen : IsOpenMap f :=
    (hf.isClosedEmbedding hfi).isEmbedding.isInducing.isOpenMap hopen
  have hclose : ((C ⊔ N).comap f).topologicalClosure = D.comap f := by
    apply SetLike.ext'
    change closure (f ⁻¹' (↑(C ⊔ N) : Set G)) = f ⁻¹' (D : Set G)
    rw [← hD]
    exact (hfopen.preimage_closure_eq_closure_preimage hf _).symm
  have hmapClosure :
      (((C ⊔ N).comap f).map b).topologicalClosure =
        (((C ⊔ N).comap f).topologicalClosure).map b :=
    SetLike.ext' (hb.isClosedMap.closure_image_eq_of_continuous hb _)
  refine ⟨b '' V, hVfin.image _, ?_⟩
  rw [← MonoidHom.map_closure, hV, ← himg, hmapClosure, hclose]

end SectionConjecture.Standard
