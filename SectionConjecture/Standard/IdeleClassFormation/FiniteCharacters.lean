import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Instances.ZMod
import SectionConjecture.PartI.HermiteMinkowski

/-!
# Characters of open subgroups of `G_S` with values in `ℤ/n`

Suppose a compact group `Γ` has only finitely many continuous homomorphisms to each finite discrete
group. Then so does each open subgroup `U` of `Γ`:

* each open subgroup of index `m` is the stabilizer of a point for the action of `Γ` on `m`
  points, so there are only finitely many open subgroups of index `≤ m`;
* a continuous homomorphism `U → H` factors through `U / ker`, and its kernel is open in `Γ`, of
  index at most `[Γ : U] · |H|`.

The Hermite–Minkowski theorem in `PartI/HermiteMinkowski.lean` gives this finiteness for
`Γ = G_S`. Consequently, for every open subgroup `U` of `G_S` and every `n ≥ 1`, the continuous
characters `U → ℤ/n` all vanish on one open normal subgroup `W` of `U`, and they separate the
points of `U / W` (`exists_openNormalSubgroup_characters_galS`). In Milne's proof of
*Arithmetic Duality Theorems*, Chapter I, Lemma 4.5, the fixed field of `W` is the maximal abelian
extension of exponent `n` of the fixed field of `U` inside `K_S`.
-/

namespace SectionConjecture.Standard

section General

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]

omit [CompactSpace Γ] in
/-- A homomorphism to a discrete group with open kernel is continuous. -/
theorem continuous_of_isOpen_ker {P : Type*} [Group P] [TopologicalSpace P] [DiscreteTopology P]
    (f : Γ →* P) (hf : IsOpen (f.ker : Set Γ)) : Continuous f := by
  refine continuous_discrete_rng.2 fun p ↦ ?_
  by_cases h : ∃ g, f g = p
  · obtain ⟨g, rfl⟩ := h
    have : f ⁻¹' {f g} = (g * ·) '' (f.ker : Set Γ) := by
      ext x
      refine ⟨fun hx ↦ ⟨g⁻¹ * x, ?_, by simp⟩, ?_⟩
      · change f (g⁻¹ * x) = 1
        rw [map_mul, map_inv, show f x = f g from hx, inv_mul_cancel]
      · rintro ⟨k, hk, rfl⟩
        change f (g * k) = f g
        rw [map_mul, show f k = 1 from hk, mul_one]
    rw [this]
    exact isOpenMap_mul_left g _ hf
  · simp only [not_exists] at h
    convert isOpen_empty
    ext x
    simpa using h x

/-- The normal core of an open subgroup of a compact group is open. -/
theorem isOpen_normalCore {N : Subgroup Γ} (hN : IsOpen (N : Set Γ)) :
    IsOpen (N.normalCore : Set Γ) := by
  have : Finite (Γ ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hc : IsClosed (N.normalCore : Set Γ) := by
    have : (N.normalCore : Set Γ) = ⋂ b : Γ, (fun a ↦ b * a * b⁻¹) ⁻¹' (N : Set Γ) := by
      ext a
      simp [Subgroup.normalCore, Set.mem_iInter]
    rw [this]
    exact isClosed_iInter fun b ↦ (N.isClosed_of_isOpen hN).preimage (by fun_prop)
  exact N.normalCore.isOpen_of_isClosed_of_finiteIndex hc

/-- The stabilizer description of an open subgroup of index `m`: the action of `Γ` on `Γ ⧸ N`,
transported to `Fin m`, and the point that `N` fixes. -/
noncomputable def permData (m : ℕ) (N : Subgroup Γ) :
    (Γ →* Equiv.Perm (Fin m)) × Option (Fin m) := by
  classical
  exact if h : Finite (Γ ⧸ N) ∧ Nat.card (Γ ⧸ N) = m then
    have := h.1
    let e : Γ ⧸ N ≃ Fin m := Finite.equivFinOfCardEq h.2
    (e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Γ (Γ ⧸ N)),
      some (e ((1 : Γ) : Γ ⧸ N)))
  else (1, none)

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- An open subgroup is the stabilizer in its permutation data. -/
theorem mem_iff_permData {m : ℕ} {N : Subgroup Γ} (h : Finite (Γ ⧸ N) ∧ Nat.card (Γ ⧸ N) = m)
    (g : Γ) :
    g ∈ N ↔ (permData m N).2.map ((permData m N).1 g) = (permData m N).2 := by
  classical
  rw [permData, dite_eq_left h]
  have := h.1
  simp only [Option.map_some, Option.some.injEq]
  change g ∈ N ↔ (Finite.equivFinOfCardEq h.2) ((MulAction.toPerm g)
    ((Finite.equivFinOfCardEq h.2).symm ((Finite.equivFinOfCardEq h.2) ((1 : Γ) : Γ ⧸ N)))) =
      (Finite.equivFinOfCardEq h.2) ((1 : Γ) : Γ ⧸ N)
  rw [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, MulAction.toPerm_apply,
    ← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]

/-- The permutation action on `Γ ⧸ N` has open kernel, the normal core of `N`. -/
theorem isOpen_ker_permData {m : ℕ} {N : Subgroup Γ} (hN : IsOpen (N : Set Γ))
    (h : Finite (Γ ⧸ N) ∧ Nat.card (Γ ⧸ N) = m) : IsOpen ((permData m N).1.ker : Set Γ) := by
  classical
  have hk : (permData m N).1.ker = N.normalCore := by
    rw [Subgroup.normalCore_eq_ker, permData, dite_eq_left h]
    ext g
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff]
  rw [hk]
  exact isOpen_normalCore hN

variable (hΓ : ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
  {φ : Γ →* H | Continuous φ}.Finite)

include hΓ in
/-- If `Γ` has finitely many continuous homomorphisms to every finite group, it has finitely many
open subgroups of index `m`. -/
theorem finite_setOf_isOpen_card_eq (m : ℕ) :
    {N : Subgroup Γ | IsOpen (N : Set Γ) ∧ Nat.card (Γ ⧸ N) = m}.Finite := by
  let _ : TopologicalSpace (Equiv.Perm (Fin m)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin m)) := ⟨rfl⟩
  refine Set.Finite.of_finite_image (f := permData m) ?_ ?_
  · refine ((hΓ (Equiv.Perm (Fin m))).prod (Set.finite_univ (α := Option (Fin m)))).subset ?_
    rintro _ ⟨N, ⟨hN, hm⟩, rfl⟩
    have h : Finite (Γ ⧸ N) ∧ Nat.card (Γ ⧸ N) = m := ⟨Subgroup.quotient_finite_of_isOpen N hN, hm⟩
    exact ⟨continuous_of_isOpen_ker _ (isOpen_ker_permData hN h), Set.mem_univ _⟩
  · rintro N₁ ⟨hN₁, hm₁⟩ N₂ ⟨hN₂, hm₂⟩ he
    have h₁ : Finite (Γ ⧸ N₁) ∧ Nat.card (Γ ⧸ N₁) = m :=
      ⟨Subgroup.quotient_finite_of_isOpen N₁ hN₁, hm₁⟩
    have h₂ : Finite (Γ ⧸ N₂) ∧ Nat.card (Γ ⧸ N₂) = m :=
      ⟨Subgroup.quotient_finite_of_isOpen N₂ hN₂, hm₂⟩
    ext g
    rw [mem_iff_permData h₁, mem_iff_permData h₂, he]

include hΓ in
/-- Finitely many open subgroups of index at most `k`. -/
theorem finite_setOf_isOpen_card_le (k : ℕ) :
    {N : Subgroup Γ | IsOpen (N : Set Γ) ∧ Nat.card (Γ ⧸ N) ≤ k}.Finite := by
  refine (Set.Finite.biUnion (Set.finite_le_nat k)
    fun m _ ↦ finite_setOf_isOpen_card_eq hΓ m).subset ?_
  rintro N ⟨hN, hk⟩
  exact Set.mem_biUnion (show Nat.card (Γ ⧸ N) ∈ {m | m ≤ k} from hk) ⟨hN, rfl⟩

include hΓ in
/-- **Finiteness passes to open subgroups.** If `Γ` has finitely many continuous homomorphisms to
every finite discrete group, so does each open subgroup `U` of `Γ`. -/
theorem finite_continuous_hom_of_isOpen (U : Subgroup Γ) (hU : IsOpen (U : Set Γ))
    (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H] :
    {φ : U →* H | Continuous φ}.Finite := by
  classical
  have : Finite (Γ ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  let k := U.index * Nat.card H
  let 𝒩 := {N : Subgroup Γ | IsOpen (N : Set Γ) ∧ Nat.card (Γ ⧸ N) ≤ k}
  have hfib : ∀ N ∈ 𝒩, {φ : U →* H | Continuous φ ∧ φ.ker.map U.subtype = N}.Finite := by
    intro N _
    by_cases hne : ∃ φ : U →* H, Continuous φ ∧ φ.ker.map U.subtype = N
    · obtain ⟨φ₀, hφ₀, rfl⟩ := hne
      have hopen : IsOpen (φ₀.ker : Set U) := by
        have : (φ₀.ker : Set U) = φ₀ ⁻¹' {1} := by ext; simp [MonoidHom.mem_ker]
        rw [this]
        exact (isOpen_discrete _).preimage hφ₀
      have : Finite (U ⧸ φ₀.ker) := Subgroup.quotient_finite_of_isOpen _ hopen
      have : Finite (U ⧸ φ₀.ker →* H) :=
        Finite.of_injective (fun f : U ⧸ φ₀.ker →* H ↦ (f : U ⧸ φ₀.ker → H))
          DFunLike.coe_injective
      refine (Set.finite_range fun ψ : U ⧸ φ₀.ker →* H ↦ ψ.comp (QuotientGroup.mk' φ₀.ker)).subset
        ?_
      rintro φ ⟨-, hφ⟩
      have hk : φ₀.ker = φ.ker :=
        (Subgroup.map_injective U.subtype_injective) hφ.symm
      refine ⟨QuotientGroup.lift φ₀.ker φ hk.le, ?_⟩
      ext u
      rfl
    · simp only [not_exists, not_and] at hne
      convert Set.finite_empty
      ext φ
      exact iff_false_intro fun h ↦ hne φ h.1 h.2
  refine ((finite_setOf_isOpen_card_le hΓ k).biUnion hfib).subset ?_
  intro φ hφ
  have hopen : IsOpen (φ.ker : Set U) := by
    have : (φ.ker : Set U) = φ ⁻¹' {1} := by ext; simp [MonoidHom.mem_ker]
    rw [this]
    exact (isOpen_discrete _).preimage hφ
  have hmem : φ.ker.map U.subtype ∈ 𝒩 := by
    refine ⟨hU.isOpenMap_subtype_val _ hopen, ?_⟩
    rw [← Subgroup.index, Subgroup.index_map_subtype, Subgroup.index_ker, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)
  exact Set.mem_biUnion hmem ⟨hφ, rfl⟩

end General

section GalS

open PartI

variable {K : Type} [Field K] [NumberField K] {Kb : Type} [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb] (S : Finset ℕ)

/-- **The characters `U → ℤ/n` of an open subgroup of `G_S`.** For every open subgroup `U` of
`G_S` and every `n ≥ 1`, there is an open normal subgroup `W` of `U` on which every continuous
character `U → ℤ/n` vanishes, and these characters separate the points of `U / W`. By
Hermite–Minkowski (`finite_continuous_hom_galS`), there are only finitely many such characters,
and `W` is the intersection of their kernels. -/
theorem exists_openNormalSubgroup_characters_galS (U : Subgroup (GalS K Kb S))
    (hU : IsOpen (U : Set (GalS K Kb S))) (n : ℕ) [NeZero n] :
    ∃ W : OpenNormalSubgroup U,
      (∀ χ : U →ₜ* Multiplicative (ZMod n), W.toSubgroup ≤ χ.toMonoidHom.ker) ∧
      ∀ u : U, (∀ χ : U →ₜ* Multiplicative (ZMod n), χ u = 1) → u ∈ W.toSubgroup := by
  classical
  have hfin := finite_continuous_hom_of_isOpen
    (fun H _ _ _ _ ↦ finite_continuous_hom_galS (K := K) (Kb := Kb) S H) U hU
    (Multiplicative (ZMod n))
  let X := hfin.toFinset
  let W₀ : Subgroup U := ⨅ φ ∈ X, φ.ker
  have hW₀ : ∀ u, u ∈ W₀ ↔ ∀ χ : U →ₜ* Multiplicative (ZMod n), χ u = 1 := by
    intro u
    simp only [W₀, Subgroup.mem_iInf, Set.Finite.mem_toFinset, MonoidHom.mem_ker, X]
    exact ⟨fun h χ ↦ h χ.toMonoidHom χ.continuous, fun h φ hφ ↦ h ⟨φ, hφ⟩⟩
  have hopen : IsOpen (W₀ : Set U) := by
    have : (W₀ : Set U) = ⋂ φ ∈ X, (φ.ker : Set U) := by
      ext u
      simp only [W₀, Subgroup.coe_iInf, Set.mem_iInter, SetLike.mem_coe]
    rw [this]
    refine isOpen_biInter_finset fun φ hφ ↦ ?_
    have hc : Continuous φ := by simpa [X] using hφ
    have : (φ.ker : Set U) = φ ⁻¹' {1} := by ext; simp [MonoidHom.mem_ker]
    rw [this]
    exact (isOpen_discrete _).preimage hc
  have hnormal : W₀.Normal := by
    refine ⟨fun w hw g ↦ (hW₀ _).2 fun χ ↦ ?_⟩
    rw [map_mul, map_mul, (hW₀ w).1 hw χ, mul_one, ← map_mul, mul_inv_cancel, map_one]
  refine ⟨{ toSubgroup := W₀, isOpen' := hopen, isNormal' := hnormal }, fun χ w hw ↦ ?_,
    fun u hu ↦ (hW₀ u).2 hu⟩
  exact (hW₀ w).1 hw χ

end GalS

end SectionConjecture.Standard
