import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.PartI.PermutationLevels
import SectionConjecture.Standard.GeometricAbelianization
import SectionConjecture.Standard.JacobianDimension
import SectionConjecture.Standard.TateRank
import Mathlib.FieldTheory.Galois.Infinite

/-!
# The index formula `d_j = p^{2gn}[L_j : K]` (draft §5, eq:index)

Item P1 of the proof plan of Theorem 5.1 (#557, #705). In §5 of the draft (`splitglobal.tex`
l.297–310): "Choose `P = p^u T ⋊ H` […] We have `P_j = p^{u+j} T ⋊ H^{p^j}`. […] Set `n = u + j`.
Let `L_j` be the field fixed by the preimage of `H^{p^j}` in `G_K`. Thus
`d_j = [Γ : P_j] = p^{2gn}[L_j : K]`."

Here `Γ = Gamma ρ = T ⋊ G` with `T = Δ^{ab}` and `G = tateImage ρ` the image of an outer action
`ρ` of a group `G'` (for instance `G_{K,S}`) on `Δ`. The group `G'` is a quotient of `G_K` by `q`
(for `G_{K,S}`, `q` is the quotient map). The level `P_j` is
`affineLevel (tateImageAction ρ) (p ^ n) H` for `H = H^{p^j}` (`PartI/PermutationLevels.lean`).

* `levelField q ρ H`: the field `L` fixed by the preimage of `H` in `G_K`.
* `finrank_levelField`: `[L : K] = [G : H]` for an open `H`.
* `index_gamma_affineLevel`: `[Γ : T^{p^n} ⋊ H] = [T : T^{p^n}] · [L : K]`.
* `index_powRange_toAbProP`: `[T : T^m] = #A` for `T = D(p)^{ab}`, given a surjection `D → A`
  onto a finite abelian `p`-group of exponent dividing `m` whose kernel maps into `T^m`.
* `index_powRange_geomTate`: `[T : T^{p^n}] = p^{2gn}` for `T = Δ^{ab}`, that is,
  `rank T = 2g`. It follows from `Δ_X / Δ_n ≅ J_X[p^n]` (#816), `card_tateModuleLevel_eq` (#627)
  and `dim J_X = g`.
* `metro_index`: the index formula (eq:index), `[Γ : P_j] = p^{2gn} [L_j : K]`.
-/

namespace SectionConjecture.PartI

open SectionConjecture TauCeti
open scoped commutatorElement

section Field

variable {K Kb : Type*} [Field K] [Field Kb] [Algebra K Kb]
variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
variable {G : Type*} [Group G]
variable (q : Gal(Kb/K) →* G) (ρ : G →* ContinuousOut D)

/-- The map `G_K → G = im(G_K → Aut T)` (draft §5, splitglobal.tex l.110–112), through a
quotient `q : G_K → G'` and an outer action `ρ` of `G'` on `Δ`. -/
noncomputable def galToTateImage : Gal(Kb/K) →* tateImage ρ :=
  ((outerAb D).comp ρ).rangeRestrict.comp q

theorem galToTateImage_surjective (hq : Function.Surjective q) :
    Function.Surjective (galToTateImage q ρ) :=
  ((outerAb D).comp ρ).rangeRestrict_surjective.comp hq

theorem continuous_galToTateImage [TopologicalSpace G] (hq : Continuous q)
    (hρ : Continuous ρ) :
    Continuous (galToTateImage q ρ) :=
  Continuous.subtype_mk (((continuous_outerAb D).comp hρ).comp hq) _

/-- **The field `L_j`** (draft §5, splitglobal.tex l.307–308): the field fixed by the preimage
in `G_K` of a subgroup `H` of `G = im(G_K → Aut T)`. For `H = H^{p^j}` this is `L_j`. -/
noncomputable def levelField (H : Subgroup (tateImage ρ)) : IntermediateField K Kb :=
  IntermediateField.fixedField (H.comap (galToTateImage q ρ))

/-- **`[L : K] = [G : H]`** for an open subgroup `H` of `G = im(G_K → Aut T)` (draft §5,
splitglobal.tex l.307–310), by infinite Galois theory: the preimage of `H` in `G_K` is open,
hence closed, so it is the fixing subgroup of its fixed field. -/
theorem finrank_levelField [TopologicalSpace G] [IsGalois K Kb] (hq : Continuous q)
    (hq' : Function.Surjective q) (hρ : Continuous ρ) (H : Subgroup (tateImage ρ))
    (hH : IsOpen (H : Set (tateImage ρ))) :
    Module.finrank K (levelField q ρ H) = H.index := by
  have hopen : IsOpen ((H.comap (galToTateImage q ρ) : Subgroup Gal(Kb/K)) : Set Gal(Kb/K)) :=
    hH.preimage (continuous_galToTateImage q ρ hq hρ)
  have hclosed := Subgroup.isClosed_of_isOpen _ hopen
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, levelField,
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, hclosed⟩,
    Subgroup.index_comap_of_surjective _ (galToTateImage_surjective q ρ hq')]

/-- **The index of `p^n T ⋊ H` in `Γ`** (draft §5, eq:index, splitglobal.tex l.308–310):
`[Γ : p^n T ⋊ H] = [T : p^n T] · [L : K]` for an open subgroup `H` of `G` with fixed field
`L` (`levelField`). -/
theorem index_gamma_affineLevel [TopologicalSpace G] [IsGalois K Kb] (hq : Continuous q)
    (hq' : Function.Surjective q) (hρ : Continuous ρ) (p n : ℕ) (H : Subgroup (tateImage ρ))
    (hH : IsOpen (H : Set (tateImage ρ))) :
    (affineLevel (tateImageAction ρ) (p ^ n) H).index =
      (powMonoidHom (p ^ n) : TopologicalAbelianization D →* _).range.index *
        Module.finrank K (levelField q ρ H) := by
  rw [index_affineLevel, finrank_levelField q ρ hq hq' hρ H hH]

end Field

section Levels

variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {p : ℕ}

/-- The map `D → D(p)^{ab}` from a topological group to the topological abelianization of its
maximal pro-`p` quotient. For `D = Δ_X` this is `Δ_X → T = Δ^{ab}`. -/
noncomputable def toAbProP (p : ℕ) (D : Type*) [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] : D →* TopologicalAbelianization (maximalProPQuotient p D) :=
  (QuotientGroup.mk' _).comp (maximalProPQuotient.mk p D)

/-- The map `D → D(p)^{ab}` is surjective. -/
theorem toAbProP_surjective : Function.Surjective (toAbProP p D) :=
  (QuotientGroup.mk'_surjective _).comp (maximalProPQuotient.mk_surjective p D)

/-- The map `D → D(p)^{ab}` is continuous. -/
theorem continuous_toAbProP : Continuous (toAbProP p D) :=
  QuotientGroup.continuous_mk.comp (maximalProPQuotient.continuous_mk p D)

/-- Let `ψ : D → A` be a surjection onto a finite abelian group of order `p^k` and exponent
dividing `m`, with closed kernel. If `D` is compact, then every `x ∈ D` whose image in
`T = D(p)^{ab}` is an `m`-th power lies in the kernel of `ψ`: `ψ` factors through `T / T^m`. -/
theorem comap_powRange_toAbProP_le_ker [CompactSpace D] {A : Type*} [CommGroup A]
    (ψ : D →* A) (hψ : Function.Surjective ψ) (hker : IsClosed (ψ.ker : Set D)) (hp : p ≠ 0)
    {k m : ℕ} (hA : Nat.card A = p ^ k) (hm : ∀ a : A, a ^ m = 1) :
    (powMonoidHom m : TopologicalAbelianization (maximalProPQuotient p D) →* _).range.comap
      (toAbProP p D) ≤ ψ.ker := by
  have hindex : ψ.ker.index = p ^ k := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hψ, Subgroup.card_top, hA]
  have : ψ.ker.FiniteIndex := ⟨by rw [hindex]; exact pow_ne_zero _ hp⟩
  have hopen : IsOpen (ψ.ker : Set D) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hker
  let U : OpenNormalSubgroup D :=
    { toSubgroup := ψ.ker
      isOpen' := hopen
      isNormal' := inferInstance }
  have hK : proPKernel p D ≤ ψ.ker := proPKernel_le (U := U) (IsPGroup.of_card hindex)
  let ψ₁ : maximalProPQuotient p D →* A := QuotientGroup.lift _ ψ hK
  have hopen₁ : IsOpen (ψ₁.ker : Set (maximalProPQuotient p D)) :=
    (QuotientGroup.isQuotientMap_mk (proPKernel p D)).isOpen_preimage.mp hopen
  have hcl : (commutator (maximalProPQuotient p D)).topologicalClosure ≤ ψ₁.ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker ψ₁)
      (Subgroup.isClosed_of_isOpen _ hopen₁)
  let ψ₂ : TopologicalAbelianization (maximalProPQuotient p D) →* A :=
    QuotientGroup.lift _ ψ₁ hcl
  rintro x ⟨t, ht⟩
  change ψ x = 1
  have hx : ψ x = ψ₂ (toAbProP p D x) := rfl
  rw [hx, ← ht, powMonoidHom_apply, map_pow, hm]

/-- **The index of `T^m` in `T = D(p)^{ab}`.** In the situation of
`comap_powRange_toAbProP_le_ker`, if moreover the kernel of `ψ` maps into `T^m`, then
`T / T^m ≅ A`, so `[T : T^m] = #A`. -/
theorem index_powRange_toAbProP [CompactSpace D] {A : Type*} [CommGroup A]
    (ψ : D →* A) (hψ : Function.Surjective ψ) (hker : IsClosed (ψ.ker : Set D)) (hp : p ≠ 0)
    {k m : ℕ} (hA : Nat.card A = p ^ k) (hm : ∀ a : A, a ^ m = 1)
    (hle : ψ.ker ≤ (powMonoidHom m :
      TopologicalAbelianization (maximalProPQuotient p D) →* _).range.comap (toAbProP p D)) :
    (powMonoidHom m :
      TopologicalAbelianization (maximalProPQuotient p D) →* _).range.index = Nat.card A := by
  rw [← Subgroup.index_comap_of_surjective _ toAbProP_surjective,
    le_antisymm (comap_powRange_toAbProP_le_ker ψ hψ hker hp hA hm) hle, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr hψ, Subgroup.card_top]

end Levels

section Rank

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- **`Δ_n` maps into `T^{p^n}`** (draft §5, splitglobal.tex l.11–12): the closed subgroup
`Δ_n` of `Δ_X` generated by the commutators and the `p^n`-th powers maps into the subgroup
`T^{p^n}` of `T = Δ^{ab}`, as `T^{p^n}` is closed and `T` is abelian. -/
theorem abelianLevel_le_map_comap_powRange [CharZero K] (p n : ℕ) :
    abelianLevel K F p n ≤ ((powMonoidHom (p ^ n) : TopologicalAbelianization
      (maximalProPQuotient p (pi1Res K F).ker) →* _).range.comap (toAbProP p _)).map
        (pi1Res K F).ker.subtype := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := compactSpace_ker_pi1Res K F
  set Δ := (pi1Res K F).ker
  set R := (powMonoidHom (p ^ n) :
    TopologicalAbelianization (maximalProPQuotient p Δ) →* _).range
  have hR : IsClosed (R : Set (TopologicalAbelianization (maximalProPQuotient p Δ))) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range (continuous_pow (p ^ n))).isClosed
  have hL : IsClosed (((R.comap (toAbProP p Δ)).map Δ.subtype : Subgroup (Pi1 K F)) :
      Set (Pi1 K F)) := by
    rw [Subgroup.coe_map]
    exact (isClosed_ker_pi1Res K F).isClosedMap_subtype_val _
      (hR.preimage continuous_toAbProP)
  refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) hL
  · rw [Subgroup.commutator_le]
    intro g₁ h₁ g₂ h₂
    refine ⟨⁅(⟨g₁, h₁⟩ : Δ), ⟨g₂, h₂⟩⁆, ?_, rfl⟩
    change toAbProP p Δ _ ∈ R
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
    exact one_mem R
  · refine (Subgroup.closure_le _).mpr ?_
    intro a ha
    obtain ⟨b, ⟨y, hy, rfl⟩, hba⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain ⟨c, rfl⟩ := isConj_iff.mp hba
    have hz : c * y * c⁻¹ ∈ Δ := (inferInstance : Δ.Normal).conj_mem y hy c
    refine ⟨⟨c * y * c⁻¹, hz⟩ ^ p ^ n, ⟨toAbProP p Δ ⟨_, hz⟩, ?_⟩, ?_⟩
    · rw [powMonoidHom_apply, map_pow]
    · rw [map_pow, Subgroup.coe_subtype, conj_pow]

/-- **`rank T = 2g`, as an index** (draft §5, splitglobal.tex l.308–310, with l.11–12 and
l.41–43): for the curve `X` with function field `F/K` of genus `g` and `T = Δ^{ab}`, the
abelianization of the maximal pro-`p` quotient of the geometric fundamental group, the subgroup
of `p^n`-th powers has index `p^{2gn}`. Indeed `Δ^{ab} ≅ T_p J_X` (#623), and
`T_p J_X / p^n = J_X[p^n]` has `p^{2gn}` points (`Standard.card_tateModuleLevel_eq`, #627). -/
theorem index_powRange_geomTate [CharZero K] (hF : IsCurveFunctionField K F) (p : ℕ)
    [Fact p.Prime] (n : ℕ) :
    (powMonoidHom (p ^ n) : GeomTate K F p →* GeomTate K F p).range.index =
      p ^ (2 * genus K F * n) := by
  have hp := (Fact.out : p.Prime)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := compactSpace_ker_pi1Res K F
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  obtain ⟨φ, -, -, hsurj, hker, -⟩ := Standard.exists_geometricAbelianization_tateModule hF p
  let A := Multiplicative (TateModuleLevel p (hF.jacobian.Point (Kbar K F)) n)
  let ψ : (pi1Res K F).ker →* A := (AddMonoidHom.toMultiplicative (TateModule.proj n)).comp φ
  have hψker : ∀ δ, δ ∈ ψ.ker ↔ (δ : Pi1 K F) ∈ abelianLevel K F p n := fun δ ↦ by
    rw [MonoidHom.mem_ker, ← hker n δ]
    change Multiplicative.ofAdd (TateModule.proj n (φ δ).toAdd) = 1 ↔ _
    exact ofAdd_eq_one
  have hψ : Function.Surjective ψ := fun a ↦ by
    obtain ⟨δ, hδ⟩ := hsurj n a.toAdd
    exact ⟨δ, congrArg Multiplicative.ofAdd hδ⟩
  have hclosed : IsClosed (ψ.ker : Set (pi1Res K F).ker) := by
    have : (ψ.ker : Set (pi1Res K F).ker) =
        Subtype.val ⁻¹' (abelianLevel K F p n : Set (Pi1 K F)) := Set.ext hψker
    rw [this]
    exact (Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val
  have hA : Nat.card A = p ^ (2 * genus K F * n) := by
    rw [mul_comm _ n, pow_mul, ← Standard.dimNat_jacobian_eq_genus_of_isCurveFunctionField hF,
      ← Standard.card_tateModuleLevel_eq hF.jacobian (Kbar K F) p n]
    rfl
  have hm : ∀ a : A, a ^ p ^ n = 1 := fun a ↦ by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp a.toAdd.2)
  rw [← hA]
  refine index_powRange_toAbProP ψ hψ hclosed hp.ne_zero hA hm fun x hx ↦ ?_
  obtain ⟨y, hy, hyx⟩ := abelianLevel_le_map_comap_powRange K F p n ((hψker x).mp hx)
  rwa [show y = x from Subtype.ext hyx] at hy

variable {K F} {Kb : Type*} [Field Kb] [Algebra K Kb]
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **The index formula** (draft §5, eq:index, splitglobal.tex l.305–310):
`d_j = [Γ : P_j] = p^{2gn} [L_j : K]`. Here `Γ = T ⋊ G` is `ArithGamma K F p ρ` for an outer
action `ρ` of a quotient `q : G_K → G'` (for instance `G_{K,S}`) on `Δ`, `P_j = p^n T ⋊ H^{p^j}`
is `affineLevel (tateImageAction ρ) (p ^ n) H` for the open subgroup `H = H^{p^j}` of
`G = im(G_K → Aut T)`, and `L_j` is `levelField q ρ H`. -/
theorem metro_index [CharZero K] (hF : IsCurveFunctionField K F) (p : ℕ) [Fact p.Prime]
    [IsGalois K Kb] (q : Gal(Kb/K) →* G) (hq : Continuous q) (hq' : Function.Surjective q)
    (ρ : G →* ContinuousOut (GeomProP K F p)) (hρ : Continuous ρ) (n : ℕ)
    (H : Subgroup (tateImage ρ)) (hH : IsOpen (H : Set (tateImage ρ))) :
    (affineLevel (tateImageAction ρ) (p ^ n) H).index =
      p ^ (2 * genus K F * n) * Module.finrank K (levelField q ρ H) := by
  rw [index_gamma_affineLevel q ρ hq hq' hρ p n H hH]
  exact congrArg (· * _) (index_powRange_geomTate K F hF p n)

end Rank

end SectionConjecture.PartI
