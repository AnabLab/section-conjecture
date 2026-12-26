import SectionConjecture.PartI.MetroClassesCore
import SectionConjecture.Standard.GeometricPi1SurfaceGroup
import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.IsDemushkin
import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.ProP.FiniteCohomology
import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.IndexNotDvd
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialGroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.Devissage
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Zero

/-!
# `incl(Δ)` has finite cohomology with finite coefficients

Let `F/K` be the function field of a curve of genus `g` over a field of characteristic zero, and
`Δ = GeomProP K F p` the maximal pro-`p` quotient of its geometric fundamental group (draft §5,
splitglobal.tex l.86–87). For a continuous outer action `ρ : G → Out(Δ)`, the image `incl(Δ)` of
`Δ` in `Π = OuterPullback ρ` (`geomKernel ρ`) has finite cohomology `Hᵇ(incl(Δ), A)` for every
finite discrete `A` and every `b` (splitglobal.tex l.126–129). This is the geometric side of the
Hochschild–Serre argument of `finite_continuousCohomology_local` (`PartI/SplitFactor.lean`).

For `g ≥ 2` the argument has three parts, each with its own reason:

* **`Δ` is a Demushkin group.** `Δ_X` is the profinite completion of the surface group `Γ_g`
  (`Standard.nonempty_continuousMulEquiv_completion_surfaceGroup`), so `Δ` is the maximal pro-`p`
  quotient of `Γ̂_g`, which is the one-relator pro-`p` group `SurfaceProP p g` on `2g` generators
  with the relator `(x₁, x₂) ⋯ (x_{2g-1}, x_{2g})`
  (`nonempty_continuousMulEquiv_maximalProPQuotient_surfaceGroup`: both groups have the same
  universal property). By Labute's criterion it is a Demushkin group of rank `2g` (TauCeti's
  `isDemushkin_presentedProP_demushkinWordNeTwo`). It is infinite (`infinite_surfaceProP`: it
  maps onto every `ℤ/p^k`), so `cd_p = 2`, and its cohomology with coefficients `𝔽_p` is finite
  in every degree (`finite_cohomFp_of_isDemushkin`).
* **Finite cohomology of a pro-`p` group.** If `Hⁿ(G, 𝔽_p)` is finite for a profinite pro-`p`
  group `G`, then `Hⁿ(G, M)` is finite for every finite discrete `M`
  (`finite_continuousCohomology_of_isProP`). TauCeti proves this for `p`-primary `M`
  (`IsProP.finite_continuousCohomology_of_finite_cohomFp`). For a prime `ℓ ≠ p`, `cd_ℓ G = 0`, as
  the open subgroups of `G` have `p`-power index; a dévissage along the `ℓ`-torsion gives all `M`.
* **`incl : Δ → incl(Δ)` is an isomorphism** for `g ≥ 2`, since `Δ` has trivial centre
  (`inclRangeInv`), so `Hᵇ(incl(Δ), A)` embeds into `Hᵇ(Δ, A)`
  (`finite_continuousCohomology_geomKernel_of_continuousMulEquiv`).

For `g ≤ 1` the surface group `Γ_g` is trivial or `ℤ²`, so `Δ` is commutative
(`isMulCommutative_geomProP`) and `incl(Δ)`, made of the inner automorphisms of `Δ`, is trivial
(`geomKernel_eq_bot_of_isMulCommutative`).

The goal `finite_continuousCohomology_geomKernel` (`PartI/SplitFactor.lean`) follows from the two
cases.

## Main results

* `nonempty_continuousMulEquiv_geomProP`: `Δ ≅ SurfaceProP p g`.
* `finite_continuousCohomology_geomKernel_of_continuousMulEquiv`: `Hᵇ(incl(Δ), A)` is finite when
  `Δ` is centre-free and isomorphic to `SurfaceProP p g`, `g ≥ 1`.
* `isMulCommutative_geomProP`: `Δ` is commutative for `g ≤ 1`.
* `finite_continuousCohomology_geomKernel_of_isMulCommutative`: `Hᵇ(incl(Δ), A)` is finite when
  `Δ` is commutative.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.ContCohomology

open scoped commutatorElement

/-! ### Finite cohomology of pro-`p` groups -/

section ProP

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The open subgroups of a pro-`p` group have `p`-power index**: their index is prime to every
prime `ℓ ≠ p`. An open subgroup `V` contains an open normal subgroup `U` with `G ⧸ U` a finite
`p`-group (`exists_openNormalSubgroup_isPGroup_le`), and `[G : V]` divides `[G : U]`. -/
theorem not_dvd_index_of_isProP (hG : IsProP p G) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (V : OpenSubgroup G) : ¬ ℓ ∣ V.toSubgroup.index := by
  obtain ⟨U, hU, hUV⟩ := exists_openNormalSubgroup_isPGroup_le (p := p) V.isOpen
    (hG.proPKernel_eq_bot ▸ bot_le)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hU
  intro h
  have h2 : ℓ ∣ p ^ k := by
    rw [← hk, ← Subgroup.index_eq_card]
    exact h.trans (Subgroup.index_dvd_of_le hUV)
  exact hℓp ((Nat.prime_dvd_prime_iff_eq hℓ Fact.out).mp (hℓ.dvd_of_dvd_pow h2))

/-- **A pro-`p` group has `ℓ`-cohomological dimension `0` for `ℓ ≠ p`**: the closed subgroup `⊥`
has all its open neighbourhoods of index prime to `ℓ` (`not_dvd_index_of_isProP`), so
`cd_ℓ G ≤ cd_ℓ ⊥ = 0` (Serre, *Galois Cohomology*, I §3.3, Cor. 2 to Prop. 14). -/
theorem cohomologicalDimensionLE_zero_of_isProP (hG : IsProP p G) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) : CohomologicalDimensionLE.{0} ℓ G 0 := by
  refine CohomologicalDimensionLE.of_isClosed_of_forall_not_dvd_index hℓ (H := ⊥) ?_
    (fun V _ ↦ not_dvd_index_of_isProP hG hℓ hℓp V) ?_
  · rw [Subgroup.coe_bot]
    exact isClosed_singleton
  · intro M _ _ _ _ _ _ i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [zero_add]
    infer_instance

/-- **Finite coefficients of any order over a pro-`p` group.** Let `G` be a profinite pro-`p`
group with `Hⁿ(G, 𝔽_p)` finite. Then `Hⁿ(G, M)` is finite for every finite discrete `G`-module
`M`.

Proof, by induction on `|M|`. Let `ℓ` be a prime dividing `|M|` and `P = M[ℓ]` the `ℓ`-torsion, a
nonzero `G`-submodule. The exact sequence `Hⁿ(G, P) → Hⁿ(G, M) → Hⁿ(G, M ⧸ P)` of
`0 → P → M → M ⧸ P → 0` (`DiscreteShortExact.longExact_exact₂`) has a finite right term by
induction, and a finite left term:
* for `ℓ = p` by TauCeti's `IsProP.finite_continuousCohomology_of_finite_cohomFp`;
* for `ℓ ≠ p`, `H⁰(G, P) ⊆ P` is finite, and `Hⁿ(G, P) = 0` for `n > 0` since `cd_ℓ G = 0`
  (`cohomologicalDimensionLE_zero_of_isProP`).

J.-P. Serre, *Galois Cohomology*, Ch. I, §3.3, Cor. 2 to Prop. 14 and §4.1. -/
theorem finite_continuousCohomology_of_isProP (hG : IsProP p G) (n : ℕ) [Finite (cohomFp p G n)]
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M] :
    Finite (continuousCohomology n (ofDiscreteModule ℤ G M)) := by
  -- strong induction on the order of `M`
  suffices H : ∀ (k : ℕ) (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction G M] [ContinuousSMul G M] [Finite M], Nat.card M = k →
      Finite (continuousCohomology n (ofDiscreteModule ℤ G M)) from H _ M rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro M _ _ _ _ _ _ hk
  rcases subsingleton_or_nontrivial M with hM₀ | _
  · have := ContinuousCohomology.subsingleton_continuousCohomology_ofDiscreteModule_of_subsingleton
      (R := ℤ) (G := G) M n
    exact Finite.of_subsingleton
  -- the `ℓ`-torsion `P` of `M`, for a prime `ℓ` dividing `|M|`
  obtain ⟨ℓ, hℓ, hℓM⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := M)).ne'
  have := Fact.mk hℓ
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' ℓ hℓM
  let P : AddSubgroup M := (nsmulAddMonoidHom ℓ : M →+ M).ker
  have hmemP : ∀ y : M, y ∈ P ↔ ℓ • y = 0 := fun y ↦ AddMonoidHom.mem_ker
  have hP : ∀ g : G, ∀ y ∈ P, g • y ∈ P := fun g y hy ↦ by
    rw [hmemP] at hy ⊢
    rw [← smul_comm, hy, smul_zero]
  let := P.restrictDistribMulAction hP
  let := P.quotientDistribMulAction hP
  have : ContinuousSMul G P := P.restrictDistribMulAction_continuousSMul hP
  have : ContinuousAdd M := ⟨continuous_of_discreteTopology⟩
  have : ContinuousSMul G (M ⧸ P) := P.quotientDistribMulAction_continuousSMul hP
  set E := DiscreteShortExact.ofAddSubgroup P hP
  -- `Hⁿ(G, P)` is finite
  have hPℓ : ∀ y : P, ℓ • y = 0 := fun y ↦ Subtype.ext ((hmemP y).mp y.2)
  have hPfin : Finite (continuousCohomology n (ofDiscreteModule ℤ G P)) := by
    by_cases hℓp : ℓ = p
    · subst hℓp
      exact hG.finite_continuousCohomology_of_finite_cohomFp P
        (isPPrimaryTorsion_iff.mpr fun y ↦ ⟨1, by rw [pow_one, hPℓ]⟩)
    · rcases n with _ | n
      · exact finite_continuousCohomology_zero (G := G) P
      · have := cohomologicalDimensionLE_zero_of_isProP hG hℓ hℓp P
          (isPPrimaryTorsion_iff.mpr fun y ↦ ⟨1, by rw [pow_one, hPℓ]⟩) (n + 1) n.succ_pos
        exact Finite.of_subsingleton
  -- `Hⁿ(G, M ⧸ P)` is finite, by induction, as `P ≠ 0`
  have hQfin : Finite (continuousCohomology n (ofDiscreteModule ℤ G (M ⧸ P))) := by
    refine ih _ ?_ (M ⧸ P) rfl
    have hx0 : x ≠ 0 := fun h ↦ hℓ.one_lt.ne' (by rw [← hx, h, addOrderOf_zero])
    have hPcard : 1 < Nat.card P := by
      have : Nontrivial P := ⟨⟨⟨x, (hmemP x).mpr (hx ▸ addOrderOf_nsmul_eq_zero x)⟩, 0,
        fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card
    rw [← hk, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup P]
    exact lt_mul_of_one_lt_right Nat.card_pos hPcard
  exact (E.longExact_exact₂ n).finite

/-- **A Demushkin group has finite cohomology with coefficients `𝔽_p`** in every degree:
`H⁰ = 𝔽_p`, `H¹` is finite-dimensional and `H²` is one-dimensional by definition, and `Hⁿ = 0`
for `n ≥ 3` since an infinite Demushkin group has `cd_p = 2`
(`IsDemushkin.cohomologicalDimensionAt_eq_two`). -/
theorem finite_cohomFp_of_isDemushkin [Infinite G] (hG : IsDemushkin p G) (n : ℕ) :
    Finite (cohomFp p G n) := by
  rcases n with _ | _ | _ | n
  · exact Finite.of_equiv _ (cohomFpZeroLinearEquiv p G).symm.toEquiv
  · have := hG.finite_cohomFp_one
    exact Module.finite_of_finite (ZMod p)
  · have : Module.Finite (ZMod p) (cohomFp p G 2) :=
      Module.finite_of_finrank_eq_succ hG.finrank_cohomFp_two
    exact Module.finite_of_finite (ZMod p)
  · have : Subsingleton (cohomFp p G (n + 3)) :=
      subsingleton_cohomFp_of_cohomologicalDimensionAt_le hG.cohomologicalDimensionAt_eq_two.le
        (by norm_num)
    infer_instance

end ProP

/-! ### The pro-`p` completion of the surface group -/

/-- The one-relator pro-`p` group `⟨x₁, …, x_{2g} ∣ (x₁, x₂) ⋯ (x_{2g-1}, x_{2g})⟩`, with
`(x, y) = x⁻¹y⁻¹xy` (TauCeti's `labuteComm`): the pro-`p` completion of the surface group `Γ_g`.
It is presented on the generators `freeProPGen p (2g) i`, `i < 2g`, which TauCeti indexes from
`0`. -/
abbrev SurfaceProP (p g : ℕ) : Type :=
  presentedProP p (Fin (2 * g)) {demushkinWordNeTwo 0 (2 * g) (freeProPGen p (2 * g))}

/-- **`SurfaceProP p g` is infinite** for `g ≥ 1`: it maps onto `ℤ/p^k` for every `k`, sending `x₁`
to `1` and the other generators to `0`, since its relator is a product of commutators. -/
theorem infinite_surfaceProP {p g : ℕ} [Fact p.Prime] (hg : 1 ≤ g) :
    Infinite (SurfaceProP p g) := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  obtain ⟨k, hk⟩ : ∃ k, Nat.card (SurfaceProP p g) < p ^ k :=
    ⟨_, Nat.lt_pow_self (Fact.out : p.Prime).one_lt⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let A := Multiplicative (ZMod (p ^ k))
  let f₀ : freeProP p (Fin (2 * g)) →ₜ* A :=
    freeProP.lift (isProP_multiplicative_zmod_pow p k)
      fun i ↦ if (i : ℕ) = 0 then Multiplicative.ofAdd 1 else 1
  have hf₀ : ∀ r ∈ ({demushkinWordNeTwo 0 (2 * g) (freeProPGen p (2 * g))} :
      Set (freeProP p (Fin (2 * g)))), f₀ r = 1 := by
    rintro r rfl
    rw [map_demushkinWordNeTwo, demushkinWordNeTwo_eq_of_commGroup, pow_zero]
  let f := presentedProP.lift f₀ hf₀
  have hsurj : Function.Surjective f := by
    intro a
    refine ⟨presentedProP.of p _ ⟨0, by omega⟩ ^ (Multiplicative.toAdd a).val, ?_⟩
    rw [map_pow, presentedProP.lift_of, freeProP.lift_of, ite_eq_left rfl, ← ofAdd_nsmul,
      nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hle := Nat.card_le_card_of_surjective f hsurj
  have hcard : Nat.card A = p ^ k := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have : p ^ k ≤ Nat.card (SurfaceProP p g) := hcard ▸ hle
  omega

/-- The Demushkin word `(z₀, z₁) ⋯ (z_{2g-2}, z_{2g-1})` on a tuple with `z_{2i} = aᵢ⁻¹` and
`z_{2i+1} = bᵢ⁻¹` is the surface word `⁅a₀, b₀⁆ ⋯ ⁅a_{g-1}, b_{g-1}⁆`, since
`labuteComm a⁻¹ b⁻¹ = ⁅a, b⁆`. -/
theorem demushkinWordNeTwo_zero_eq_prod_commutatorElement {H : Type*} [Group H] (g : ℕ)
    (z : ℕ → H) (a b : Fin g → H) (ha : ∀ i : Fin g, z (2 * i) = (a i)⁻¹)
    (hb : ∀ i : Fin g, z (2 * i + 1) = (b i)⁻¹) :
    demushkinWordNeTwo 0 (2 * g) z = (List.ofFn fun i ↦ ⁅a i, b i⁆).prod := by
  rw [demushkinWordNeTwo_def, pow_zero, one_mul, Nat.mul_div_cancel_left _ two_pos]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  have hi : i < g := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have h2i := ha ⟨i, hi⟩
  have h2i1 := hb ⟨i, hi⟩
  simp only at h2i h2i1
  rw [h2i, h2i1, labuteComm_eq_commutatorElement_inv_inv, inv_inv, inv_inv]

/-- The surface relation in `Γ_g`: `⁅a₀, b₀⁆ ⋯ ⁅a_{g-1}, b_{g-1}⁆ = 1`. -/
theorem prod_commutatorElement_surfaceGroup (g : ℕ) :
    (List.ofFn fun i : Fin g ↦ ⁅(PresentedGroup.of (Sum.inl i) : Standard.SurfaceGroup g),
      (PresentedGroup.of (Sum.inr i) : Standard.SurfaceGroup g)⁆).prod = 1 := by
  have h := PresentedGroup.one_of_mem (rels := {Standard.surfaceRelator g})
    (Set.mem_singleton _)
  rw [Standard.surfaceRelator, map_list_prod, List.map_ofFn] at h
  simp only [Function.comp_def, map_commutatorElement] at h
  exact h

open ProfiniteGrp.ProfiniteCompletion in
/-- **The maximal pro-`p` quotient of `Γ̂_g` is `SurfaceProP p g`.** A pro-`p` completion of a
presented group is presented, as a pro-`p` group, by the same generators and relators.

Proof. Both sides have the same universal property: continuous homomorphisms to a
profinite pro-`p` group `P` correspond to `2g`-tuples in `P` satisfying the relation.
* `Γ_g → SurfaceProP p g`, `aᵢ ↦ x_{2i}⁻¹`, `bᵢ ↦ x_{2i+1}⁻¹`, is well defined, as
  `⁅a⁻¹, b⁻¹⁆ = a⁻¹b⁻¹ab = labuteComm a b` takes the surface relator `∏ ⁅aᵢ, bᵢ⁆`
  (`Standard.surfaceRelator`) to the relator of `SurfaceProP p g`. It extends to `Γ̂_g`
  (`ProfiniteGrp.ProfiniteCompletion.lift`) and then to the maximal pro-`p` quotient
  (`maximalProPQuotient.lift`, `presentedProP.isProP`).
* Conversely `x_{2i} ↦ aᵢ⁻¹`, `x_{2i+1} ↦ bᵢ⁻¹` defines `SurfaceProP p g → maximalProPQuotient`
  (`presentedProP.lift`), by the same computation.
* The two composites are the identity on generators, hence everywhere: `presentedProP.hom_ext_of`
  on one side, and on the other the density of `Γ_g` in `Γ̂_g`
  (`ProfiniteGrp.ProfiniteCompletion.denseRange`) and the surjectivity of
  `maximalProPQuotient.mk`.

J.-P. Serre, *Galois Cohomology*, Ch. I, §4.5; J. Neukirch, A. Schmidt and K. Wingberg,
*Cohomology of Number Fields*, 2nd ed., Springer, 2008, (3.9.1) and Ch. III, §9. -/
theorem nonempty_continuousMulEquiv_maximalProPQuotient_surfaceGroup (p g : ℕ) [Fact p.Prime] :
    Nonempty (maximalProPQuotient p
      (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Standard.SurfaceGroup g))) ≃ₜ*
        SurfaceProP p g) := by
  let Γ := Standard.SurfaceGroup g
  let C := completion (GrpCat.of Γ)
  let Q := maximalProPQuotient p C
  let R : Set (freeProP p (Fin (2 * g))) :=
    {demushkinWordNeTwo 0 (2 * g) (freeProPGen p (2 * g))}
  let x : ℕ → SurfaceProP p g := presentedProPGen p (2 * g) R
  -- `Γ_g → SurfaceProP p g`, `aᵢ ↦ x_{2i}⁻¹`, `bᵢ ↦ x_{2i+1}⁻¹`
  let f : Fin g ⊕ Fin g → SurfaceProP p g :=
    Sum.elim (fun i ↦ (x (2 * i))⁻¹) (fun i ↦ (x (2 * i + 1))⁻¹)
  have hf : ∀ r ∈ ({Standard.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
      FreeGroup.lift f r = 1 := by
    rintro r rfl
    have h := presentedProP.mk_relator (p := p) (rels := R) _ (Set.mem_singleton _)
    rw [map_demushkinWordNeTwo, demushkinWordNeTwo_zero_eq_prod_commutatorElement g _
      (fun i ↦ (x (2 * i))⁻¹) (fun i ↦ (x (2 * i + 1))⁻¹) (fun i ↦ by simp [x])
      (fun i ↦ by simp [x])] at h
    rw [Standard.surfaceRelator, map_list_prod, List.map_ofFn]
    simpa [Function.comp_def, map_commutatorElement, f] using h
  let α₀ : Γ →* SurfaceProP p g := PresentedGroup.toGroup hf
  -- it extends to the profinite completion and then to the maximal pro-`p` quotient
  let S' : ProfiniteGrp := ProfiniteGrp.of (SurfaceProP p g)
  let α₀' : GrpCat.of Γ ⟶ (forget₂ ProfiniteGrp GrpCat).obj S' := GrpCat.ofHom α₀
  let α₁ : C ⟶ S' := lift α₀'
  have hα₁ : ∀ γ : Γ, α₁.hom (etaFn (GrpCat.of Γ) γ) = α₀ γ := fun γ ↦
    congrArg (fun φ : GrpCat.of Γ ⟶ (forget₂ ProfiniteGrp GrpCat).obj S' ↦ φ.hom γ) (lift_eta α₀')
  let α : Q →* SurfaceProP p g :=
    maximalProPQuotient.lift (presentedProP.isProP p _ R) α₁.hom.toMonoidHom α₁.hom.continuous
  have hαc : Continuous α := maximalProPQuotient.continuous_lift _ _ _
  -- the generators of `Γ_g` in `Q`
  let η : Γ →* C := (eta (GrpCat.of Γ)).hom
  let y : Fin g ⊕ Fin g → Q := fun c ↦ maximalProPQuotient.mk p C (η (PresentedGroup.of c))
  have hαy : ∀ c, α (y c) = f c := fun c ↦ by
    change α₁.hom (etaFn (GrpCat.of Γ) (PresentedGroup.of c)) = f c
    rw [hα₁]
    exact PresentedGroup.toGroup.of hf
  -- `SurfaceProP p g → Q`, `x_{2i} ↦ aᵢ⁻¹`, `x_{2i+1} ↦ bᵢ⁻¹`
  let v : Fin (2 * g) → Q := fun j ↦
    if (j : ℕ) % 2 = 0 then (y (Sum.inl ⟨j / 2, by omega⟩))⁻¹ else (y (Sum.inr ⟨j / 2, by omega⟩))⁻¹
  let ψ : freeProP p (Fin (2 * g)) →ₜ* Q := freeProP.lift (isProP_maximalProPQuotient (p := p)) v
  have hψgen : ∀ j : Fin (2 * g), ψ (freeProPGen p (2 * g) j) = v j := fun j ↦ by
    rw [freeProPGen_of_lt p j.2]
    exact freeProP.lift_of _ _ _
  have hψ : ∀ r ∈ R, ψ r = 1 := by
    rintro r rfl
    rw [map_demushkinWordNeTwo, demushkinWordNeTwo_zero_eq_prod_commutatorElement g _
      (fun i ↦ y (Sum.inl i)) (fun i ↦ y (Sum.inr i))]
    · have h := congrArg ((maximalProPQuotient.mk p C).comp η)
        (prod_commutatorElement_surfaceGroup g)
      rw [map_list_prod, List.map_ofFn, map_one] at h
      simp only [Function.comp_def, map_commutatorElement] at h
      exact h
    · intro i
      have := hψgen ⟨2 * i, by omega⟩
      simp only [Function.comp_apply] at this ⊢
      rw [this]
      simp only [v, Nat.mul_mod_right, ite_true]
      congr 3
      ext
      simp
    · intro i
      have := hψgen ⟨2 * i + 1, by omega⟩
      simp only [Function.comp_apply] at this ⊢
      rw [this]
      simp only [v, Nat.mul_add_mod, show (1 : ℕ) % 2 = 1 from rfl, one_ne_zero, ite_false]
      congr 3
      ext
      simp only
      omega
  let β : SurfaceProP p g →ₜ* Q := presentedProP.lift ψ hψ
  -- `α ∘ β = id`: both are the identity on the generators `x_j`
  have hxj : ∀ j : Fin (2 * g), x j = presentedProP.of p R j := fun j ↦ by
    change presentedProP.mk p R (freeProPGen p (2 * g) j) = _
    rw [freeProPGen_of_lt p j.2, presentedProP.mk_of]
  have hβx : ∀ j : Fin (2 * g), β (x j) = v j := fun j ↦ by
    rw [hxj]
    change presentedProP.lift ψ hψ (presentedProP.of p R j) = v j
    rw [presentedProP.lift_of, freeProP.lift_of]
  have hαv : ∀ j : Fin (2 * g), α (v j) = x j := fun j ↦ by
    by_cases hj : (j : ℕ) % 2 = 0
    · simp only [v, hj, ite_true, map_inv, hαy, f, Sum.elim_inl, inv_inv]
      congr 1
      omega
    · simp only [v, hj, ite_false, map_inv, hαy, f, Sum.elim_inr, inv_inv]
      congr 1
      omega
  have hαβ : ∀ s, α (β s) = s := by
    have h : (⟨α.comp β.toMonoidHom, hαc.comp β.continuous⟩ :
        SurfaceProP p g →ₜ* SurfaceProP p g) = ContinuousMonoidHom.id _ := by
      refine presentedProP.hom_ext_of fun j ↦ ?_
      change α (β (presentedProP.of p R j)) = presentedProP.of p R j
      rw [← hxj, hβx, hαv]
    exact fun s ↦ DFunLike.congr_fun h s
  -- `β ∘ α = id`: both are continuous and agree on the dense image of `Γ_g`
  have hv0 : ∀ i : Fin g, v ⟨2 * i, by omega⟩ = (y (Sum.inl i))⁻¹ := fun i ↦ by
    have h1 : (2 * (i : ℕ)) % 2 = 0 := Nat.mul_mod_right 2 i
    have h2 : (⟨2 * (i : ℕ) / 2, by omega⟩ : Fin g) = i := Fin.ext (by simp)
    simp only [v, h1, ite_true, h2]
  have hv1 : ∀ i : Fin g, v ⟨2 * i + 1, by omega⟩ = (y (Sum.inr i))⁻¹ := fun i ↦ by
    have h1 : (2 * (i : ℕ) + 1) % 2 ≠ 0 := by omega
    have h2 : (⟨(2 * (i : ℕ) + 1) / 2, by omega⟩ : Fin g) = i := Fin.ext (by simp only; omega)
    simp only [v, h1, ite_false, h2]
  have hβy : ∀ c, β (α (y c)) = y c := by
    rintro (i | i)
    · rw [hαy]
      change β (x (2 * i))⁻¹ = _
      rw [map_inv, show (2 * (i : ℕ)) = ((⟨2 * i, by omega⟩ : Fin (2 * g)) : ℕ) from rfl, hβx,
        hv0, inv_inv]
    · rw [hαy]
      change β (x (2 * i + 1))⁻¹ = _
      rw [map_inv,
        show (2 * (i : ℕ) + 1) = ((⟨2 * i + 1, by omega⟩ : Fin (2 * g)) : ℕ) from rfl, hβx,
        hv1, inv_inv]
  have hβα : ∀ q, β (α q) = q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H c =>
    have hgen : (β.toMonoidHom.comp α).comp ((maximalProPQuotient.mk p C).comp η) =
        (maximalProPQuotient.mk p C).comp η :=
      PresentedGroup.ext fun c ↦ hβy c
    have key : (fun c : C ↦ β (α (maximalProPQuotient.mk p C c))) =
        fun c ↦ maximalProPQuotient.mk p C c :=
      (denseRange (GrpCat.of Γ)).equalizer
        (β.continuous.comp (hαc.comp (maximalProPQuotient.continuous_mk p C)))
        (maximalProPQuotient.continuous_mk p C) (funext fun γ ↦ DFunLike.congr_fun hgen γ)
    exact congrFun key c
  exact ⟨{ toMulEquiv := MulEquiv.mk' ⟨α, β, hβα, hαβ⟩ (map_mul α),
            continuous_toFun := hαc,
            continuous_invFun := β.continuous }⟩

section MapEquiv

variable {p : ℕ} {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- An isomorphism of topological groups induces one of maximal pro-`p` quotients
(`maximalProPQuotient.map`). -/
def maximalProPQuotientCongr (e : G ≃ₜ* H) :
    maximalProPQuotient p G ≃ₜ* maximalProPQuotient p H where
  toFun := maximalProPQuotient.map (p := p) (e : G →* H) e.continuous
  invFun := maximalProPQuotient.map (p := p) (e.symm : H →* G) e.symm.continuous
  left_inv x := by
    induction x using QuotientGroup.induction_on with
    | H x => exact congrArg (QuotientGroup.mk (s := proPKernel p G)) (e.symm_apply_apply x)
  right_inv x := by
    induction x using QuotientGroup.induction_on with
    | H x => exact congrArg (QuotientGroup.mk (s := proPKernel p H)) (e.apply_symm_apply x)
  map_mul' := map_mul _
  continuous_toFun := maximalProPQuotient.continuous_map _ _
  continuous_invFun := maximalProPQuotient.continuous_map _ _

end MapEquiv

/-- **`Δ` is the one-relator pro-`p` group of genus `g`**: `GeomProP K F p ≅ SurfaceProP p g` for
`g = genus K F`. `Δ` is the maximal pro-`p` quotient of `Δ_X ≅ Γ̂_g`
(`Standard.nonempty_continuousMulEquiv_completion_surfaceGroup`), and the maximal pro-`p`
quotient of `Γ̂_g` is `SurfaceProP p g`
(`nonempty_continuousMulEquiv_maximalProPQuotient_surfaceGroup`). -/
theorem nonempty_continuousMulEquiv_geomProP {K F : Type} [Field K] [Field F] [Algebra K F]
    [CharZero K] (hF : IsCurveFunctionField K F) (p : ℕ) [Fact p.Prime] :
    Nonempty (GeomProP K F p ≃ₜ* SurfaceProP p (genus K F)) := by
  obtain ⟨e⟩ := Standard.nonempty_continuousMulEquiv_completion_surfaceGroup hF
  obtain ⟨f⟩ := nonempty_continuousMulEquiv_maximalProPQuotient_surfaceGroup p (genus K F)
  exact ⟨(maximalProPQuotientCongr e).trans f⟩

/-! ### Genus at most one -/

/-- **The surface group of genus `≤ 1` is commutative**: `Γ₀` is trivial and `Γ₁ ≅ ℤ²`. Its
generators commute pairwise (for `g = 1` the relator is `⁅a₀, b₀⁆`), and they generate it. -/
theorem isMulCommutative_surfaceGroup {g : ℕ} (hg : g ≤ 1) :
    IsMulCommutative (Standard.SurfaceGroup g) := by
  have hab (i : Fin g) : Commute (PresentedGroup.of (Sum.inl i) : Standard.SurfaceGroup g)
      (PresentedGroup.of (Sum.inr i)) := by
    obtain rfl : g = 1 := by have := i.2; omega
    have h := prod_commutatorElement_surfaceGroup 1
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton,
      commutatorElement_eq_one_iff_commute] at h
    rwa [Fin.fin_one_eq_zero i]
  have hij (i j : Fin g) : i = j := Fin.ext (by have := i.2; have := j.2; omega)
  have hgen : (Set.range (PresentedGroup.of : Fin g ⊕ Fin g → Standard.SurfaceGroup g)).Pairwise
      Commute := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
    rcases x with i | i <;> rcases y with j | j <;> obtain rfl := hij i j
    · exact Commute.refl _
    · exact hab i
    · exact (hab i).symm
    · exact Commute.refl _
  have hc := Subgroup.isMulCommutative_closure hgen
  exact ⟨⟨fun x y ↦ congrArg Subtype.val
    (hc.is_comm.comm (⟨x, by simp⟩ : Subgroup.closure _) ⟨y, by simp⟩)⟩⟩

open ProfiniteGrp.ProfiniteCompletion in
/-- **The profinite completion of a commutative group is commutative**: the image of `Γ` in `Γ̂`
is dense and commutative, and `Γ̂` is Hausdorff. -/
theorem mul_comm_completion {Γ : GrpCat} (h : ∀ a b : Γ, a * b = b * a) (x y : completion Γ) :
    x * y = y * x := by
  induction x, y using (denseRange (G := Γ)).induction_on₂ with
  | hp => exact isClosed_eq continuous_mul (continuous_mul.comp continuous_swap)
  | h a b => exact congrArg (etaFn Γ) (h a b)

/-- **`Δ` is commutative in genus `≤ 1`**: it is a quotient of `Δ_X ≅ Γ̂_g`
(`Standard.nonempty_continuousMulEquiv_completion_surfaceGroup`), the completion of the
commutative group `Γ_g` (`isMulCommutative_surfaceGroup`, `mul_comm_completion`). -/
theorem isMulCommutative_geomProP {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K]
    (hF : IsCurveFunctionField K F) (hg : genus K F ≤ 1) (p : ℕ) :
    IsMulCommutative (GeomProP K F p) := by
  obtain ⟨e⟩ := Standard.nonempty_continuousMulEquiv_completion_surfaceGroup hF
  have hS := isMulCommutative_surfaceGroup hg
  have hker (x y : (pi1Res K F).ker) : x * y = y * x :=
    e.toMulEquiv.injective (by
      rw [map_mul, map_mul, mul_comm_completion (fun a b ↦ hS.is_comm.comm a b)])
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := geomProPMk_surjective K F p x
  obtain ⟨y, rfl⟩ := geomProPMk_surjective K F p y
  rw [← map_mul, hker, map_mul]

/-! ### The cohomology of `incl(Δ)` -/

section GeomKernel

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ρ : G →* ContinuousOut D)
  [T2Space (OuterPullback ρ)]

/-- **`incl(Δ)` has finite cohomology with finite coefficients.** Let `Δ` be a centre-free
compact group isomorphic to `SurfaceProP p g`, `g ≥ 1`, and `ρ : G → Out(Δ)` an outer action.
Then `Hᵇ(incl(Δ), A)` is finite for every finite discrete `incl(Δ)`-module `A` and every `b`.

Proof. `SurfaceProP p g` is a Demushkin group of rank `2g ≥ 2` (Labute's criterion,
`isDemushkin_presentedProP_demushkinWordNeTwo`), hence infinite with finite `Hᵇ(-, 𝔽_p)`
(`finite_cohomFp_of_isDemushkin`), so its cohomology with finite coefficients is finite
(`finite_continuousCohomology_of_isProP`). As `Δ` is centre-free, `incl : Δ → incl(Δ)` has the
continuous inverse `inclRangeInv`, so the pullback `Hᵇ(incl(Δ), A) → Hᵇ(Δ, A)` is injective
(`injective_map_of_rightInverse`). -/
theorem finite_continuousCohomology_geomKernel_of_continuousMulEquiv {p g : ℕ} [Fact p.Prime]
    (hg : 1 ≤ g) (e : D ≃ₜ* SurfaceProP p g) (hc : Subgroup.center D = ⊥) (A : Type)
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction (geomKernel ρ) A]
    [ContinuousSMul (geomKernel ρ) A] [Finite A] (b : ℕ) :
    Finite (continuousCohomology b (ofDiscreteModule ℤ (geomKernel ρ) A)) := by
  -- `SurfaceProP p g` is an infinite Demushkin group
  have hD : IsDemushkin p (SurfaceProP p g) :=
    isDemushkin_presentedProP_demushkinWordNeTwo (even_two_mul g) (by omega) (dvd_zero p)
  have : Infinite (SurfaceProP p g) := infinite_surfaceProP hg
  have : Finite (cohomFp p (SurfaceProP p g) b) := finite_cohomFp_of_isDemushkin hD b
  -- `incl(Δ)` is compact, as the image of `Δ`
  have : CompactSpace (geomKernel ρ) :=
    isCompact_iff_compactSpace.mp (isCompact_range (OuterPullback.continuous_incl ρ))
  -- `SurfaceProP p g ≅ Δ → incl(Δ)` and its inverse
  let ι : D →ₜ* geomKernel ρ :=
    ⟨(OuterPullback.incl ρ).rangeRestrict, (OuterPullback.continuous_incl ρ).subtype_mk _⟩
  let φ : SurfaceProP p g →ₜ* geomKernel ρ := ι.comp (e.symm : SurfaceProP p g →ₜ* D)
  let ψ : geomKernel ρ →ₜ* SurfaceProP p g := (e : D →ₜ* SurfaceProP p g).comp (inclRangeInv ρ hc)
  have hφψ : ∀ x, φ (ψ x) = x := fun x ↦ by
    refine Subtype.ext ?_
    change OuterPullback.incl ρ (e.symm (e (inclRangeInv ρ hc x))) = x
    rw [e.symm_apply_apply]
    exact MonoidHom.apply_ofInjective_symm (OuterPullback.incl_injective ρ hc) x
  let X := ofDiscreteModule ℤ (geomKernel ρ) A
  have hX : IsSmoothDiscrete ℤ X :=
    (isSmoothDiscrete_iff_continuousSMul X).mpr (inferInstanceAs (ContinuousSMul _ A))
  have hinj := injective_map_of_rightInverse φ ψ hφψ X hX b
  -- `A` as a `SurfaceProP p g`-module through `φ`
  let _ : DistribMulAction (SurfaceProP p g) A :=
    DistribMulAction.compHom A (φ : SurfaceProP p g →* geomKernel ρ)
  have : ContinuousSMul (SurfaceProP p g) A := ⟨by
    change Continuous fun x : SurfaceProP p g × A ↦ φ x.1 • x.2
    exact continuous_smul.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have : Finite (continuousCohomology b (TopRep.res (φ : SurfaceProP p g →* geomKernel ρ) X)) :=
    finite_continuousCohomology_of_isProP hD.isProP b A
  exact Finite.of_injective _ hinj

omit [CompactSpace D] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
/-- **`incl(Δ)` is trivial for a commutative `Δ`**: it consists of the inner automorphisms of
`Δ`. -/
theorem geomKernel_eq_bot_of_isMulCommutative [IsMulCommutative D] : geomKernel ρ = ⊥ := by
  have hconj : (ContinuousAut.conj : D →* ContinuousAut D) = 1 :=
    MonoidHom.range_eq_bot_iff.mp (ContinuousAut.range_conj_eq_bot_iff.mpr inferInstance)
  refine MonoidHom.range_eq_bot_iff.mpr (MonoidHom.ext fun d ↦ Subtype.ext ?_)
  simp [hconj]

omit [CompactSpace D] [T2Space (OuterPullback ρ)] in
/-- **`incl(Δ)` has finite cohomology with finite coefficients for a commutative `Δ`**: then
`incl(Δ)` is trivial (`geomKernel_eq_bot_of_isMulCommutative`), so `Hᵇ(incl(Δ), A)` vanishes for
`b > 0` (TauCeti's `subsingleton_continuousCohomology_succ_of_subsingleton`) and `H⁰ ⊆ A` is
finite. -/
theorem finite_continuousCohomology_geomKernel_of_isMulCommutative [IsMulCommutative D]
    (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction (geomKernel ρ) A] [ContinuousSMul (geomKernel ρ) A] [Finite A] (b : ℕ) :
    Finite (continuousCohomology b (ofDiscreteModule ℤ (geomKernel ρ) A)) := by
  have h := geomKernel_eq_bot_of_isMulCommutative ρ
  have : Subsingleton (geomKernel ρ) := ⟨fun x y ↦ Subtype.ext <| by
    rw [(Subgroup.eq_bot_iff_forall _).mp h x x.2, (Subgroup.eq_bot_iff_forall _).mp h y y.2]⟩
  cases b with
  | zero => exact finite_continuousCohomology_zero (G := geomKernel ρ) A
  | succ n => infer_instance

end GeomKernel

end SectionConjecture
