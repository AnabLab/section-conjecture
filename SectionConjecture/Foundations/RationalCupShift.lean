import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Ultra.Pi
import TauCeti.Topology.Algebra.Group.Profinite.Basic
import SectionConjecture.Foundations.ContinuousCoinduction
import SectionConjecture.Standard.BanachCohomologyVanishing
import SectionConjecture.Standard.CoinducedAcyclic
import SectionConjecture.Standard.InflationRestrictionOne

/-!
# Filtration three vanishes over a quotient of cohomological dimension two, rationally

This file proves the `ℚ_p`-version of `Standard.cup_inflation_eq_zero_of_restriction_eq_zero`
(`cup_inflation_eq_zero_of_finiteDimensional`): for an extension `1 → N → G → Q → 1` of profinite
groups with `cd_p Q ≤ 2`, a class inflated from `H²(Q, B₀)` and a class of `H²(G, A)` restricting
to zero on `N` have zero cup product in `H⁴(G, C)`, for continuous representations `A` and `C`
with `C` finite dimensional.

It is the dimension shift `cup_eq_zero_of_coind` with the coinduced module `C(G, A)`, fed with
three standard inputs: the acyclicity of `C(G, A)` for `G` and for `N`
(`Standard.subsingleton_continuousCohomology_res_coind₁`), inflation–restriction in degree one
(`Standard.exists_inflation_eq_of_restriction_eq_zero`), and the vanishing of `H³(Q, M)` for the
`ℚ_p`-Banach representation `M = (C(G, C) ⧸ C)^N`
(`Standard.subsingleton_continuousCohomology_of_banach`). For the last, `C` is first replaced by
`ℚ_p^d` with the sup norm, so that `C(G, C) ⧸ C` is a `ℚ_p`-Banach space with ultrametric norm.
-/

namespace SectionConjecture.Foundations.ContinuousCoinduction

open CategoryTheory TauCeti

/-- The sup norm on `C(α, E)` is ultrametric when the norm of `E` is. -/
theorem isUltrametricDist_continuousMap {α E : Type} [TopologicalSpace α] [CompactSpace α]
    [NormedAddCommGroup E] [IsUltrametricDist E] : IsUltrametricDist C(α, E) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun F F' ↦ ?_
  refine (ContinuousMap.norm_le _ (le_max_of_le_left (norm_nonneg F))).2 fun x ↦ ?_
  exact (IsUltrametricDist.norm_add_le_max (F x) (F' x)).trans
    (max_le_max (F.norm_coe_le_norm x) (F'.norm_coe_le_norm x))

/-- The quotient norm on `M ⧸ S` is ultrametric when the norm of `M` is. -/
theorem isUltrametricDist_quotient {k M : Type} [Ring k] [SeminormedAddCommGroup M]
    [Module k M] [IsUltrametricDist M] (S : Submodule k M) : IsUltrametricDist (M ⧸ S) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦ ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨m, rfl, hm⟩ := Submodule.Quotient.norm_mk_lt x hε
  obtain ⟨m', rfl, hm'⟩ := Submodule.Quotient.norm_mk_lt y hε
  calc ‖Submodule.Quotient.mk m + Submodule.Quotient.mk m'‖
      = ‖(Submodule.Quotient.mk (m + m') : M ⧸ S)‖ := rfl
    _ ≤ ‖m + m'‖ := Submodule.Quotient.norm_mk_le _ _
    _ ≤ max ‖m‖ ‖m'‖ := IsUltrametricDist.norm_add_le_max m m'
    _ < max ‖(Submodule.Quotient.mk m : M ⧸ S)‖ ‖(Submodule.Quotient.mk m' : M ⧸ S)‖ + ε := by
        rw [← max_add_add_right]
        exact max_lt_max hm hm'

/-- The constant maps form a closed subspace of `C(G, E)`. -/
theorem isClosed_range_coind₁ι {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {p : ℕ} [Fact p.Prime] {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    (ρE : ContRepresentation ℚ_[p] G E) :
    IsClosed (LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E)) :
      Set C(G, E)) := by
  have : (LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E)) :
      Set C(G, E)) = {F | F = ρE.coind₁ι (F 1)} := by
    ext F
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hF
      exact ⟨F 1, hF.symm⟩
  rw [this]
  exact isClosed_eq continuous_id
    (ρE.coind₁ι.toContinuousLinearMap.continuous.comp (continuous_eval_const 1))

/-- A Hausdorff quotient of a profinite group is profinite: it is totally disconnected. -/
theorem totallyDisconnectedSpace_of_surjective {G Q : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Group Q]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (f : G →ₜ* Q)
    (hf : Function.Surjective f) : TotallyDisconnectedSpace Q := by
  have : IsClosed ((f : G →* Q).ker : Set G) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage f.continuous
  let e : G ⧸ (f : G →* Q).ker ≃ₜ Q :=
    Continuous.homeoOfEquivCompactToT2
      (f := (QuotientGroup.quotientKerEquivOfSurjective (f : G →* Q) hf).toEquiv)
      ((QuotientGroup.isQuotientMap_mk _).continuous_iff.2 f.continuous)
  exact e.totallyDisconnectedSpace

/-- For a `ℚ_p`-Banach representation `E` of `G`, with ultrametric norm and continuous action,
`H^i(Q, (C(G, E) ⧸ E)^N)` vanishes above the cohomological dimension of `Q`: this is
`Standard.subsingleton_continuousCohomology_of_banach` for the `ℚ_p`-Banach space
`(C(G, E) ⧸ E)^N`. -/
theorem subsingleton_continuousCohomology_invQ_coindQuot {G Q : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Group Q]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] (f : G →ₜ* Q) (hf : Function.Surjective f) (p : ℕ)
    [Fact p.Prime] {n : ℕ} (hcd : CohomologicalDimensionLE.{0} p Q n) {E : Type}
    [NormedAddCommGroup E] [IsUltrametricDist E] [NormedSpace ℚ_[p] E] [CompleteSpace E]
    (ρE : ContRepresentation ℚ_[p] G E) (hE : Continuous fun x : G × E ↦ ρE x.1 x.2) {i : ℕ}
    (hi : n < i) :
    Subsingleton (continuousCohomology i (invQ f hf (coindQuot (TopRep.of ρE)))) := by
  have : IsUltrametricDist C(G, E) := isUltrametricDist_continuousMap
  have : IsClosed (LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E)) :
      Set C(G, E)) := isClosed_range_coind₁ι ρE
  have : IsUltrametricDist (C(G, E) ⧸
      LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E))) :=
    isUltrametricDist_quotient _
  have hS : IsClosed
      (((coindQuot (TopRep.of ρE)).ρ.restrict (f : G →* Q).ker.subtype).invariants :
        Set (C(G, E) ⧸
          LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E)))) := by
    have : (((coindQuot (TopRep.of ρE)).ρ.restrict (f : G →* Q).ker.subtype).invariants :
        Set (C(G, E) ⧸ LinearMap.range
          (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E)))) =
        ⋂ s : (f : G →* Q).ker, {v | (coindQuot (TopRep.of ρE)).ρ s v = v} := by
      ext v
      simp only [SetLike.mem_coe, ContRepresentation.mem_invariants, Set.mem_iInter]
      rfl
    rw [this]
    exact isClosed_iInter fun s ↦
      isClosed_eq ((coindQuot (TopRep.of ρE)).ρ s).continuous continuous_id
  have : CompleteSpace (invQ f hf (coindQuot (TopRep.of ρE))).V := hS.completeSpace_coe
  have key := Standard.subsingleton_continuousCohomology_of_banach
    (W := (invQ f hf (coindQuot (TopRep.of ρE))).V) p hcd
    (invRep f hf (coindQuot (TopRep.of ρE)))
    (continuous_invQ_action f hf _ (continuous_coindQuot_action _ hE)) hi
  exact key

/-- `cup_inflation_eq_zero_of_finiteDimensional` when the coefficients of the product are a
`ℚ_p`-Banach representation `E` with ultrametric norm. -/
theorem cup_inflation_eq_zero_of_banach
    {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G) (hj : Function.Injective j)
    (hjf : (j : N →* G).range = (f : G →* Q).ker)
    (p : ℕ) [Fact p.Prime] (hcd : CohomologicalDimensionLE.{0} p Q 2)
    {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] [NormedSpace ℚ_[p] E]
    [CompleteSpace E] {A B : TopRep.{0} ℚ_[p] G} (ρE : ContRepresentation ℚ_[p] G E)
    (hA : Continuous fun x : G × A.V ↦ A.ρ x.1 x.2) (hE : Continuous fun x : G × E ↦ ρE x.1 x.2)
    (B₀ : TopRep.{0} ℚ_[p] Q) (φ : TopRep.res (f : G →* Q) B₀ ⟶ B)
    (μ : TopPairing B A (TopRep.of ρE))
    (w : continuousCohomology 2 B₀) (a : continuousCohomology 2 A)
    (ha : (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) A)) 2).hom a = 0) :
    μ.cup 2 2 ((ContinuousCohomology.map f φ 2).hom w) a = 0 := by
  have : CompactSpace Q := Function.Surjective.compactSpace f.continuous hf
  have : TotallyDisconnectedSpace Q := totallyDisconnectedSpace_of_surjective f hf
  exact cup_eq_zero_of_coind f hf j hE
    (Standard.subsingleton_continuousCohomology_res_coind₁ (ContinuousMonoidHom.id G)
      Function.injective_id A hA 1)
    (Standard.subsingleton_continuousCohomology_res_coind₁ j hj A hA 0)
    (fun x hx ↦ Standard.exists_inflation_eq_of_restriction_eq_zero f hf j hjf (coindQuot A)
      (continuous_coindQuot_action A hA) x hx)
    (subsingleton_continuousCohomology_invQ_coindQuot f hf p hcd ρE hE (by norm_num))
    B₀ φ μ w a ha

/-- **Filtration three vanishes over a quotient of cohomological dimension two, rationally.** Let
`1 → N → G → Q → 1` be an extension of profinite groups, given by `f` and `j`, with
`cd_p Q ≤ 2`, let `μ : B × A → C` be a pairing of continuous `ℚ_p`-representations of `G` with `C`
finite dimensional and Hausdorff, and `φ : B₀ → B` a map from a representation of `Q`. If `G`
acts continuously on `A` and `C`, `w ∈ H²(Q, B₀)` and `a ∈ H²(G, A)` restricts to zero on `N`,
then `infl(w) ⌣ a = 0` in `H⁴(G, C)`.

`C` is identified with `ℚ_p^d` with the sup norm, and `cup_inflation_eq_zero_of_banach` applies
there; the identification is an isomorphism of representations, so it is injective on `H⁴`. -/
theorem cup_inflation_eq_zero_of_finiteDimensional
    {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G) (hj : Function.Injective j)
    (hjf : (j : N →* G).range = (f : G →* Q).ker)
    (p : ℕ) [Fact p.Prime] (hcd : CohomologicalDimensionLE.{0} p Q 2)
    {A B C : TopRep.{0} ℚ_[p] G} [FiniteDimensional ℚ_[p] C.V] [T2Space C.V]
    (hA : Continuous fun x : G × A.V ↦ A.ρ x.1 x.2) (hC : Continuous fun x : G × C.V ↦ C.ρ x.1 x.2)
    (B₀ : TopRep.{0} ℚ_[p] Q) (φ : TopRep.res (f : G →* Q) B₀ ⟶ B) (μ : TopPairing B A C)
    (w : continuousCohomology 2 B₀) (a : continuousCohomology 2 A)
    (ha : (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) A)) 2).hom a = 0) :
    μ.cup 2 2 ((ContinuousCohomology.map f φ 2).hom w) a = 0 := by
  -- identify `C` with `ℚ_p^d`
  let e : C.V ≃L[ℚ_[p]] (Fin (Module.finrank ℚ_[p] C.V) → ℚ_[p]) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let ρE : ContRepresentation ℚ_[p] G (Fin (Module.finrank ℚ_[p] C.V) → ℚ_[p]) := .ofMonoidHom
    { toFun := fun g ↦ (e : C.V →L[ℚ_[p]] _).comp ((C.ρ g).comp (e.symm : _ →L[ℚ_[p]] C.V))
      map_one' := by
        ext v
        simp
      map_mul' := fun g h ↦ by
        ext v
        simp [map_mul] }
  have hρE (g : G) (v : C.V) : ρE g (e v) = e (C.ρ g v) := by
    change e (C.ρ g (e.symm (e v))) = e (C.ρ g v)
    rw [ContinuousLinearEquiv.symm_apply_apply]
  let eh : C ⟶ TopRep.of ρE := TopRep.ofHom
    { toContinuousLinearMap := (e : C.V →L[ℚ_[p]] _)
      isIntertwining' g := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        exact (hρE g v).symm }
  let ei : TopRep.of ρE ⟶ C := TopRep.ofHom
    { toContinuousLinearMap := (e.symm : _ →L[ℚ_[p]] C.V)
      isIntertwining' g := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        obtain ⟨v, rfl⟩ := e.surjective v
        change e.symm (ρE g (e v)) = C.ρ g (e.symm (e v))
        rw [hρE, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] }
  have hehi : eh ≫ ei = 𝟙 C := by
    ext v
    exact e.symm_apply_apply v
  have hE : Continuous fun x : G × (Fin (Module.finrank ℚ_[p] C.V) → ℚ_[p]) ↦ ρE x.1 x.2 :=
    e.continuous.comp (hC.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  -- the pairing with values in `ℚ_p^d`
  let μE : TopPairing B A (TopRep.of ρE) :=
    { bil := μ.bil.compr₂ (e : C.V →ₗ[ℚ_[p]] (Fin (Module.finrank ℚ_[p] C.V) → ℚ_[p]))
      cont := e.continuous.comp μ.cont
      equivariant g x y := by
        change e (μ.bil (B.ρ g x) (A.ρ g y)) = ρE g (e (μ.bil x y))
        rw [μ.equivariant, hρE] }
  have hcup := μ.cup_coeffMap μE (𝟙 B) (𝟙 A) eh (fun _ _ ↦ rfl) 2 2
    ((ContinuousCohomology.map f φ 2).hom w) a
  rw [TauCeti.ContinuousCohomology.coeffMap_id, TauCeti.ContinuousCohomology.coeffMap_id,
    ConcreteCategory.id_apply, ConcreteCategory.id_apply,
    cup_inflation_eq_zero_of_banach f hf j hj hjf p hcd ρE hA hE B₀ φ μE w a ha] at hcup
  have hinj := congrArg (TauCeti.ContinuousCohomology.coeffMap ei (2 + 2)).hom hcup
  rw [← ConcreteCategory.comp_apply, ← TauCeti.ContinuousCohomology.coeffMap_comp, hehi,
    TauCeti.ContinuousCohomology.coeffMap_id, _root_.map_zero] at hinj
  exact hinj

end SectionConjecture.Foundations.ContinuousCoinduction
