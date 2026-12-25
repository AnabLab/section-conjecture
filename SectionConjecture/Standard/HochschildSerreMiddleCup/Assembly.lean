import SectionConjecture.Standard.HochschildSerreMiddleCup.FourTerm
import SectionConjecture.Standard.HochschildSerreMiddleCup.Product
import SectionConjecture.Standard.HochschildSerreMiddleRational.ThreeVanishing
import SectionConjecture.Standard.InflationRestrictionTwo

/-!
# The middle graded piece of `H²` and cup products

Let `1 → N → G → Q → 1` be an extension of profinite groups with `cd_p ≤ 2` on both sides and `M` a
finite dimensional continuous `ℚ_p`-representation of `G`. This file proves
`exists_cup_ne_zero`: if every nonzero class of `H¹(Q, H¹(N, M))` has a nonzero product with
another one, in `H²(Q, H²(N, M₂))`, then every class of `H²(G, M)` that restricts to zero on `N` and
is not inflated from `Q` has a nonzero product in `H⁴(G, M₂)` with a class that restricts to zero
on `N`.

Write `M₁ = C(G, M) ⧸ M`. A class `x` that restricts to zero on `N` is the connecting image of the
inflation of some `x̃ ∈ H¹(Q, M₁ᴺ)`, and its image in `H¹(Q, H¹(N, M))` is that of `x̃` under the
edge map `M₁ᴺ → H¹(N, M)`. The two steps are:

* the sequence `0 → Mᴺ → C(G, M)ᴺ → M₁ᴺ → H¹(N, M) → 0` satisfies the hypotheses of `FourTerm.lean`
  (`exists_lift_coind`), so that image vanishes only if `x` is inflated, and every class of
  `H¹(Q, H¹(N, M))` is such an image;
* `x ⌣ y = 0` implies `ỹ ⌣ x̃ = 0` in `H²(Q, (M₂)₂ᴺ)`, as inflation to `H²(G, (M₂)₂)` is injective,
  and the edge map `(M₂)₂ᴺ → H²(N, M₂)` takes this product to that of the images of `x` and `y`.
-/

namespace SectionConjecture.Standard.MiddleCup

open CategoryTheory TauCeti _root_.ContinuousCohomology TauCeti.ContinuousCohomology
open SectionConjecture.Foundations SectionConjecture.Foundations.ContinuousCoinduction
open TauCeti.ContinuousCohomology (coeffMap)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

section Invariants

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] (f : G →ₜ* Q) (hf : Function.Surjective f)

omit [IsTopologicalGroup G] in
/-- A map out of a representation of `Q` over `f` takes values in the invariants of `ker f`. -/
theorem apply_mem_invariants {B : TopRep.{0} k Q} {X : TopRep.{0} k G}
    (φ : TopRep.res (f : G →* Q) B ⟶ X) (b : B.V) :
    φ.hom b ∈ (X.ρ.restrict (f : G →* Q).ker.subtype).invariants := fun s ↦ by
  change X.ρ s (φ.hom b) = φ.hom b
  rw [← TopRep.hom_comm_apply φ (s : G) b]
  change φ.hom (B.ρ (f s) b) = φ.hom b
  rw [show f (s : G) = 1 from s.2, map_one, one_apply_eq_self]

/-- The map `B → Xᴺ` of representations of `Q` given by a map `B → X` over `f`. -/
noncomputable def toInvQ {B : TopRep.{0} k Q} {X : TopRep.{0} k G}
    (φ : TopRep.res (f : G →* Q) B ⟶ X) : B ⟶ invQ f hf X :=
  TopRep.ofHom
    { toContinuousLinearMap := φ.hom.toContinuousLinearMap.codRestrict
        (X.ρ.restrict (f : G →* Q).ker.subtype).invariants (apply_mem_invariants f φ)
      isIntertwining' q := by
        obtain ⟨g, rfl⟩ := hf q
        refine ContinuousLinearMap.ext fun b ↦ Subtype.ext ?_
        exact (TopRep.hom_comm_apply φ g b).trans
          (invRep_apply f hf X g ⟨φ.hom b, apply_mem_invariants f φ b⟩).symm }

omit [IsTopologicalGroup G] in
/-- `toInvQ` has the same values. -/
theorem coe_toInvQ {B : TopRep.{0} k Q} {X : TopRep.{0} k G}
    (φ : TopRep.res (f : G →* Q) B ⟶ X) (b : B.V) :
    (((toInvQ f hf φ).hom b : (invQ f hf X).V) : X.V) = φ.hom b := rfl

end Invariants

section Lift

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group Q] [TopologicalSpace Q]
  [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
  (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G)
  (hjf : (j : N →* G).range = (f : G →* Q).ker)
  {X : TopRep.{0} 𝕜 G} [FiniteDimensional 𝕜 X.V] [T2Space X.V]
  (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)

/-- A continuous family in the kernel of the edge map `(C(G, X) ⧸ X)ᴺ → H¹(N, X)` lifts to a
continuous family in `C(G, X)ᴺ`. -/
theorem exists_lift_coind (S : Type) [TopologicalSpace S] (F : S → (invQ f hf (coindQuot X)).V)
    (hF : Continuous F) (h : ∀ s, edgeOne f hf j hjf hX (F s) = 0) :
    ∃ D : S → (invQ f hf X.coind₁).V, Continuous D ∧
      ∀ s, (coindπ X).hom (D s : X.coind₁.V) = (F s : (coindQuot X).V) := by
  have : ContinuousSMul G X.V := ⟨hX⟩
  choose u hu using fun s ↦ (edgeOne_eq_zero_iff f hf j hjf hX (F s)).1 (h s)
  let σ : S → C(G, X.V) := fun s ↦ coindSection X (F s : (coindQuot X).V)
  have hσc : Continuous σ := (coindSection X).continuous.comp (continuous_subtype_val.comp hF)
  let U : S → C(G, X.V) := fun s ↦ (u s : X.coind₁.V)
  have hσ (s : S) (y : G) : σ s y = U s y - U s 1 := by
    have : σ s = coindSection X (Submodule.Quotient.mk (U s)) :=
      congrArg (coindSection X) (hu s).symm
    rw [this, coindSection_mk]
    rfl
  have hU (s : S) (n : (f : G →* Q).ker) (y : G) :
      X.ρ (n : G) (U s ((n : G)⁻¹ * y)) = U s y := congr($((u s).2 n) y)
  obtain ⟨t, htc, ht⟩ := HochschildSerreMiddle.exists_continuous_primitives 𝕜 (M := X.V)
    (N := (f : G →* Q).ker)
    (Φ := fun s n ↦ X.ρ (n : G) (σ s ((n : G)⁻¹ * 1)) - σ s 1) (by
      refine (hX.comp ((continuous_subtype_val.comp continuous_snd).prodMk ?_)).sub ?_
      · exact continuous_eval.comp ((hσc.comp continuous_fst).prodMk (by fun_prop))
      · exact continuous_eval.comp ((hσc.comp continuous_fst).prodMk continuous_const))
    fun s ↦ ⟨-U s 1, fun n ↦ by
      change _ = X.ρ (n : G) (-U s 1) - -U s 1
      rw [hσ, hσ, _root_.map_sub, hU, _root_.map_neg]
      abel⟩
  have ht' (s : S) (n : (f : G →* Q).ker) :
      U s 1 - X.ρ (n : G) (U s 1) = X.ρ (n : G) (t s) - t s := by
    refine Eq.trans ?_ (ht s n)
    rw [hσ, hσ, _root_.map_sub, hU]
    abel
  refine ⟨fun s ↦ ⟨(σ s - ContinuousMap.const G (t s) : C(G, X.V)), fun n ↦ ?_⟩, ?_, fun s ↦ ?_⟩
  · refine ContinuousMap.ext fun y ↦ ?_
    change X.ρ (n : G) (σ s ((n : G)⁻¹ * y) - t s) = σ s y - t s
    have := ht' s n
    rw [hσ, hσ, _root_.map_sub, _root_.map_sub, hU]
    linear_combination (norm := abel) this
  · refine continuous_induced_rng.2 ?_
    exact hσc.sub ((ContinuousMap.const' : C(X.V, C(G, X.V))).continuous.comp htc)
  · have h1 : (coindπ X).hom (σ s) = (F s : (coindQuot X).V) := coindπ_coindSection X _
    have h2 : (coindπ X).hom ((coindι X).hom (t s)) = 0 :=
      (exact_coindι X).apply_apply_eq_zero _
    refine (_root_.map_sub (coindπ X).hom (σ s) ((coindι X).hom (t s))).trans ?_
    rw [h1, h2, sub_zero]

end Lift

section Vanishing

variable {p : ℕ} [Fact p.Prime]

/-- `H³(N, X) = 0` for `X` finite dimensional over `ℚ_p` and `cd_p N ≤ 2`. -/
theorem subsingleton_three {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [CompactSpace N] [T2Space N] [TotallyDisconnectedSpace N]
    (hcd : CohomologicalDimensionLE.{0} p N 2) (X : TopRep.{0} ℚ_[p] N)
    [FiniteDimensional ℚ_[p] X.V] [T2Space X.V] (hX : Continuous fun x : N × X.V ↦ X.ρ x.1 x.2) :
    Subsingleton (continuousCohomology 3 X) := by
  obtain ⟨n, ⟨φ⟩⟩ := exists_equiv_fin (K := ℚ_[p]) X.V
  let := normOfEmbedding φ.toLinearMap φ.toHomeomorph.isEmbedding
  let : NormedSpace ℚ_[p] X.V := ⟨fun r v ↦ by
    change ‖φ (r • v)‖ ≤ ‖r‖ * ‖φ v‖
    rw [_root_.map_smul, norm_smul]⟩
  have : IsUltrametricDist X.V := ⟨fun x y z ↦ dist_triangle_max (φ x) (φ y) (φ z)⟩
  have : CompleteSpace X.V := FiniteDimensional.complete ℚ_[p] X.V
  exact subsingleton_continuousCohomology_of_banach (W := X.V) p hcd X.ρ hX (by norm_num)

end Vanishing

section Main

variable {p : ℕ} [Fact p.Prime]
  {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [Group N] [TopologicalSpace N]
  [IsTopologicalGroup N] [CompactSpace N] [T2Space N] [TotallyDisconnectedSpace N]
  (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G) (hj : Function.Injective j)
  (hjf : (j : N →* G).range = (f : G →* Q).ker)

include hjf in
omit [T2Space G] [TotallyDisconnectedSpace G] [CompactSpace Q] [CompactSpace N] [T2Space N]
  [TotallyDisconnectedSpace N] in
/-- A class inflated from `Q` restricts to zero on `N`. -/
theorem restriction_inflation_eq_zero {k : Type} [CommRing k] [TopologicalSpace k]
    {X : TopRep.{0} k G} (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)
    (y : continuousCohomology 1 (invQ f hf X)) :
    ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) X)) 1
      (ContinuousCohomology.map f (invQι f hf X) 1 y) = 0 := by
  have hQ := continuous_invQ_action f hf X hX
  have hXj : Continuous fun p : N × (TopRep.res (j : N →* G) X).V ↦
      (TopRep.res (j : N →* G) X).ρ p.1 p.2 :=
    hX.comp ((j.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨c, rfl⟩ := cocycleClass_surjective hQ y
  rw [map_cocycleClass f _ hQ hX, map_cocycleClass j _ hX hXj]
  refine Eq.trans ?_ (_root_.map_zero (cocycleClass hXj))
  congr 1
  refine Subtype.ext (funext fun n ↦ ?_)
  have h1 : (c : Q → (invQ f hf X).V) 1 = 0 := by
    have := c.2.2 1 1
    rw [mul_one, map_one, one_apply_eq_self] at this
    exact left_eq_add.1 this
  change (((c : Q → (invQ f hf X).V) (f (j n)) : (invQ f hf X).V) : X.V) = 0
  have hn : f (j n) = 1 := hjf.le ⟨n, rfl⟩
  rw [hn, h1]
  rfl

include hf hj hjf in
/-- **The middle graded piece of `H²` and cup products.** The statement of
`Standard.exists_cup_ne_zero_of_restriction_eq_zero`, without its finiteness hypotheses. -/
theorem exists_cup_ne_zero [TotallyDisconnectedSpace Q]
    (hcdQ : CohomologicalDimensionLE.{0} p Q 2) (hcdN : CohomologicalDimensionLE.{0} p N 2)
    (M M₂ : TopRep.{0} ℚ_[p] G) [FiniteDimensional ℚ_[p] M.V] [T2Space M.V]
    [FiniteDimensional ℚ_[p] M₂.V] [T2Space M₂.V]
    (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)
    (hM₂ : Continuous fun x : G × M₂.V ↦ M₂.ρ x.1 x.2)
    (M₀ : TopRep.{0} ℚ_[p] Q) [FiniteDimensional ℚ_[p] M₀.V] [T2Space M₀.V]
    (i : TopRep.res (f : G →* Q) M₀ ⟶ M) (hi : Function.Injective i.hom)
    (hiN : ∀ m : M.V, (∀ n : N, M.ρ (j n) m = m) → ∃ m₀, i.hom m₀ = m) (P : TopPairing M M M₂)
    (W W₂ : TopRep.{0} ℚ_[p] Q) [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
    [FiniteDimensional ℚ_[p] W₂.V] [T2Space W₂.V]
    (hWc : Continuous fun x : Q × W.V ↦ W.ρ x.1 x.2)
    (e : continuousCohomology 1 (TopRep.res (j : N →* G) M) ≃ₗ[ℚ_[p]] W.V)
    (he : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology 1 (TopRep.res (j : N →* G) M)),
      e ((conjAction j M g α hα 1).hom x) = W.ρ (f g) (e x))
    (e₂ : continuousCohomology (1 + 1) (TopRep.res (j : N →* G) M₂) ≃ₗ[ℚ_[p]] W₂.V)
    (he₂ : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology (1 + 1) (TopRep.res (j : N →* G) M₂)),
      e₂ ((conjAction j M₂ g α hα (1 + 1)).hom x) = W₂.ρ (f g) (e₂ x))
    (B : TopPairing W W W₂)
    (hB : ∀ a b, e₂ ((P.res (j : N →* G)).cup 1 1 a b) = B.bil (e a) (e b))
    (hnd : ∀ a : continuousCohomology 1 W, a ≠ 0 → ∃ b, B.cup 1 1 a b ≠ 0)
    (x : continuousCohomology 2 M)
    (hx : (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) M)) 2).hom x = 0)
    (hxi : x ∉ LinearMap.range (ContinuousCohomology.map f i 2).hom.toLinearMap) :
    ∃ y : continuousCohomology 2 M,
      (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) M)) 2).hom y = 0 ∧
        P.cup 2 2 x y ≠ 0 := by
  have acycG (X : TopRep.{0} ℚ_[p] G) (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) (n : ℕ) :
      Subsingleton (continuousCohomology (n + 1) X.coind₁) :=
    subsingleton_continuousCohomology_res_coind₁ (ContinuousMonoidHom.id G)
      Function.injective_id X hX n
  have hMc := continuous_coind₁_action M hM
  have hM₁ := continuous_coindQuot_action M hM
  have hM₂' := continuous_coindQuot_action M₂ hM₂
  have hM₀ := HochschildSerreMiddle.continuous_action₀ hM hi hf
  -- the sequence `0 → M₀ → C(G, M)ᴺ → (C(G, M) ⧸ M)ᴺ → W → 0`
  let φ : TopRep.res (f : G →* Q) M₀ ⟶ M.coind₁ := i ≫ coindι M
  let J : M₀ ⟶ invQ f hf M.coind₁ := toInvQ f hf φ
  let K : invQ f hf M.coind₁ ⟶ invQ f hf (coindQuot M) := invQMap f hf (coindπ M)
  have hJ : Topology.IsEmbedding J.hom := by
    have h : Topology.IsEmbedding ((Subtype.val : (invQ f hf M.coind₁).V → M.coind₁.V) ∘ J.hom) :=
      (isEmbedding_coindι M).comp (HochschildSerreMiddle.isEmbedding_incl hi)
    exact Topology.IsEmbedding.of_comp J.hom.continuous continuous_subtype_val h
  have hJK : Function.Exact J.hom K.hom := fun y ↦ by
    constructor
    · intro h
      obtain ⟨m, hm⟩ := (exact_coindι M (y : M.coind₁.V)).1 (congrArg Subtype.val h)
      obtain ⟨m₀, hm₀⟩ := hiN m fun n ↦ by
        have h1 : M.coind₁.ρ (j n) (y : M.coind₁.V) = (y : M.coind₁.V) :=
          y.2 ⟨j n, hjf.le ⟨n, rfl⟩⟩
        rw [← hm, ← TopRep.hom_comm_apply] at h1
        exact (isEmbedding_coindι M).injective h1
      exact ⟨m₀, Subtype.ext ((congrArg (coindι M).hom hm₀).trans hm)⟩
    · rintro ⟨m₀, rfl⟩
      exact Subtype.ext ((exact_coindι M).apply_apply_eq_zero (i.hom m₀))
  obtain ⟨E, hE⟩ := exists_edgeOneHom f hf j hjf hj hM W e he
  have hEs : Function.Surjective E.hom := fun w ↦ by
    obtain ⟨v, hv⟩ := (e.surjective.comp (edgeOne_surjective f hf j hjf hj hM)) w
    exact ⟨v, (hE v).trans hv⟩
  have hE0 (v) : E.hom v = 0 ↔ edgeOne f hf j hjf hM v = 0 := by
    rw [hE, LinearEquiv.map_eq_zero_iff]
  have hlift (S : Type) [TopologicalSpace S] (F : S → (invQ f hf (coindQuot M)).V)
      (hF : Continuous F) (h : ∀ s, E.hom (F s) = 0) :
      ∃ D : S → (invQ f hf M.coind₁).V, Continuous D ∧ ∀ s, K.hom (D s) = F s := by
    obtain ⟨D, hDc, hD⟩ := exists_lift_coind f hf j hjf hM S F hF fun s ↦ (hE0 _).1 (h s)
    exact ⟨D, hDc, fun s ↦ Subtype.ext (hD s)⟩
  have hYQ := continuous_invQ_action f hf M.coind₁ hMc
  have hZQ := continuous_invQ_action f hf (coindQuot M) hM₁
  -- `x` is the connecting image of the inflation of `x'`
  obtain ⟨x₁, hx₁⟩ := exists_isConnecting_left (ι := coindι M) (κ := coindπ M)
    (coindι_comp_coindπ M) (acycG M hM 1) x
  have hres {z' : continuousCohomology 1 (coindQuot M)} {z : continuousCohomology 2 M}
      (h : IsConnecting (coindι M) (coindπ M) z' z) : IsConnecting (resι j M) (resκ j M)
        (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) (coindQuot M))) 1 z')
        (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) M)) 2 z) :=
    h.map (ι' := resι j M) (κ' := resκ j M) j (𝟙 _) (𝟙 (TopRep.res (j : N →* G) M.coind₁)) (𝟙 _)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨x', hx'⟩ := exists_inflation_eq_of_restriction_eq_zero f hf j hjf (coindQuot M) hM₁ x₁
    (by
      have h := hres hx₁
      rw [show ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) M)) 2 x = 0 from hx] at h
      exact h.left_eq_zero (resι_comp_resκ j M)
        (subsingleton_continuousCohomology_res_coind₁ j hj M hM 0))
  change ContinuousCohomology.map f (invQι f hf (coindQuot M)) 1 x' = x₁ at hx'
  -- its image in `H¹(Q, W)` is not zero
  have ha : coeffMap E 1 x' ≠ 0 := fun h0 ↦ by
    obtain ⟨z, hz⟩ := exists_isConnecting_of_coeffMap_eq_zero J K E hM₀ hYQ hZQ hWc hJ hJK hlift
      hEs x' h0
    have h1 : IsConnecting (coindι M) (coindπ M) _ (ContinuousCohomology.map f i 2 z) :=
      hz.map (ι' := coindι M) (κ' := coindπ M) f i (invQι f hf M.coind₁)
        (invQι f hf (coindQuot M)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hx'] at h1
    exact hxi ⟨z, isConnecting_unique (cochainExact_coind M hM) h1 hx₁⟩
  obtain ⟨b, hb⟩ := hnd _ ha
  -- lift `b` to `y'`, and let `y` be the connecting image of its inflation
  have hbs : Function.Surjective (coeffMap E 1) := by
    obtain ⟨σ, hσ⟩ := E.hom.toContinuousLinearMap.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hEs)
    refine coeffMap_surjective J K E hYQ hZQ hWc hJ hJK hlift σ σ.continuous_of_finiteDimensional
      (LinearMap.congr_fun hσ) (fun y ↦ ?_) ?_ fun z hz hc ↦ ?_
    · exact (hE0 _).2 ((edgeOne_eq_zero_iff f hf j hjf hM _).2 ⟨y, rfl⟩)
    · have := acycG M hM 1
      exact (injective_inflation_two_of_subsingleton f hf j hjf M.coind₁ hMc
        (subsingleton_continuousCohomology_res_coind₁ j hj M hM 0)).subsingleton
    · have : ContinuousSMul Q M₀.V := ⟨hM₀⟩
      exact exists_continuous_coboundaryTwo_eq_of_padic hcdQ z hz hc
  obtain ⟨y', rfl⟩ := hbs b
  obtain ⟨y, hy⟩ := exists_isConnecting_right (cochainExact_coind M hM)
    (ContinuousCohomology.map f (invQι f hf (coindQuot M)) 1 y')
  refine ⟨y, ?_, fun h0 ↦ hb ?_⟩
  · have h := hres hy
    rw [restriction_inflation_eq_zero f hf j hjf hM₁] at h
    exact (eq_conn j hM h).trans (_root_.map_zero _)
  -- the product of `y'` and `x'` vanishes
  let T := invPairing f hf (invQ f hf (coindQuot M)) (invQι f hf (coindQuot M)) (shiftPairing P)
  have hT : T.cup 1 1 y' x' = 0 := by
    have hN₀ : Subsingleton (continuousCohomology 3 (TopRep.res (j : N →* G) M₂)) := by
      have : FiniteDimensional ℚ_[p] (TopRep.res (j : N →* G) M₂).V :=
        inferInstanceAs (FiniteDimensional ℚ_[p] M₂.V)
      have : T2Space (TopRep.res (j : N →* G) M₂).V := inferInstanceAs (T2Space M₂.V)
      exact subsingleton_three hcdN _
        (hM₂.comp ((j.continuous.comp continuous_fst).prodMk continuous_snd))
    have hN₁ := (cochainExact_res_coind j M₂ hM₂).subsingleton (m := 1) hN₀
      (subsingleton_continuousCohomology_res_coind₁ j hj M₂ hM₂ 1)
    have hN₂ := (cochainExact_res_coind j (coindQuot M₂) hM₂').subsingleton (m := 0) hN₁
      (subsingleton_continuousCohomology_res_coind₁ j hj (coindQuot M₂) hM₂' 0)
    refine injective_inflation_two_of_subsingleton f hf j hjf _
      (continuous_coindQuot_action _ hM₂') hN₂ (Eq.trans ?_ (_root_.map_zero _).symm)
    refine (T.cup_map (shiftPairing P) f (invQι f hf (coindQuot M)) (invQι f hf (coindQuot M))
      (invQι f hf (coindQuot (coindQuot M₂))) (fun _ _ ↦ rfl) 1 1 y' x').trans ?_
    rw [hx']
    exact cup_shiftPairing_eq_zero hM₂ P hx₁ hy h0
  -- and so does its image under the edge maps
  obtain ⟨E₂, hE₂⟩ := exists_edgeTwoHom f hf j hjf hj hM₂ W₂ (e₂.trans (LinearEquiv.neg ℚ_[p]))
    fun g α hα z ↦ by
      change -e₂ _ = W₂.ρ (f g) (-e₂ z)
      rw [he₂, _root_.map_neg]
  have hc := T.cup_coeffMap B.flip E E E₂ (fun u v ↦ by
    refine (hE₂ _).trans ?_
    change -e₂ _ = B.bil (E.hom v) (E.hom u)
    rw [edgeTwo_shiftPairing f hf j hjf hM hM₂ P u v (T.bil u v) rfl, _root_.map_neg, neg_neg, hB,
      hE, hE]) 1 1 y' x'
  rw [hT, _root_.map_zero] at hc
  exact cup_eq_zero_of_flip B hc.symm

end Main

end SectionConjecture.Standard.MiddleCup
