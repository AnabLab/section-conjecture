import SectionConjecture.Foundations.DegreeZeroClass
import SectionConjecture.Standard.HochschildSerreEdgeRational
import SectionConjecture.Standard.HochschildSerreMiddleRational.Assembly

/-!
# The edge maps `(C(G, X) ⧸ X)ᴺ → H¹(N, X)` and `(X₂)ᴺ → H²(N, X)`

Let `1 → N → G → Q → 1` be an extension of profinite groups and `X` a continuous representation of
`G`. Write `X₁ = C(G, X) ⧸ X` and `X₂ = (X₁)₁`. The sequence `X → C(G, X) → X₁` stays exact on
homogeneous cochains of `N`, so it has connecting maps `Hⁿ(N, X₁) → Hⁿ⁺¹(N, X)` (`conn`). Composed
with the class of an invariant vector they give the edge maps

* `edgeOne : X₁ᴺ → H¹(N, X)`, onto, with kernel the image of `C(G, X)ᴺ`;
* `edgeTwo : X₂ᴺ → H²(N, X)`, onto, with kernel the image of `C(G, X₁)ᴺ`.

They take the action of `g ∈ G` on invariants to the conjugation action (`edgeOne_smul`,
`edgeTwo_smul`). For `X` finite dimensional over `ℚ_p` with `H¹(N, X) ≅ W` and `H²(N, X) ≅ W₂`
finite dimensional representations of `Q`, they are continuous by the open mapping theorem, and so
morphisms of topological representations of `Q` (`exists_edgeOneHom`, `exists_edgeTwoHom`).
-/

namespace SectionConjecture.Standard.MiddleCup

open CategoryTheory TauCeti _root_.ContinuousCohomology TauCeti.ContinuousCohomology
open SectionConjecture.Foundations SectionConjecture.Foundations.ContinuousCoinduction
open TauCeti.ContinuousCohomology (coeffMap degreeZeroClass)

section Unique

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : TopRep.{0} k G} {ι : X ⟶ Y} {κ : Y ⟶ Z}

/-- The connecting relation is a function of `z'`, if the sequence is exact on cochains. -/
theorem isConnecting_unique (he : CochainExact ι κ) {n : ℕ}
    {z' : continuousCohomology n Z} {z₁ z₂ : continuousCohomology (n + 1) X}
    (h₁ : IsConnecting ι κ z' z₁) (h₂ : IsConnecting ι κ z' z₂) : z₁ = z₂ := by
  have h := h₁.sub_smul h₂ 1
  rw [one_smul, one_smul, sub_self] at h
  rw [← sub_eq_zero]
  exact h.right_eq_zero he

end Unique

section Restricted

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {N : Type} [Group N] [TopologicalSpace N] (j : N →ₜ* G)

/-- The restriction to `N` of the unit `X → C(G, X)`. -/
abbrev resι (X : TopRep.{0} k G) :
    TopRep.res (j : N →* G) X ⟶ TopRep.res (j : N →* G) X.coind₁ :=
  (TopRep.resFunctor (j : N →* G)).map (coindι X)

/-- The restriction to `N` of the projection `C(G, X) → C(G, X) ⧸ X`. -/
abbrev resκ (X : TopRep.{0} k G) :
    TopRep.res (j : N →* G) X.coind₁ ⟶ TopRep.res (j : N →* G) (coindQuot X) :=
  (TopRep.resFunctor (j : N →* G)).map (coindπ X)

/-- The composite `X → C(G, X) → C(G, X) ⧸ X` vanishes over `N`. -/
theorem resι_comp_resκ (X : TopRep.{0} k G) : resι j X ≫ resκ j X = 0 := by
  ext v
  exact (exact_coindι X).apply_apply_eq_zero v

end Restricted

section Connecting

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
  (j : N →ₜ* G) {X : TopRep.{0} k G} (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)

include hX in
/-- `isConnecting_unique` for `X → C(G, X) → C(G, X) ⧸ X` over `N`. -/
theorem res_unique {n : ℕ} {z' : continuousCohomology n (TopRep.res (j : N →* G) (coindQuot X))}
    {z₁ z₂ : continuousCohomology (n + 1) (TopRep.res (j : N →* G) X)}
    (h₁ : IsConnecting (resι j X) (resκ j X) z' z₁)
    (h₂ : IsConnecting (resι j X) (resκ j X) z' z₂) : z₁ = z₂ :=
  isConnecting_unique (cochainExact_res_coind j X hX) h₁ h₂

include hX in
/-- Every class of `C(G, X) ⧸ X` over `N` has a connecting image. -/
theorem res_exists {n : ℕ} (z' : continuousCohomology n (TopRep.res (j : N →* G) (coindQuot X))) :
    ∃ z, IsConnecting (resι j X) (resκ j X) z' z :=
  exists_isConnecting_right (cochainExact_res_coind j X hX) z'

/-- The connecting map `Hⁿ(N, C(G, X) ⧸ X) → Hⁿ⁺¹(N, X)`. -/
noncomputable def conn (n : ℕ) :
    continuousCohomology n (TopRep.res (j : N →* G) (coindQuot X)) →ₗ[k]
      continuousCohomology (n + 1) (TopRep.res (j : N →* G) X) where
  toFun z' := (res_exists j hX z').choose
  map_add' z₁ z₂ := by
    refine res_unique j hX (res_exists j hX _).choose_spec ?_
    have := (res_exists j hX z₁).choose_spec.sub_smul (res_exists j hX z₂).choose_spec (-1)
    rwa [neg_one_smul, neg_one_smul, sub_neg_eq_add, sub_neg_eq_add] at this
  map_smul' r z := by
    refine res_unique j hX (res_exists j hX _).choose_spec ?_
    have := (res_exists j hX 0).choose_spec.sub_smul (res_exists j hX z).choose_spec (-r)
    have hz := (res_exists j hX (n := n) 0).choose_spec
    have h0 := hz.sub_smul hz 1
    rw [one_smul, one_smul, sub_self, sub_self] at h0
    rw [res_unique j hX hz h0] at this
    rwa [neg_smul, neg_smul, zero_sub, zero_sub, neg_neg, neg_neg] at this

/-- `conn` is connecting. -/
theorem isConnecting_conn {n : ℕ}
    (z' : continuousCohomology n (TopRep.res (j : N →* G) (coindQuot X))) :
    IsConnecting (resι j X) (resκ j X) z' (conn j hX n z') :=
  (res_exists j hX z').choose_spec

/-- A related class is the connecting image. -/
theorem eq_conn {n : ℕ} {z' : continuousCohomology n (TopRep.res (j : N →* G) (coindQuot X))}
    {z : continuousCohomology (n + 1) (TopRep.res (j : N →* G) X)}
    (h : IsConnecting (resι j X) (resκ j X) z' z) : z = conn j hX n z' :=
  res_unique j hX h (isConnecting_conn j hX z')

/-- `conn` commutes with the conjugation action. -/
theorem conn_conjAction (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g) {n : ℕ}
    (z' : continuousCohomology n (TopRep.res (j : N →* G) (coindQuot X))) :
    conn j hX n (conjAction j (coindQuot X) g α hα n z') =
      conjAction j X g α hα (n + 1) (conn j hX n z') :=
  (eq_conn j hX (IsConnecting.map (ι := resι j X) (κ := resκ j X) (ι' := resι j X)
    (κ' := resκ j X) α (conjResHom j X g α hα) (conjResHom j X.coind₁ g α hα)
    (conjResHom j (coindQuot X) g α hα)
    (by exact fun x ↦ (TopRep.hom_comm_apply (coindι X) g x).symm)
    (by exact fun x ↦ (TopRep.hom_comm_apply (coindπ X) g x).symm)
    (isConnecting_conn j hX z'))).symm

end Connecting

section Edge

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q]
  [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G)
  (hjf : (j : N →* G).range = (f : G →* Q).ker)

include hjf in
omit [IsTopologicalGroup G] [IsTopologicalGroup N] in
/-- Vectors invariant under `ker f` are invariant under `N`. -/
theorem invQ_res (X : TopRep.{0} k G) (v : (invQ f hf X).V) (n : N) :
    (TopRep.res (j : N →* G) X).ρ n (v : X.V) = (v : X.V) :=
  v.2 ⟨j n, hjf.le ⟨n, rfl⟩⟩

/-- The class in `H⁰(N, X)` of a vector invariant under `ker f`. -/
noncomputable def invClass (X : TopRep.{0} k G) :
    (invQ f hf X).V →ₗ[k] continuousCohomology 0 (TopRep.res (j : N →* G) X) where
  toFun v := degreeZeroClass (TopRep.res (j : N →* G) X) v (invQ_res f hf j hjf X v)
  map_add' v w := by
    rw [degreeZeroClass, degreeZeroClass, degreeZeroClass, ← _root_.map_add]
    rfl
  map_smul' r v := by
    rw [degreeZeroClass, degreeZeroClass, RingHom.id_apply, ← _root_.map_smul]
    rfl

omit [IsTopologicalGroup G] in
/-- Values of `invClass`. -/
theorem invClass_apply (X : TopRep.{0} k G) (v : (invQ f hf X).V) : invClass f hf j hjf X v =
    degreeZeroClass (TopRep.res (j : N →* G) X) v (invQ_res f hf j hjf X v) := rfl

omit [IsTopologicalGroup G] in
/-- Every class in `H⁰(N, X)` is the class of a vector invariant under `ker f`. -/
theorem invClass_surjective (X : TopRep.{0} k G) :
    Function.Surjective (invClass f hf j hjf X) := fun z ↦ by
  obtain ⟨u, hu, rfl⟩ := TauCeti.ContinuousCohomology.exists_degreeZeroClass_eq z
  refine ⟨⟨u, fun s ↦ ?_⟩, rfl⟩
  obtain ⟨n, hn⟩ := MonoidHom.mem_range.1 (hjf.ge s.2)
  change X.ρ s u = u
  rw [← hn]
  exact hu n

omit [IsTopologicalGroup G] in
/-- `invClass` takes the action of `f g` to conjugation by `g`. -/
theorem invClass_smul (X : TopRep.{0} k G) (g : G) (α : N →ₜ* N)
    (hα : ∀ n, j (α n) = g⁻¹ * j n * g) (v : (invQ f hf X).V) :
    invClass f hf j hjf X ((invQ f hf X).ρ (f g) v) =
      conjAction j X g α hα 0 (invClass f hf j hjf X v) := by
  refine Eq.trans ?_ (TauCeti.ContinuousCohomology.map_degreeZeroClass α (conjResHom j X g α hα)
    (v : X.V) (invQ_res f hf j hjf X v)).symm
  rw [invClass_apply]
  congr 1
  exact invRep_apply f hf X g v

variable [LocallyCompactSpace G] [LocallyCompactSpace N]
  {X : TopRep.{0} k G} (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)

/-- The edge map `(C(G, X) ⧸ X)ᴺ → H¹(N, X)`. -/
noncomputable def edgeOne :
    (invQ f hf (coindQuot X)).V →ₗ[k] continuousCohomology 1 (TopRep.res (j : N →* G) X) :=
  conn j hX 0 ∘ₗ invClass f hf j hjf (coindQuot X)

/-- The edge map `(X₂)ᴺ → H²(N, X)`, for `X₂ = (X₁)₁` and `X₁ = C(G, X) ⧸ X`. -/
noncomputable def edgeTwo : (invQ f hf (coindQuot (coindQuot X))).V →ₗ[k]
    continuousCohomology (1 + 1) (TopRep.res (j : N →* G) X) :=
  conn j hX 1 ∘ₗ edgeOne f hf j hjf (continuous_coindQuot_action X hX)

/-- `edgeOne` is equivariant. -/
theorem edgeOne_smul (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
    (v : (invQ f hf (coindQuot X)).V) :
    edgeOne f hf j hjf hX ((invQ f hf (coindQuot X)).ρ (f g) v) =
      conjAction j X g α hα 1 (edgeOne f hf j hjf hX v) := by
  refine (congrArg (conn j hX 0) (invClass_smul f hf j hjf (coindQuot X) g α hα v)).trans ?_
  exact conn_conjAction j hX g α hα _

/-- `edgeTwo` is equivariant. -/
theorem edgeTwo_smul (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
    (v : (invQ f hf (coindQuot (coindQuot X))).V) :
    edgeTwo f hf j hjf hX ((invQ f hf (coindQuot (coindQuot X))).ρ (f g) v) =
      conjAction j X g α hα (1 + 1) (edgeTwo f hf j hjf hX v) := by
  refine (congrArg (conn j hX 1) (edgeOne_smul f hf j hjf _ g α hα v)).trans ?_
  exact conn_conjAction j hX g α hα _

/-- The kernel of `edgeOne` is the image of `C(G, X)ᴺ`. -/
theorem edgeOne_eq_zero_iff (v : (invQ f hf (coindQuot X)).V) :
    edgeOne f hf j hjf hX v = 0 ↔
      ∃ u : (invQ f hf X.coind₁).V, (coindπ X).hom (u : X.coind₁.V) = v := by
  constructor
  · intro h
    have h1 := isConnecting_conn j hX (invClass f hf j hjf (coindQuot X) v)
    rw [show conn j hX 0 (invClass f hf j hjf (coindQuot X) v) = 0 from h] at h1
    obtain ⟨y, hy⟩ := h1.exists_coeffMap_eq (resι_comp_resκ j X)
    obtain ⟨u, hu, huv⟩ := exists_eq_of_degreeZeroClass_eq_coeffMap (resκ j X)
      (hv := invQ_res f hf j hjf _ v) hy
    refine ⟨⟨u, fun s ↦ ?_⟩, huv⟩
    obtain ⟨n, hn⟩ := MonoidHom.mem_range.1 (hjf.ge s.2)
    change X.coind₁.ρ s u = u
    rw [← hn]
    exact hu n
  · rintro ⟨u, hu⟩
    have e : coeffMap (resκ j X) 0 (invClass f hf j hjf X.coind₁ u) =
        invClass f hf j hjf (coindQuot X) v := by
      refine (TauCeti.ContinuousCohomology.map_degreeZeroClass
        (X := TopRep.res (j : N →* G) X.coind₁) (ContinuousMonoidHom.id N) (resκ j X)
        (u : X.coind₁.V) (invQ_res f hf j hjf X.coind₁ u)).trans ?_
      rw [invClass_apply]
      congr 1
    have h1 := isConnecting_conn j hX (invClass f hf j hjf (coindQuot X) v)
    rw [← e] at h1
    refine Eq.trans ?_ (h1.right_eq_zero_of_coeffMap (cochainExact_res_coind j X hX))
    rw [e]
    rfl

end Edge

section Profinite

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q]
  [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G)
  (hjf : (j : N →* G).range = (f : G →* Q).ker)
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [CompactSpace N]
  [LocallyCompactSpace N] (hj : Function.Injective j)
  {X : TopRep.{0} k G} (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)

include hj

omit [LocallyCompactSpace N] in
/-- `C(G, X)` is acyclic for `N`, so the connecting maps are onto. -/
theorem conn_surjective [LocallyCompactSpace N] (n : ℕ) : Function.Surjective (conn j hX n) := by
  intro z
  obtain ⟨z', hz'⟩ := exists_isConnecting_left (resι_comp_resκ j X)
    (subsingleton_continuousCohomology_res_coind₁ j hj X hX n) z
  exact ⟨z', (eq_conn j hX hz').symm⟩

/-- The connecting maps are injective in positive degrees. -/
theorem eq_zero_of_conn_eq_zero {n : ℕ}
    {z : continuousCohomology (n + 1) (TopRep.res (j : N →* G) (coindQuot X))}
    (h : conn j hX (n + 1) z = 0) : z = 0 := by
  have h1 := isConnecting_conn j hX z
  rw [h] at h1
  exact h1.left_eq_zero (resι_comp_resκ j X)
    (subsingleton_continuousCohomology_res_coind₁ j hj X hX n)

/-- `edgeOne` is onto. -/
theorem edgeOne_surjective : Function.Surjective (edgeOne f hf j hjf hX) :=
  (conn_surjective j hj hX 0).comp (invClass_surjective f hf j hjf _)

/-- `edgeTwo` is onto. -/
theorem edgeTwo_surjective : Function.Surjective (edgeTwo f hf j hjf hX) :=
  (conn_surjective j hj hX 1).comp (edgeOne_surjective f hf j hjf hj _)

/-- The kernel of `edgeTwo` is the image of `C(G, X₁)ᴺ`. -/
theorem edgeTwo_eq_zero_iff (v : (invQ f hf (coindQuot (coindQuot X))).V) :
    edgeTwo f hf j hjf hX v = 0 ↔ ∃ u : (invQ f hf (coindQuot X).coind₁).V,
      (coindπ (coindQuot X)).hom (u : (coindQuot X).coind₁.V) = v := by
  rw [← edgeOne_eq_zero_iff f hf j hjf (continuous_coindQuot_action X hX)]
  refine ⟨fun h ↦ eq_zero_of_conn_eq_zero j hj hX h, fun h ↦ ?_⟩
  exact (congrArg (conn j hX 1) h).trans (map_zero _)

end Profinite

section Continuity

/-- Let `T : U → V` be a continuous linear map of Banach spaces and `L` a linear map from `V` onto a
finite dimensional space whose kernel is the image of `T`. Then `L` is continuous. -/
theorem continuous_of_ker_eq_range {K U V W : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [NormedAddCommGroup U] [NormedSpace K U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace K V] [CompleteSpace V] [AddCommGroup W] [Module K W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul K W] [T2Space W]
    [FiniteDimensional K W] (T : U →L[K] V) (L : V →ₗ[K] W) (hL : Function.Surjective L)
    (h : ∀ v, L v = 0 ↔ ∃ u, T u = v) : Continuous L := by
  let e : W ≃L[K] (Fin (Module.finrank K W) → K) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨σ, hσ⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hL)
  let σ' : (Fin (Module.finrank K W) → K) →L[K] V :=
    LinearMap.toContinuousLinearMap (σ ∘ₗ e.symm.toLinearEquiv.toLinearMap)
  have hσ' (x) : L (σ' x) = e.symm x := LinearMap.congr_fun hσ (e.symm x)
  let S := T.coprod σ'
  have hLS (x) : L (S x) = e.symm x.2 := by
    rw [ContinuousLinearMap.coprod_apply, _root_.map_add, (h _).2 ⟨_, rfl⟩, zero_add, hσ']
  have hS : Function.Surjective S := fun v ↦ by
    obtain ⟨u, hu⟩ := (h (v - σ' (e (L v)))).1 (by
      rw [map_sub, hσ', ContinuousLinearEquiv.symm_apply_apply, sub_self])
    exact ⟨(u, e (L v)), by rw [ContinuousLinearMap.coprod_apply, hu, sub_add_cancel]⟩
  refine ((ContinuousLinearMap.isOpenMap S hS).isQuotientMap S.continuous hS).continuous_iff.2 ?_
  exact (e.symm.continuous.comp continuous_snd).congr fun x ↦ (hLS x).symm

variable {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group Q] [TopologicalSpace Q] (f : G →ₜ* Q) (hf : Function.Surjective f)
  {p : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W] [Module ℚ_[p] W]
  [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℚ_[p] W] [T2Space W]
  [FiniteDimensional ℚ_[p] W]

/-- `continuous_of_ker_eq_range` for the map `C(G, E)ᴺ → (C(G, E) ⧸ E)ᴺ`, `E` a Banach
representation of `G`. -/
theorem continuous_of_ker_eq_range_coindπ {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    [CompleteSpace E] (ρE : ContRepresentation ℚ_[p] G E)
    (L : (invQ f hf (coindQuot (TopRep.of ρE))).V →ₗ[ℚ_[p]] W) (hL : Function.Surjective L)
    (h : ∀ v, L v = 0 ↔ ∃ u : (invQ f hf (TopRep.of ρE).coind₁).V,
      (coindπ (TopRep.of ρE)).hom (u : (TopRep.of ρE).coind₁.V) = v) : Continuous L := by
  have : IsClosed (LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E)) :
      Set C(G, E)) := isClosed_range_coind₁ι ρE
  have hclosed (X : TopRep.{0} ℚ_[p] G) [T2Space X.V] :
      IsClosed ((X.ρ.restrict (f : G →* Q).ker.subtype).invariants : Set X.V) := by
    have : ((X.ρ.restrict (f : G →* Q).ker.subtype).invariants : Set X.V) =
        ⋂ s : (f : G →* Q).ker, {v | X.ρ s v = v} := by
      ext v
      simp only [SetLike.mem_coe, ContRepresentation.mem_invariants, Set.mem_iInter]
      rfl
    rw [this]
    exact isClosed_iInter fun s ↦ isClosed_eq (X.ρ s).continuous continuous_id
  let V₁ : Submodule ℚ_[p] (C(G, E) ⧸
      LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E))) :=
    ((coindQuot (TopRep.of ρE)).ρ.restrict (f : G →* Q).ker.subtype).invariants
  let U₁ : Submodule ℚ_[p] C(G, E) :=
    ((TopRep.of ρE).coind₁.ρ.restrict (f : G →* Q).ker.subtype).invariants
  have hV : CompleteSpace V₁ := by
    have : T2Space (coindQuot (TopRep.of ρE)).V := inferInstanceAs (T2Space (C(G, E) ⧸
      LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E))))
    exact (hclosed (coindQuot (TopRep.of ρE))).completeSpace_coe
  have hU : CompleteSpace U₁ := by
    have : T2Space (TopRep.of ρE).coind₁.V := inferInstanceAs (T2Space C(G, E))
    exact (hclosed (TopRep.of ρE).coind₁).completeSpace_coe
  have hmem (u : U₁) : (coindπ (TopRep.of ρE)).hom (u : C(G, E)) ∈ V₁ := fun s ↦ by
    change (coindQuot (TopRep.of ρE)).ρ s _ = _
    rw [← TopRep.hom_comm_apply]
    exact congrArg _ (u.2 s)
  let T : U₁ →L[ℚ_[p]] V₁ :=
    ((coindπ (TopRep.of ρE)).hom.toContinuousLinearMap.comp U₁.subtypeL).codRestrict V₁ hmem
  refine continuous_of_ker_eq_range (K := ℚ_[p]) (U := U₁) (V := V₁) T L hL fun v ↦ ?_
  exact (h v).trans ⟨fun ⟨u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, congrArg Subtype.val hu⟩⟩

end Continuity

section Norm

/-- The norm `‖e v‖` on `V`, for `e` a linear embedding in a normed space, with the given topology
of `V`. -/
@[reducible]
noncomputable def normOfEmbedding {K V F : Type} [Ring K] [AddCommGroup V] [Module K V]
    [t : TopologicalSpace V] [NormedAddCommGroup F] [Module K F] (e : V →ₗ[K] F)
    (he : Topology.IsEmbedding e) : NormedAddCommGroup V where
  toMetricSpace := (MetricSpace.induced e he.injective inferInstance).replaceTopology
    he.isInducing.eq_induced
  norm v := ‖e v‖
  dist_eq x y := by
    change dist (e x) (e y) = ‖e (-x + y)‖
    rw [dist_eq_norm_neg_add, _root_.map_add, _root_.map_neg]

/-- A finite dimensional Hausdorff space is `Kⁿ`. -/
theorem exists_equiv_fin {K : Type} [NontriviallyNormedField K] [CompleteSpace K] (V : Type)
    [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul K V] [T2Space V] [FiniteDimensional K V] :
    ∃ n : ℕ, Nonempty (V ≃L[K] (Fin n → K)) :=
  ⟨Module.finrank K V, ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩⟩

end Norm

section Hom

variable {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q]
  [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G)
  (hjf : (j : N →* G).range = (f : G →* Q).ker)
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [CompactSpace N]
  [LocallyCompactSpace N] (hj : Function.Injective j) {p : ℕ} [Fact p.Prime]
  {X : TopRep.{0} ℚ_[p] G} [FiniteDimensional ℚ_[p] X.V] [T2Space X.V]
  (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)
  (W : TopRep.{0} ℚ_[p] Q) [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]

include hj

/-- `edgeOne`, followed by an isomorphism with a finite dimensional space, is continuous. -/
theorem continuous_edgeOne
    (e : continuousCohomology 1 (TopRep.res (j : N →* G) X) ≃ₗ[ℚ_[p]] W.V) :
    Continuous (e.toLinearMap ∘ₗ edgeOne f hf j hjf hX) := by
  obtain ⟨n, ⟨φ⟩⟩ := exists_equiv_fin (K := ℚ_[p]) X.V
  let := normOfEmbedding φ.toLinearMap φ.toHomeomorph.isEmbedding
  let : NormedSpace ℚ_[p] X.V := ⟨fun r v ↦ by
    change ‖φ (r • v)‖ ≤ ‖r‖ * ‖φ v‖
    rw [_root_.map_smul, norm_smul]⟩
  have : CompleteSpace X.V := FiniteDimensional.complete ℚ_[p] X.V
  refine continuous_of_ker_eq_range_coindπ (E := X.V) f hf X.ρ _
    (e.surjective.comp (edgeOne_surjective f hf j hjf hj hX)) fun v ↦ ?_
  exact (e.map_eq_zero_iff).trans (edgeOne_eq_zero_iff f hf j hjf hX v)

omit [FiniteDimensional ℚ_[p] X.V] [T2Space X.V] in
/-- `continuous_edgeTwo` for Banach representations. -/
theorem continuous_edgeTwo_banach {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    [CompleteSpace E] (ρE : ContRepresentation ℚ_[p] G E)
    (hE : Continuous fun x : G × E ↦ ρE x.1 x.2)
    (e : continuousCohomology (1 + 1) (TopRep.res (j : N →* G) (TopRep.of ρE)) ≃ₗ[ℚ_[p]] W.V) :
    Continuous (e.toLinearMap ∘ₗ edgeTwo f hf j hjf (X := TopRep.of ρE) hE) := by
  have : IsClosed (LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E)) :
      Set C(G, E)) := isClosed_range_coind₁ι ρE
  refine continuous_of_ker_eq_range_coindπ (E := C(G, E) ⧸
    LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E))) f hf
    (coindQuot (TopRep.of ρE)).ρ _
    (e.surjective.comp (edgeTwo_surjective f hf j hjf hj (X := TopRep.of ρE) hE)) fun v ↦ ?_
  exact (e.map_eq_zero_iff).trans (edgeTwo_eq_zero_iff f hf j hjf hj (X := TopRep.of ρE) hE v)

/-- `edgeTwo`, followed by an isomorphism with a finite dimensional space, is continuous. -/
theorem continuous_edgeTwo
    (e : continuousCohomology (1 + 1) (TopRep.res (j : N →* G) X) ≃ₗ[ℚ_[p]] W.V) :
    Continuous (e.toLinearMap ∘ₗ edgeTwo f hf j hjf hX) := by
  obtain ⟨n, ⟨φ⟩⟩ := exists_equiv_fin (K := ℚ_[p]) X.V
  let := normOfEmbedding φ.toLinearMap φ.toHomeomorph.isEmbedding
  let : NormedSpace ℚ_[p] X.V := ⟨fun r v ↦ by
    change ‖φ (r • v)‖ ≤ ‖r‖ * ‖φ v‖
    rw [_root_.map_smul, norm_smul]⟩
  have : CompleteSpace X.V := FiniteDimensional.complete ℚ_[p] X.V
  exact continuous_edgeTwo_banach (E := X.V) f hf j hjf hj W X.ρ hX e

/-- **The first edge map as a morphism** `(C(G, X) ⧸ X)ᴺ → W` of representations of `Q`, for
`H¹(N, X) ≅ W`. -/
theorem exists_edgeOneHom
    (e : continuousCohomology 1 (TopRep.res (j : N →* G) X) ≃ₗ[ℚ_[p]] W.V)
    (he : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology 1 (TopRep.res (j : N →* G) X)),
      e ((conjAction j X g α hα 1).hom x) = W.ρ (f g) (e x)) :
    ∃ E : invQ f hf (coindQuot X) ⟶ W, ∀ v, E.hom v = e (edgeOne f hf j hjf hX v) := by
  refine ⟨TopRep.ofHom ⟨⟨_, continuous_edgeOne f hf j hjf hj hX W e⟩, fun q ↦
    ContinuousLinearMap.ext fun v ↦ ?_⟩, fun v ↦ rfl⟩
  obtain ⟨g, rfl⟩ := hf q
  have hje : Topology.IsEmbedding j := (j.continuous.isClosedEmbedding hj).isEmbedding
  refine Eq.trans ?_ (he g (conjKer hje hjf g) (conjKer_spec hje hjf g) _)
  exact congrArg e (edgeOne_smul f hf j hjf hX g _ (conjKer_spec hje hjf g) v)

/-- **The second edge map as a morphism** `(X₂)ᴺ → W` of representations of `Q`, for
`H²(N, X) ≅ W`. -/
theorem exists_edgeTwoHom
    (e : continuousCohomology (1 + 1) (TopRep.res (j : N →* G) X) ≃ₗ[ℚ_[p]] W.V)
    (he : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology (1 + 1) (TopRep.res (j : N →* G) X)),
      e ((conjAction j X g α hα (1 + 1)).hom x) = W.ρ (f g) (e x)) :
    ∃ E : invQ f hf (coindQuot (coindQuot X)) ⟶ W,
      ∀ v, E.hom v = e (edgeTwo f hf j hjf hX v) := by
  refine ⟨TopRep.ofHom ⟨⟨_, continuous_edgeTwo f hf j hjf hj hX W e⟩, fun q ↦
    ContinuousLinearMap.ext fun v ↦ ?_⟩, fun v ↦ rfl⟩
  obtain ⟨g, rfl⟩ := hf q
  have hje : Topology.IsEmbedding j := (j.continuous.isClosedEmbedding hj).isEmbedding
  refine Eq.trans ?_ (he g (conjKer hje hjf g) (conjKer_spec hje hjf g) _)
  exact congrArg e (edgeTwo_smul f hf j hjf hX g _ (conjKer_spec hje hjf g) v)

end Hom

end SectionConjecture.Standard.MiddleCup
