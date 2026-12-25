import SectionConjecture.Foundations.PadicBanachLift
import SectionConjecture.Standard.HochschildSerreMiddleCup.Edge
import SectionConjecture.Standard.InflationRestrictionOne

/-!
# The top corner of the Hochschild–Serre spectral sequence, by dimension shifting

Let `1 → N → G → Q → 1` be an extension of profinite groups with `cd_p N ≤ 2` and `cd_p Q ≤ 2`,
and `M` a finite dimensional continuous `ℚ_p`-representation of `G`. This file proves
`H⁴(G, M) ≅ H²(Q, H²(N, M))` (`nonempty_linearEquiv_top`) without the spectral sequence. Write
`X₁ = C(G, X) ⧸ X` for a representation `X`, and `M₂ = (M₁)₁`. All the coefficients are `p`-adic
Banach representations (`IsPadicBanach`), and cochains lift along surjections of these.

* `C(G, X)` is acyclic for `G` and for `N`. So `H²(G, M₂) ≅ H³(G, M₁) ≅ H⁴(G, M)`, and
  `Hᵇ(N, M₂) ≅ Hᵇ⁺²(N, M) = 0` for `b ≥ 1`.
* So inflation `H²(Q, M₂ᴺ) → H²(G, M₂)` is bijective. It is injective as `H¹(N, M₂) = 0`, and
  onto by a further shift and inflation–restriction in degree one (`inflation_two_surjective`).
* The edge map `M₂ᴺ → H²(N, M) ≅ W` is onto with kernel `K` the image of `C(G, M₁)ᴺ`. Now
  `H³(Q, K) = 0` as `cd_p Q ≤ 2`, and `H²(Q, K)` embeds in `H³(Q, M₁ᴺ) = 0`, because
  `H²(Q, C(G, M₁)ᴺ) = 0`. So `H²(Q, M₂ᴺ) ≅ H²(Q, W)` (`coeffMap_two_bijective`,
  `coeffMap_edge_bijective`).
-/

namespace SectionConjecture.Standard.TopCorner

open CategoryTheory TauCeti _root_.ContinuousCohomology
open SectionConjecture.Foundations SectionConjecture.Foundations.ContinuousCoinduction
open SectionConjecture.Foundations.CornerShift SectionConjecture.Standard.MiddleCup
open TauCeti.ContinuousCohomology (coeffMap)

section Exact

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : TopRep.{0} k G} {ι : X ⟶ Y} {κ : Y ⟶ Z}

/-- Exactness of `Hⁿ⁺¹(G, X) → Hⁿ⁺¹(G, Y) → Hⁿ⁺¹(G, Z)`, if `n`-cochains lift along `Y → Z`. -/
theorem exists_coeffMap_eq_of_coeffMap_eq_zero (hι : Topology.IsEmbedding ι.hom)
    (hex : Function.Exact ι.hom κ.hom) {n : ℕ}
    (hsurj : Function.Surjective ((cochainsMap (X := Y) (ContinuousMonoidHom.id G) κ).f n).hom)
    (y : continuousCohomology (n + 1) Y) (hy : coeffMap κ (n + 1) y = 0) :
    ∃ x : continuousCohomology (n + 1) X, coeffMap ι (n + 1) x = y := by
  obtain ⟨c, rfl⟩ := (TopRep.homogeneousCochains Y).homologyπ_surjective (n + 1) y
  obtain ⟨η, hη⟩ := exists_d_eq_iCycles_of_π_eq_zero _ ((coeffMap_π κ (n + 1) c).symm.trans hy)
  rw [iCycles_cocyclesMap_id] at hη
  obtain ⟨l, hl⟩ := hsurj η
  obtain ⟨u, hu⟩ := (TauCeti.ContinuousCohomology.cochainsMap_id_f_exact hι hex (n + 1)
    ((TopRep.homogeneousCochains Y).iCycles (n + 1) c -
      ((TopRep.homogeneousCochains Y).d n (n + 1)).hom l)).1 (by
    refine (_root_.map_sub _ _ _).trans (sub_eq_zero.2 ?_)
    refine hη.symm.trans ((congrArg _ hl.symm).trans ?_)
    exact d_cochainsMap_id κ n (n + 1) l)
  obtain ⟨x, hx⟩ := exists_iCycles_eq u (by
    apply TauCeti.ContinuousCohomology.cochainsMap_f_injective (ContinuousMonoidHom.id G) ι
      Function.surjective_id hι.injective (n + 1 + 1)
    rw [← d_cochainsMap_id, _root_.map_zero]
    refine (congrArg ((TopRep.homogeneousCochains Y).d (n + 1) (n + 1 + 1)).hom hu).trans ?_
    rw [map_sub, cochain_d_d, sub_zero]
    exact HomologicalComplex.d_iCycles_apply _ _ _)
  refine ⟨π X (n + 1) x, (coeffMap_π ι (n + 1) x).trans ?_⟩
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← _root_.map_sub]
  refine π_eq_zero_of_d_eq_iCycles _ l ?_
  rw [_root_.map_sub, iCycles_cocyclesMap_id, hx]
  refine Eq.trans ?_ (congrArg (_ - ·) hu.symm)
  exact (sub_sub_cancel _ _).symm

end Exact

section Invariants

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] (f : G →ₜ* Q) (hf : Function.Surjective f)
  {X Y Z : TopRep.{0} k G}

/-- The map `Xᴺ → Yᴺ` of representations of `Q` induced by `X → Y`. -/
noncomputable def invQMap (g : X ⟶ Y) : invQ f hf X ⟶ invQ f hf Y :=
  TopRep.ofHom
    { toContinuousLinearMap := (g.hom.toContinuousLinearMap.comp
        (X.ρ.restrict (f : G →* Q).ker.subtype).invariants.subtypeL).codRestrict
        (Y.ρ.restrict (f : G →* Q).ker.subtype).invariants (fun v s ↦ by
          change Y.ρ s (g.hom (v : X.V)) = g.hom (v : X.V)
          rw [← TopRep.hom_comm_apply]
          exact congrArg g.hom (v.2 s))
      isIntertwining' q := by
        obtain ⟨a, rfl⟩ := hf q
        refine ContinuousLinearMap.ext fun v ↦ Subtype.ext ?_
        refine (congrArg g.hom (invRep_apply f hf X a v)).trans ?_
        refine (TopRep.hom_comm_apply g a (v : X.V)).trans ?_
        exact (invRep_apply f hf Y a ⟨g.hom (v : X.V), _⟩).symm }

omit [IsTopologicalGroup G] in
/-- `invQMap` has the values of the given map. -/
theorem coe_invQMap (g : X ⟶ Y) (v : (invQ f hf X).V) :
    (((invQMap f hf g).hom v : (invQ f hf Y).V) : Y.V) = g.hom (v : X.V) := rfl

omit [IsTopologicalGroup G] in
/-- `invQMap` of an embedding is an embedding. -/
theorem isEmbedding_invQMap {ι : X ⟶ Y} (hι : Topology.IsEmbedding ι.hom) :
    Topology.IsEmbedding (invQMap f hf ι).hom :=
  Topology.IsEmbedding.of_comp (invQMap f hf ι).hom.continuous continuous_subtype_val
    (hι.comp Topology.IsEmbedding.subtypeVal)

omit [IsTopologicalGroup G] in
/-- Invariants are left exact. -/
theorem exact_invQMap {ι : X ⟶ Y} {κ : Y ⟶ Z} (hι : Function.Injective ι.hom)
    (h : Function.Exact ι.hom κ.hom) :
    Function.Exact (invQMap f hf ι).hom (invQMap f hf κ).hom := fun y ↦ by
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (h (y : Y.V)).1 (congrArg Subtype.val hy)
    refine ⟨⟨x, fun s ↦ hι ?_⟩, Subtype.ext hx⟩
    change ι.hom (X.ρ s x) = ι.hom x
    rw [TopRep.hom_comm_apply, hx]
    exact y.2 s
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (h.apply_apply_eq_zero (x : X.V))

end Invariants

section Shift

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [CompactSpace N]
  (j : N →ₜ* G) (hj : Function.Injective j)
  {X : TopRep.{0} k G} (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)

include hj hX

/-- `Hⁿ⁺¹(N, C(G, X) ⧸ X) = 0` if `Hⁿ⁺²(N, X) = 0`. -/
theorem subsingleton_coindQuot (n : ℕ)
    (h : Subsingleton (continuousCohomology (n + 1 + 1) (TopRep.res (j : N →* G) X))) :
    Subsingleton (continuousCohomology (n + 1) (TopRep.res (j : N →* G) (coindQuot X))) :=
  subsingleton_of_forall_eq 0 fun _ ↦ eq_zero_of_conn_eq_zero j hj hX (Subsingleton.elim _ _)

/-- `Hⁿ⁺¹(N, C(G, X) ⧸ X) ≅ Hⁿ⁺²(N, X)`. -/
theorem nonempty_equiv_coindQuot (n : ℕ) :
    Nonempty (continuousCohomology (n + 1) (TopRep.res (j : N →* G) (coindQuot X)) ≃ₗ[k]
      continuousCohomology (n + 1 + 1) (TopRep.res (j : N →* G) X)) :=
  ⟨LinearEquiv.ofBijective (conn j hX (n + 1))
    ⟨(injective_iff_map_eq_zero _).2 fun _ h ↦ eq_zero_of_conn_eq_zero j hj hX h,
      conn_surjective j hj hX (n + 1)⟩⟩

end Shift

section Inflation

variable {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group N] [TopologicalSpace N]
  [IsTopologicalGroup N] [CompactSpace N]
  (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G) (hj : Function.Injective j)
  (hjf : (j : N →* G).range = (f : G →* Q).ker) {p : ℕ} [Fact p.Prime]
  {X : TopRep.{0} ℚ_[p] G} (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)

include hj hjf hX

omit [T2Space G] [TotallyDisconnectedSpace G] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q] [IsTopologicalGroup Q] hj in
/-- `C(G, X)ᴺ → (C(G, X) ⧸ X)ᴺ` is onto if `H¹(N, X) = 0`. -/
theorem invQMap_coindπ_surjective
    (h1 : Subsingleton (continuousCohomology 1 (TopRep.res (j : N →* G) X))) :
    Function.Surjective (invQMap f hf (coindπ X)).hom := fun v ↦ by
  obtain ⟨u, hu⟩ := (edgeOne_eq_zero_iff f hf j hjf hX v).1 (Subsingleton.elim _ _)
  exact ⟨u, Subtype.ext hu⟩

omit [CompactSpace Q] [TotallyDisconnectedSpace Q] in
/-- `H²(Q, C(G, X)ᴺ) = 0`: inflation to `H²(G, C(G, X)) = 0` is injective. -/
theorem subsingleton_two_invQ_coind₁ :
    Subsingleton (continuousCohomology 2 (invQ f hf X.coind₁)) := by
  have : Subsingleton (continuousCohomology 2 X.coind₁) :=
    subsingleton_continuousCohomology_res_coind₁ (ContinuousMonoidHom.id G)
      Function.injective_id X hX 1
  exact subsingleton_of_forall_eq 0 fun w ↦ eq_zero_of_inflation_two_eq_zero f hf j hjf X.coind₁
    (continuous_coind₁_action X hX)
    (subsingleton_continuousCohomology_res_coind₁ j hj X hX 0) w (Subsingleton.elim _ _)

/-- **Inflation is onto in degree two when `H¹(N, X) = H²(N, X) = 0`**, for a `p`-adic Banach
representation `X`. A class of `H²(G, X)` is the connecting image of a class of
`H¹(G, C(G, X) ⧸ X)`, which is inflated as `H¹(N, C(G, X) ⧸ X) ≅ H²(N, X) = 0`; and
`0 → Xᴺ → C(G, X)ᴺ → (C(G, X) ⧸ X)ᴺ → 0` is exact as `H¹(N, X) = 0`. J. Neukirch, A. Schmidt and
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008, (1.6.7), for discrete
modules. -/
theorem inflation_two_surjective (hB : IsPadicBanach p X.V)
    (h1 : Subsingleton (continuousCohomology 1 (TopRep.res (j : N →* G) X)))
    (h2 : Subsingleton (continuousCohomology 2 (TopRep.res (j : N →* G) X))) :
    Function.Surjective (ContinuousCohomology.map f (invQι f hf X) 2) := fun z ↦ by
  have hXc := continuous_coind₁_action X hX
  have hX₁ := continuous_coindQuot_action X hX
  obtain ⟨z', hz'⟩ := exists_isConnecting_left (ι := coindι X) (κ := coindπ X)
    (coindι_comp_coindπ X) (subsingleton_continuousCohomology_res_coind₁
      (ContinuousMonoidHom.id G) Function.injective_id X hX 1) z
  have := subsingleton_coindQuot j hj hX 0 h2
  obtain ⟨y', hy'⟩ := exists_inflation_eq_of_restriction_eq_zero f hf j hjf (coindQuot X) hX₁ z'
    (Subsingleton.elim _ _)
  have hlift : LiftsFamilies (invQMap f hf (coindπ X)).hom :=
    ((hB.continuousMap G).invQ (X := X.coind₁) f hf).liftsFamilies (hB.coindQuot.invQ f hf)
      (invQMap f hf (coindπ X)).hom.toContinuousLinearMap
      (invQMap_coindπ_surjective f hf j hjf hX h1)
  obtain ⟨y, hy⟩ := exists_isConnecting_right (isEmbedding_invQMap f hf (isEmbedding_coindι X))
    (exact_invQMap f hf (isEmbedding_coindι X).injective (exact_coindι X))
    (cochainsMap_surjective_of_lifts (continuous_invQ_action f hf X.coind₁ hXc) _ hlift 1) y'
  refine ⟨y, ?_⟩
  have h := hy.map (ι' := coindι X) (κ' := coindπ X) f (invQι f hf X) (invQι f hf X.coind₁)
    (invQι f hf (coindQuot X)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [show ContinuousCohomology.map f (invQι f hf (coindQuot X)) 1 y' = z' from hy'] at h
  exact isConnecting_unique (isEmbedding_coindι X) (exact_coindι X)
    (cochainsMap_coindπ_surjective X hX) h hz'

end Inflation

section FourTerm

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {p : ℕ} [Fact p.Prime]
  {A Y Z W : TopRep.{0} ℚ_[p] Q}

/-- **Degree two of a four-term exact sequence.** Let `0 → A → Y → Z → W → 0` be an exact sequence
of `p`-adic Banach representations of `Q`, with `cd_p Q ≤ 2` and `H²(Q, Y) = 0`. Then
`H²(Q, Z) → H²(Q, W)` is bijective. For the kernel `K` of `Z → W`, `H³(Q, K) = 0`, and
`H²(Q, K) = 0` because `0 → A → Y → K → 0` is exact, `H²(Q, Y) = 0` and `H³(Q, A) = 0`. -/
theorem coeffMap_two_bijective (hcdQ : CohomologicalDimensionLE.{0} p Q 2)
    (J : A ⟶ Y) (T : Y ⟶ Z) (E : Z ⟶ W)
    (hA : Continuous fun x : Q × A.V ↦ A.ρ x.1 x.2) (hY : Continuous fun x : Q × Y.V ↦ Y.ρ x.1 x.2)
    (hZ : Continuous fun x : Q × Z.V ↦ Z.ρ x.1 x.2) (hBA : IsPadicBanach p A.V)
    (hBY : IsPadicBanach p Y.V) (hBZ : IsPadicBanach p Z.V) (hBW : IsPadicBanach p W.V)
    (hJ : Topology.IsEmbedding J.hom) (hJT : Function.Exact J.hom T.hom)
    (hTE : Function.Exact T.hom E.hom) (hE : Function.Surjective E.hom)
    (hY2 : Subsingleton (continuousCohomology 2 Y)) : Function.Bijective (coeffMap E 2) := by
  have := hBW.t2Space
  have hBK : IsPadicBanach p (TopRep.ker E).V := hBZ.ker E
  have hK : Continuous fun x : Q × (TopRep.ker E).V ↦ (TopRep.ker E).ρ x.1 x.2 :=
    continuous_induced_rng.2 (hZ.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)))
  have hι : Topology.IsEmbedding (TopRep.kerι E).hom := Topology.IsEmbedding.subtypeVal
  have hex : Function.Exact (TopRep.kerι E).hom E.hom := fun v ↦
    ⟨fun h ↦ ⟨⟨v, h⟩, rfl⟩, by rintro ⟨u, rfl⟩; exact u.2⟩
  have hsurj := cochainsMap_surjective_of_lifts hZ E
    (hBZ.liftsFamilies hBW E.hom.toContinuousLinearMap hE)
  -- the map `Y → K`
  let κ : Y ⟶ TopRep.ker E := TopRep.ofHom
    { toContinuousLinearMap := T.hom.toContinuousLinearMap.codRestrict
        E.hom.toContinuousLinearMap.ker (fun u ↦ hTE.apply_apply_eq_zero u)
      isIntertwining' q := ContinuousLinearMap.ext fun u ↦ Subtype.ext
        (TopRep.hom_comm_apply T q u) }
  have hκ : Function.Surjective κ.hom := fun v ↦ by
    obtain ⟨u, hu⟩ := (hTE v.1).1 v.2
    exact ⟨u, Subtype.ext hu⟩
  have hκex : Function.Exact J.hom κ.hom := fun u ↦
    Iff.trans ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩ (hJT u)
  have hκl := cochainsMap_surjective_of_lifts hY κ
    (hBY.liftsFamilies hBK κ.hom.toContinuousLinearMap hκ)
  have hK3 : Subsingleton (continuousCohomology 3 (TopRep.ker E)) :=
    hBK.subsingleton_continuousCohomology hK hcdQ (by norm_num)
  have hA3 : Subsingleton (continuousCohomology 3 A) :=
    hBA.subsingleton_continuousCohomology hA hcdQ (by norm_num)
  have hK2 : Subsingleton (continuousCohomology 2 (TopRep.ker E)) := by
    refine subsingleton_of_forall_eq 0 fun z ↦ ?_
    obtain ⟨x, hx⟩ := exists_isConnecting_right hJ hκex (hκl 2) z
    rw [Subsingleton.elim x 0] at hx
    refine hx.left_eq_zero ?_ hY2
    ext u
    exact congrArg Subtype.val (hκex.apply_apply_eq_zero u)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    obtain ⟨x, rfl⟩ := exists_coeffMap_eq_of_coeffMap_eq_zero hι hex (hsurj 1) z hz
    rw [Subsingleton.elim x 0, _root_.map_zero]
  · intro w
    obtain ⟨x, hx⟩ := exists_isConnecting_right hι hex (hsurj 2) w
    rw [Subsingleton.elim x 0] at hx
    refine hx.exists_coeffMap_eq ?_
    ext u
    exact hex.apply_apply_eq_zero u

end FourTerm

section Edge

variable {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group N] [TopologicalSpace N]
  [IsTopologicalGroup N] [CompactSpace N]
  (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G) (hj : Function.Injective j)
  (hjf : (j : N →* G).range = (f : G →* Q).ker) {p : ℕ} [Fact p.Prime]
  {X : TopRep.{0} ℚ_[p] G} (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)

include hj hjf hX in
/-- Let `cd_p Q ≤ 2`, `X` a `p`-adic Banach representation of `G`, and `E : (C(G, X) ⧸ X)ᴺ → W` a
map onto a `p`-adic Banach representation of `Q` with kernel the image of `C(G, X)ᴺ`. Then
`E_* : H²(Q, (C(G, X) ⧸ X)ᴺ) → H²(Q, W)` is bijective. -/
theorem coeffMap_edge_bijective (hcdQ : CohomologicalDimensionLE.{0} p Q 2)
    (hB : IsPadicBanach p X.V) {W : TopRep.{0} ℚ_[p] Q} (hW : IsPadicBanach p W.V)
    (E : invQ f hf (coindQuot X) ⟶ W) (hE : Function.Surjective E.hom)
    (hker : ∀ v, E.hom v = 0 ↔
      ∃ u : (invQ f hf X.coind₁).V, (coindπ X).hom (u : X.coind₁.V) = v) :
    Function.Bijective (coeffMap E 2) :=
  coeffMap_two_bijective hcdQ (invQMap f hf (coindι X)) (invQMap f hf (coindπ X)) E
    (continuous_invQ_action f hf X hX)
    (continuous_invQ_action f hf X.coind₁ (continuous_coind₁_action X hX))
    (continuous_invQ_action f hf _ (continuous_coindQuot_action X hX)) (hB.invQ f hf)
    ((hB.continuousMap G).invQ (X := X.coind₁) f hf) (hB.coindQuot.invQ f hf) hW
    (isEmbedding_invQMap f hf (isEmbedding_coindι X))
    (exact_invQMap f hf (isEmbedding_coindι X).injective (exact_coindι X))
    (fun v ↦ (hker v).trans ⟨fun ⟨u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩,
      fun ⟨u, hu⟩ ↦ ⟨u, congrArg Subtype.val hu⟩⟩) hE
    (subsingleton_two_invQ_coind₁ f hf j hj hjf hX)

variable [T2Space N] [TotallyDisconnectedSpace N]

include hf hj hjf in
/-- **The top corner of the Hochschild–Serre spectral sequence**, `H⁴(G, M) ≅ H²(Q, H²(N, M))` for
`cd_p N ≤ 2` and `cd_p Q ≤ 2`: the statement of
`Standard.nonempty_linearEquiv_continuousCohomology_two_add_two`, without its finiteness
hypotheses. -/
theorem nonempty_linearEquiv_top (hcdQ : CohomologicalDimensionLE.{0} p Q 2)
    (hcdN : CohomologicalDimensionLE.{0} p N 2)
    (M : TopRep.{0} ℚ_[p] G) [FiniteDimensional ℚ_[p] M.V] [T2Space M.V]
    (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)
    (W : TopRep.{0} ℚ_[p] Q) [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
    (e : continuousCohomology (1 + 1) (TopRep.res (j : N →* G) M) ≃ₗ[ℚ_[p]] W.V)
    (he : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology (1 + 1) (TopRep.res (j : N →* G) M)),
      e ((conjAction j M g α hα (1 + 1)).hom x) = W.ρ (f g) (e x)) :
    Nonempty (continuousCohomology (2 + 2) M ≃ₗ[ℚ_[p]] continuousCohomology 2 W) := by
  have hB : IsPadicBanach p M.V := .of_finiteDimensional
  have hM₁ := continuous_coindQuot_action M hM
  have hM₂ := continuous_coindQuot_action _ hM₁
  -- `Hᵇ(N, M₂) = 0` for `b = 1, 2`
  have hN (i : ℕ) (hi : 2 < i) :
      Subsingleton (continuousCohomology i (TopRep.res (j : N →* G) M)) :=
    IsPadicBanach.subsingleton_continuousCohomology (X := TopRep.res (j : N →* G) M) hB
      (hM.comp ((j.continuous.comp continuous_fst).prodMk continuous_snd)) hcdN hi
  have h1 := subsingleton_coindQuot j hj hM₁ 0
    (subsingleton_coindQuot j hj hM 1 (hN 3 (by norm_num)))
  have h2 := subsingleton_coindQuot j hj hM₁ 1
    (subsingleton_coindQuot j hj hM 2 (hN 4 (by norm_num)))
  -- `H²(G, M₂) ≅ H³(G, M₁) ≅ H⁴(G, M)`
  obtain ⟨e₁⟩ := nonempty_equiv_coindQuot (ContinuousMonoidHom.id G) Function.injective_id hM₁ 1
  obtain ⟨e₂⟩ := nonempty_equiv_coindQuot (ContinuousMonoidHom.id G) Function.injective_id hM 2
  -- inflation is bijective
  let infl := (ContinuousCohomology.map f (invQι f hf (coindQuot (coindQuot M))) 2).hom
  have hinfl : Function.Bijective infl :=
    ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦
      eq_zero_of_inflation_two_eq_zero f hf j hjf _ hM₂ h1 x hx,
      inflation_two_surjective f hf j hj hjf hM₂ hB.coindQuot.coindQuot h1 h2⟩
  -- the edge map
  obtain ⟨E, hE⟩ := exists_edgeTwoHom f hf j hjf hj hM W e he
  have hEb : Function.Bijective (coeffMap E 2) :=
    coeffMap_edge_bijective f hf j hj hjf hM₁ hcdQ hB.coindQuot .of_finiteDimensional E
      (fun w ↦ by
        obtain ⟨v, hv⟩ := (e.surjective.comp (edgeTwo_surjective f hf j hjf hj hM)) w
        exact ⟨v, (hE v).trans hv⟩)
      (fun v ↦ by
        rw [hE, LinearEquiv.map_eq_zero_iff]
        exact edgeTwo_eq_zero_iff f hf j hjf hj hM v)
  let e₃ := LinearEquiv.ofBijective infl.toLinearMap hinfl
  let e₄ := LinearEquiv.ofBijective (coeffMap E 2).hom.toLinearMap hEb
  exact ⟨(e₂.symm.trans (e₁.symm.trans e₃.symm)).trans e₄⟩

end Edge

end SectionConjecture.Standard.TopCorner
