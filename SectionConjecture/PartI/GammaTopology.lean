import SectionConjecture.PartI.GeometricCohomology

/-!
# The topology of `Γ = T ⋊ G`

Facts about the group `Γ = T ⋊ G` of draft §5 (splitglobal.tex l.109–134) that the classes
`c_n` (step G3, #704) need for the actual `Γ`. Let `Δ` be compact and topologically finitely
generated, for instance `Δ = GeomProP K F p`.

* `isOpen_powSubgroup`, `finite_quotient_powSubgroup`: `T^q` is an open subgroup of finite
  index of `T = Δ^ab` for `q ≠ 0`. So the stabiliser `T^q ⋊ G` of the origin of `T/q`
  (l.132–134) is open in `Γ` (`isOpen_setOf_left_mem_powSubgroup`).
* `compactSpace_gamma`: for a continuous outer action of a compact group, `Γ` is compact. So its
  open subgroups have finite index (`finite_quotient_gamma`), and each open subgroup contains an
  open normal subgroup (`exists_openNormalSubgroup_le_gamma`).
* `totallyDisconnectedSpace_gamma`: for a totally disconnected `Δ`, `Γ` is totally disconnected.
-/

noncomputable section

namespace SectionConjecture

open TauCeti

section Pow

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]

omit [TopologicalSpace T] [IsTopologicalGroup T] in
/-- In a commutative group, `T^q` is the set of `q`-th powers. -/
theorem coe_powSubgroup (q : ℕ) : (powSubgroup T q : Set T) = Set.range (· ^ q) := by
  have h : {t : T | ∃ u : T, u ^ q = t} = ((powMonoidHom q : T →* T).range : Set T) := by
    ext t
    simp
  rw [powSubgroup, h, Subgroup.closure_eq, MonoidHom.coe_range]
  rfl

/-- `T^q` is closed in a compact Hausdorff commutative group. -/
theorem isClosed_powSubgroup [CompactSpace T] [T2Space T] (q : ℕ) :
    IsClosed (powSubgroup T q : Set T) := by
  rw [coe_powSubgroup]
  exact (isCompact_range (continuous_pow q)).isClosed

/-- `T / T^q` is finite for a compact Hausdorff, topologically finitely generated commutative
group `T` and `q ≠ 0`: the image of a finitely generated dense subgroup is a finitely generated
abelian group of exponent dividing `q`, hence finite, hence closed, hence everything. -/
theorem finite_quotient_powSubgroup [CompactSpace T] [T2Space T]
    (hT : IsTopologicallyFinitelyGenerated T) {q : ℕ} (hq : q ≠ 0) :
    Finite (T ⧸ powSubgroup T q) := by
  classical
  obtain ⟨s, hs⟩ := hT
  have hP : IsClosed (powSubgroup T q : Set T) := isClosed_powSubgroup q
  let mk : T →* T ⧸ powSubgroup T q := QuotientGroup.mk' _
  let H : Subgroup (T ⧸ powSubgroup T q) := (Subgroup.closure (s : Set T)).map mk
  have hHfg : Group.FG H := by
    rw [Group.fg_iff_subgroup_fg]
    refine ⟨s.image mk, ?_⟩
    rw [Finset.coe_image, ← MonoidHom.map_closure]
  have hHtors : IsMulTorsion H := by
    intro x
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q, Nat.pos_of_ne_zero hq, ?_⟩
    obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (powSubgroup T q) (x : T ⧸ powSubgroup T q)
    apply Subtype.ext
    rw [Subgroup.coe_pow, ← ht, ← map_pow, Subgroup.coe_one, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact Subgroup.subset_closure ⟨t, rfl⟩
  have hHfin : Finite H := CommGroup.finite_of_fg_isMulTorsion H hHtors
  have hHclosed : IsClosed (H : Set (T ⧸ powSubgroup T q)) := (Set.toFinite _).isClosed
  have hle : (Subgroup.closure (s : Set T)).topologicalClosure ≤ H.comap mk :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.le_comap_map mk _)
      (hHclosed.preimage QuotientGroup.continuous_mk)
  rw [hs, top_le_iff] at hle
  have htop : H = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (powSubgroup T q) x
    have ht : t ∈ H.comap mk := hle ▸ Subgroup.mem_top t
    exact ht
  rw [← Set.finite_univ_iff, ← Subgroup.coe_top, ← htop]
  exact Set.toFinite _

/-- `T^q` is open for a compact Hausdorff, topologically finitely generated commutative group
`T` and `q ≠ 0`. -/
theorem isOpen_powSubgroup [CompactSpace T] [T2Space T]
    (hT : IsTopologicallyFinitelyGenerated T) {q : ℕ} (hq : q ≠ 0) :
    IsOpen (powSubgroup T q : Set T) := by
  have := finite_quotient_powSubgroup hT hq
  have : (powSubgroup T q).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (isClosed_powSubgroup q)

end Pow

section Abelianization

variable (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

/-- `T = Δ^ab` is Hausdorff. -/
theorem t2Space_topologicalAbelianization : T2Space (TopologicalAbelianization D) := by
  have : IsClosed ((commutator D).topologicalClosure : Set D) :=
    Subgroup.isClosed_topologicalClosure _
  infer_instance

/-- `T = Δ^ab` is compact if `Δ` is. -/
theorem compactSpace_topologicalAbelianization [CompactSpace D] :
    CompactSpace (TopologicalAbelianization D) :=
  Quotient.compactSpace

variable {D}

/-- **`T^q` is open in `T = Δ^ab`** for a compact, topologically finitely generated `Δ` and
`q ≠ 0`. -/
theorem isOpen_powSubgroup_topologicalAbelianization [CompactSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) {q : ℕ} (hq : q ≠ 0) :
    IsOpen (powSubgroup (TopologicalAbelianization D) q : Set (TopologicalAbelianization D)) :=
  have := t2Space_topologicalAbelianization D
  have := compactSpace_topologicalAbelianization D
  isOpen_powSubgroup (isTopologicallyFinitelyGenerated_topologicalAbelianization hD) hq

/-- **`T / T^q` is finite** for a compact, topologically finitely generated `Δ` and `q ≠ 0`. -/
theorem finite_quotient_powSubgroup_topologicalAbelianization [CompactSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) {q : ℕ} (hq : q ≠ 0) :
    Finite (TopologicalAbelianization D ⧸ powSubgroup (TopologicalAbelianization D) q) :=
  have := t2Space_topologicalAbelianization D
  have := compactSpace_topologicalAbelianization D
  finite_quotient_powSubgroup (isTopologicallyFinitelyGenerated_topologicalAbelianization hD) hq

end Abelianization

section Gamma

open scoped Semidirect

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] (ρ : G →* ContinuousOut D)

/-- **The stabiliser `T^q ⋊ G` of the origin of `T/q` is open in `Γ`** (draft §5,
splitglobal.tex l.132–134), for a compact, topologically finitely generated `Δ` and `q ≠ 0`. -/
theorem isOpen_setOf_left_mem_powSubgroup (hD : IsTopologicallyFinitelyGenerated D) {q : ℕ}
    (hq : q ≠ 0) :
    IsOpen {γ : Gamma ρ | γ.left ∈ powSubgroup (TopologicalAbelianization D) q} :=
  (isOpen_powSubgroup_topologicalAbelianization hD hq).preimage SemidirectTop.continuous_left

omit [CompactSpace D] in
/-- `G = im(G_K → Aut T)` is compact for a continuous outer action of a compact group. -/
theorem compactSpace_tateImage [TopologicalSpace G] [CompactSpace G] (hρ : Continuous ρ) :
    CompactSpace (tateImage ρ) := by
  have h : IsCompact (tateImage ρ : Set (ContinuousAut (TopologicalAbelianization D))) := by
    rw [tateImage, MonoidHom.coe_range]
    exact isCompact_range ((continuous_outerAb D).comp hρ)
  exact isCompact_iff_compactSpace.mp h

/-- **`Γ = T ⋊ G` is compact** for a compact `Δ` and a continuous outer action of a compact
group. -/
theorem compactSpace_gamma [TopologicalSpace G] [CompactSpace G] (hρ : Continuous ρ) :
    CompactSpace (Gamma ρ) := by
  have := compactSpace_tateImage ρ hρ
  have := compactSpace_topologicalAbelianization D
  exact (SemidirectProduct.equivProd.toHomeomorphOfIsInducing
    (Topology.IsInducing.induced _)).symm.compactSpace

/-- **`Γ = T ⋊ G` is totally disconnected** for a profinite, topologically finitely generated `Δ`:
both `T = Δ^ab` and `Aut T`, which contains `G = im(G_K → Aut T)`, are. The group `G_K` acting on
`Δ` needs no topology. -/
theorem totallyDisconnectedSpace_gamma [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) : TotallyDisconnectedSpace (Gamma ρ) := by
  have := ContinuousAut.totallyDisconnectedSpace
    (isTopologicallyFinitelyGenerated_topologicalAbelianization hD)
  exact (SemidirectProduct.equivProd.toHomeomorphOfIsInducing
    (Topology.IsInducing.induced _)).symm.totallyDisconnectedSpace

/-- The open subgroups of `Γ` have finite index, for a compact, topologically finitely generated
`Δ` and a continuous outer action of a compact group. -/
theorem finite_quotient_gamma [TotallyDisconnectedSpace D] [TopologicalSpace G] [CompactSpace G]
    (hD : IsTopologicallyFinitelyGenerated D) (hρ : Continuous ρ) (U : Subgroup (Gamma ρ))
    (hU : IsOpen (U : Set (Gamma ρ))) : Finite (Gamma ρ ⧸ U) :=
  have := compactSpace_gamma ρ hρ
  have := isTopologicalGroup_gamma ρ hD
  Subgroup.quotient_finite_of_isOpen U hU

/-- Every open subgroup of `Γ` contains an open normal subgroup, for a compact, topologically
finitely generated `Δ` and a continuous outer action of a compact group. -/
theorem exists_openNormalSubgroup_le_gamma [TotallyDisconnectedSpace D] [TopologicalSpace G]
    [CompactSpace G]
    (hD : IsTopologicallyFinitelyGenerated D) (hρ : Continuous ρ) (H : Subgroup (Gamma ρ))
    (hH : IsOpen (H : Set (Gamma ρ))) : ∃ U : OpenNormalSubgroup (Gamma ρ), U.toSubgroup ≤ H := by
  have := compactSpace_gamma ρ hρ
  have := isTopologicalGroup_gamma ρ hD
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    ⟨H.isClosed_of_isOpen hH, hH⟩ H.one_mem
  exact ⟨U, hU⟩

end Gamma

end SectionConjecture

end
