import SectionConjecture.AbelianVarieties.Cyclic

/-!
# The cyclic dimension does not change under multiples

Proposition 7.4 (`prop:omit`) replaces the tuple `P` by a positive multiple
lying in its connected cyclic closure `H`. That step needs
`cyclicDim (n • y) = cyclicDim y` for `n > 0`, which we prove here.

* Translation by an algebraic point is a homeomorphism of the underlying
  space (`shiftHomeo`), so translates have the same Krull dimension.
* A space covered by finitely many closed sets has Krull dimension at most
  the supremum over the pieces (`topologicalKrullDim_le_of_closed_cover`).
* The closure of `ℤ y` is covered by finitely many translates of `G_y`, because
  some `N • y` lies in `G_y`. Hence `cyclicDim y = dim closure(ℤ y)`
  (`cyclicDim_eq`). Similarly it is covered by finitely many translates of
  `closure(ℤ (n • y))`.
-/

open CategoryTheory AlgebraicGeometry SAV TopologicalSpace Topology
open scoped MonObj

namespace SectionConjecture.AV

noncomputable section

section Topology

variable {Y : Type*} [TopologicalSpace Y]

/-- The preimage in a subspace of an irreducible set contained in it is irreducible. -/
theorem isIrreducible_preimage_val {C t : Set Y} (ht : IsIrreducible t) (htC : t ⊆ C) :
    IsIrreducible (((↑) : C → Y) ⁻¹' t) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := ht.nonempty
    exact ⟨⟨x, htC hx⟩, hx⟩
  · rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨⟨x, hxC⟩, hxt, hxu⟩ ⟨⟨y, hyC⟩, hyt, hyv⟩
    obtain ⟨z, hzt, hzu, hzv⟩ := ht.2 u v hu hv ⟨x, hxt, hxu⟩ ⟨y, hyt, hyv⟩
    exact ⟨⟨z, htC hzt⟩, hzt, hzu, hzv⟩

/-- An irreducible closed set contained in `C`, as an irreducible closed set of `C`. -/
def restrictIC {C : Set Y} (Z : IrreducibleCloseds Y) (h : (Z : Set Y) ⊆ C) :
    IrreducibleCloseds C :=
  ⟨((↑) : C → Y) ⁻¹' Z, isIrreducible_preimage_val Z.isIrreducible h,
    Z.isClosed.preimage continuous_subtype_val⟩

theorem restrictIC_lt {C : Set Y} {A B : IrreducibleCloseds Y} (hAB : A < B)
    (hA : (A : Set Y) ⊆ C) (hB : (B : Set Y) ⊆ C) : restrictIC A hA < restrictIC B hB := by
  have hsub : (A : Set Y) ⊆ B := SetLike.coe_subset_coe.2 (le_of_lt hAB)
  refine lt_of_le_of_ne (SetLike.coe_subset_coe.1 fun x hx => hsub hx) fun heq => ?_
  apply ne_of_lt hAB
  apply IrreducibleCloseds.ext
  refine Set.Subset.antisymm hsub fun y hy => ?_
  have h2 := congrArg (fun Z : IrreducibleCloseds C => (Z : Set C)) heq
  have : (⟨y, hB hy⟩ : C) ∈ (restrictIC B hB : Set C) := hy
  rw [← h2] at this
  exact this

/-- A space covered by finitely many closed sets has Krull dimension at most the
supremum of their dimensions. -/
theorem topologicalKrullDim_le_of_closed_cover {J : Type*} (s : Finset J) (C : J → Set Y)
    (hC : ∀ i ∈ s, IsClosed (C i)) (hcov : ∀ y, ∃ i ∈ s, y ∈ C i) :
    topologicalKrullDim Y ≤ ⨆ i ∈ s, topologicalKrullDim (C i) := by
  classical
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  have hlast : IsIrreducible (p.last : Set Y) := p.last.isIrreducible
  obtain ⟨_, hz, hsub⟩ := isIrreducible_iff_sUnion_isClosed.1 hlast (s.image C)
    (by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      exact hC i hi)
    (by
      intro y _
      obtain ⟨i, hi, hy⟩ := hcov y
      exact Set.mem_sUnion.2 ⟨C i, Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, rfl⟩), hy⟩)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
  have hle : ∀ j, (p j : Set Y) ⊆ C i := fun j =>
    (SetLike.coe_subset_coe.2 (p.monotone (Fin.le_last j))).trans hsub
  let q : LTSeries (IrreducibleCloseds (C i)) :=
    { length := p.length
      toFun := fun j => restrictIC (p j) (hle j)
      step := fun j => show restrictIC _ _ < restrictIC _ _ from
        restrictIC_lt (show p j.castSucc < p j.succ from p.step j) _ _ }
  calc (p.length : WithBot ℕ∞) = q.length := rfl
    _ ≤ Order.krullDim (IrreducibleCloseds (C i)) := Order.LTSeries.length_le_krullDim q
    _ ≤ ⨆ i ∈ s, Order.krullDim (IrreducibleCloseds (C i)) :=
        le_iSup₂ (f := fun i (_ : i ∈ s) => Order.krullDim (IrreducibleCloseds (C i))) i hi

/-- Krull dimension is monotone along inclusions of subsets. -/
theorem topologicalKrullDim_mono {S T : Set Y} (h : S ⊆ T) :
    topologicalKrullDim S ≤ topologicalKrullDim T :=
  (Topology.IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

/-- A set covered by finitely many closed sets of the ambient space. -/
theorem topologicalKrullDim_le_of_subset_iUnion {J : Type*} (s : Finset J) (S : Set Y)
    (C : J → Set Y) (hC : ∀ i ∈ s, IsClosed (C i)) (hcov : S ⊆ ⋃ i ∈ s, C i) :
    topologicalKrullDim S ≤ ⨆ i ∈ s, topologicalKrullDim (C i) := by
  refine (topologicalKrullDim_le_of_closed_cover (Y := S) s
    (fun i => ((↑) : S → Y) ⁻¹' C i)
    (fun i hi => (hC i hi).preimage continuous_subtype_val) ?_).trans ?_
  · intro y
    have := hcov y.2
    simp only [Set.mem_iUnion] at this
    obtain ⟨i, hi, hy⟩ := this
    exact ⟨i, hi, hy⟩
  · refine iSup₂_mono fun i _ => ?_
    let f : (((↑) : S → Y) ⁻¹' C i) → C i := fun c => ⟨c.1.1, c.2⟩
    have hf : IsInducing f := by
      rw [← Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal]
      change IsInducing (((↑) : S → Y) ∘ ((↑) : (((↑) : S → Y) ⁻¹' C i) → S))
      exact Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    exact hf.topologicalKrullDim_le

end Topology

variable {k : Type} [Field k] {G : AbVar k}

theorem comp_base_eq (f : G.sch ⟶ G.sch) : f ≫ base G = base G := by
  ext1
  have h1 := Over.w (f ≫ base G)
  have h2 := Over.w (base G)
  rw [spec_self, Category.comp_id] at h1 h2
  exact h1.trans h2.symm

theorem shift_comp_shift_neg (a : G.Point k) : shift a ≫ shift (-a) = 𝟙 G.sch := by
  have h : shift a ≫ shift (-a) = shift a / (base G ≫ Additive.toMul (-a)) := by
    rw [show shift (-a) = 𝟙 G.sch / (base G ≫ Additive.toMul (-a)) from rfl, GrpObj.comp_div,
      Category.comp_id, ← Category.assoc, comp_base_eq]
  rw [h]
  change shift a / (base G ≫ (Additive.toMul a)⁻¹) = 𝟙 G.sch
  rw [GrpObj.comp_inv, show shift a = 𝟙 G.sch / (base G ≫ Additive.toMul a) from rfl,
    div_inv_eq_mul, div_mul_cancel]

theorem shift_shift_neg_apply (a : G.Point k) (x : G.sch.left) :
    (shift (-a)).left ((shift a).left x) = x := by
  have h := congrArg (fun f : G.sch ⟶ G.sch => f.left x) (shift_comp_shift_neg a)
  simpa using h

/-- Translation by an algebraic point as a homeomorphism of the underlying space. -/
def shiftHomeo (a : G.Point k) : G.sch.left ≃ₜ G.sch.left where
  toFun := (shift a).left
  invFun := (shift (-a)).left
  left_inv := shift_shift_neg_apply a
  right_inv x := by simpa using shift_shift_neg_apply (-a) x
  continuous_toFun := (shift a).left.continuous
  continuous_invFun := (shift (-a)).left.continuous

@[simp] theorem shiftHomeo_apply (a : G.Point k) (x : G.sch.left) :
    shiftHomeo a x = (shift a).left x := rfl

theorem topologicalKrullDim_shift (a : G.Point k) (T : Set G.sch.left) :
    topologicalKrullDim (shiftHomeo a '' T) = topologicalKrullDim T :=
  (IsHomeomorph.topologicalKrullDim_eq _ ((shiftHomeo a).image T).isHomeomorph).symm

/-- A multiple of `y` is a translate of a multiple of `N • y` by one of the first
`N` multiples of `y`. -/
theorem image_zsmul_mem_shift (y : G.Point k) {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∃ r ∈ Finset.range N, ∃ q : ℤ,
      image (m • y) = shiftHomeo (-((r : ℤ) • y)) (image (q • (N • y))) := by
  refine ⟨(m % N).toNat, ?_, m / N, ?_⟩
  · rw [Finset.mem_range]
    have h1 := Int.emod_nonneg m (by exact_mod_cast hN.ne' : (N : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos m (by exact_mod_cast hN : (0 : ℤ) < N)
    omega
  · rw [shiftHomeo_apply, shift_image, sub_neg_eq_add, Int.toNat_of_nonneg
      (Int.emod_nonneg m (by exact_mod_cast hN.ne'))]
    congr 1
    rw [← natCast_zsmul, smul_smul, ← add_smul]
    congr 1
    linear_combination -(Int.emod_add_mul_ediv m N)

theorem cyclicClosure_subset_iUnion (y : G.Point k) {N : ℕ} (hN : 0 < N) {T : Set G.sch.left}
    (hT : IsClosed T) (hNy : ∀ q : ℤ, image (q • (N • y)) ∈ T) :
    cyclicClosure y ⊆ ⋃ r ∈ Finset.range N, shiftHomeo (-((r : ℤ) • y)) '' T := by
  refine closure_minimal ?_ ?_
  · rintro _ ⟨m, rfl⟩
    obtain ⟨r, hr, q, hq⟩ := image_zsmul_mem_shift y hN m
    simp only [Set.mem_iUnion]
    exact ⟨r, hr, _, hNy q, hq.symm⟩
  · exact isClosed_biUnion_finset fun r _ => (shiftHomeo _).isClosedMap _ hT

theorem topologicalKrullDim_cyclicClosure_le (y : G.Point k) {N : ℕ} (hN : 0 < N)
    {T : Set G.sch.left} (hT : IsClosed T) (hNy : ∀ q : ℤ, image (q • (N • y)) ∈ T) :
    topologicalKrullDim (cyclicClosure y) ≤ topologicalKrullDim T := by
  refine (topologicalKrullDim_le_of_subset_iUnion (Finset.range N) _ _
    (fun r _ => (shiftHomeo _).isClosedMap _ hT) (cyclicClosure_subset_iUnion y hN hT hNy)).trans ?_
  refine iSup₂_le fun r _ => ?_
  rw [topologicalKrullDim_shift]

/-- The cyclic dimension is the dimension of the whole Zariski closure of `ℤ y`. -/
theorem cyclicDim_eq (y : G.Point k) : cyclicDim y = topologicalKrullDim (cyclicClosure y) := by
  refine le_antisymm (topologicalKrullDim_mono (connectedComponentIn_subset _ _)) ?_
  obtain ⟨N, hN, hNy⟩ := cyclic_inDivisionHull y
  exact topologicalKrullDim_cyclicClosure_le y hN (cyclicSubvariety y).closed
    fun q => (cyclicSubvariety y).points.zsmul_mem hNy q

theorem cyclicClosure_nsmul_subset (y : G.Point k) (n : ℕ) :
    cyclicClosure (n • y) ⊆ cyclicClosure y := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨m, rfl⟩
  refine subset_closure ⟨m * n, ?_⟩
  simp only
  rw [mul_zsmul, natCast_zsmul]

/-- **The cyclic dimension of a positive multiple.** -/
theorem cyclicDim_nsmul (y : G.Point k) {n : ℕ} (hn : 0 < n) :
    cyclicDim (n • y) = cyclicDim y := by
  rw [cyclicDim_eq, cyclicDim_eq]
  refine le_antisymm (topologicalKrullDim_mono (cyclicClosure_nsmul_subset y n)) ?_
  exact topologicalKrullDim_cyclicClosure_le y hn isClosed_closure
    fun q => subset_closure ⟨q, rfl⟩

end

end SectionConjecture.AV
