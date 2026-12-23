import SectionConjecture.Masser.S7.Philippon.Hilbert

/-!
# S7b. Components of closed subsets of `E.G`

* `PS σ` is a Noetherian space (`S6b.instNoetherianSpace`), hence so is `E.G` with the
  Zariski topology (`noetherianSpace_zariski`).
* `IsCompIn K W`: `K` is an irreducible component (maximal irreducible subset) of `W`.
  For `W` closed in a Noetherian space the components are closed, finite in number,
  cover `W`, and every irreducible subset of `W` lies in one of them.
* `isComponentOf_closure_image`: the closure of a component of `E.G ∩ Z(f)` is a
  component of `closure E.G ∩ Z(f)` in `ℙ^σ` (`E.G` is locally closed).
* Dimensions in `E.G`: strict monotonicity (`dim_image_lt`), existence of a component of
  maximal dimension (`exists_compIn_dim_eq`), and invariance of `dim` and `deg` under
  translation up to the constant `|J| a ^ dim` (`dim_image_add_right`,
  `deg_le_deg_image_add_right`).
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial Topology TopologicalSpace

namespace SectionConjecture.Masser

noncomputable section

namespace S7b

variable {σ : Type} [Fintype σ]

/-! ## Components in a topological space -/

section Components

variable {X : Type*} [TopologicalSpace X]

/-- `K` is an irreducible component of `W`: a maximal irreducible subset. -/
def IsCompIn (K W : Set X) : Prop :=
  K ⊆ W ∧ IsIrreducible K ∧ ∀ K', K ⊆ K' → K' ⊆ W → IsIrreducible K' → K' = K

theorem IsCompIn.isClosed {K W : Set X} (hK : IsCompIn K W) (hW : IsClosed W) :
    IsClosed K := by
  have := hK.2.2 (closure K) subset_closure (closure_minimal hK.1 hW) hK.2.1.closure
  rw [← this]
  exact isClosed_closure

theorem IsCompIn.image_homeomorph {Y : Type*} [TopologicalSpace Y] (h : X ≃ₜ Y)
    {K W : Set X} (hK : IsCompIn K W) : IsCompIn (h '' K) (h '' W) := by
  refine ⟨Set.image_mono hK.1, hK.2.1.image _ h.continuous.continuousOn, ?_⟩
  intro K' hK' hK'W hK'i
  have h1 : h.symm '' K' = K := by
    refine hK.2.2 _ ?_ ?_ (hK'i.image _ h.symm.continuous.continuousOn)
    · intro x hx
      exact ⟨h x, hK' ⟨x, hx, rfl⟩, h.symm_apply_apply x⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hK'W hy
      simpa using hx
  rw [← h1, ← Set.image_comp]
  simp

theorem isPreirreducible_inter_isOpen {s U : Set X} (hs : IsPreirreducible s)
    (hU : IsOpen U) : IsPreirreducible (s ∩ U) := by
  intro u v hu hv ⟨x, ⟨hxs, hxU⟩, hxu⟩ ⟨y, ⟨hys, hyU⟩, hyv⟩
  obtain ⟨z, hzs, hzu, hzv⟩ :=
    hs (u ∩ U) (v ∩ U) (hu.inter hU) (hv.inter hU) ⟨x, hxs, hxu, hxU⟩ ⟨y, hys, hyv, hyU⟩
  exact ⟨z, ⟨hzs, hzu.2⟩, hzu.1, hzv.1⟩

theorem isPreirreducible_preimage_of_isInducing {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : IsInducing f) {s : Set Y} (hs : IsPreirreducible s) (hsr : s ⊆ Set.range f) :
    IsPreirreducible (f ⁻¹' s) := by
  intro u v hu hv ⟨x, hxs, hxu⟩ ⟨y, hys, hyv⟩
  rw [hf.isOpen_iff] at hu hv
  obtain ⟨u', hu', rfl⟩ := hu
  obtain ⟨v', hv', rfl⟩ := hv
  obtain ⟨z, hzs, hzu, hzv⟩ := hs u' v' hu' hv' ⟨f x, hxs, hxu⟩ ⟨f y, hys, hyv⟩
  obtain ⟨w, rfl⟩ := hsr hzs
  exact ⟨w, hzs, hzu, hzv⟩

variable [NoetherianSpace X]

theorem exists_mem_of_isIrreducible_subset {W : Set X} (hW : IsClosed W) :
    ∃ S : Set (Set X), S.Finite ∧ (∀ t ∈ S, IsClosed t) ∧ (∀ t ∈ S, IsIrreducible t) ∧
      W = ⋃₀ S ∧ ∀ K, IsIrreducible K → K ⊆ W → ∃ t ∈ S, K ⊆ t := by
  obtain ⟨S, hSf, hSc, hSi, hWS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hW
  refine ⟨S, hSf, hSc, hSi, hWS, fun K hK hKW => ?_⟩
  obtain ⟨z, hz, hKz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hK) hSf.toFinset
    (fun z hz => hSc z (hSf.mem_toFinset.mp hz)) (by rw [hSf.coe_toFinset, ← hWS]; exact hKW)
  exact ⟨z, hSf.mem_toFinset.mp hz, hKz⟩

theorem exists_compIn_superset {K W : Set X} (hW : IsClosed W) (hK : IsIrreducible K)
    (hKW : K ⊆ W) : ∃ K', K ⊆ K' ∧ IsCompIn K' W := by
  obtain ⟨S, hSf, -, hSi, hWS, hS⟩ := exists_mem_of_isIrreducible_subset hW
  have hne : {t ∈ S | K ⊆ t}.Nonempty := by
    obtain ⟨t, ht, hKt⟩ := hS K hK hKW
    exact ⟨t, ht, hKt⟩
  obtain ⟨t, ht⟩ := (hSf.subset (Set.sep_subset _ _)).exists_maximal hne
  refine ⟨t, ht.1.2, fun x hx => hWS ▸ Set.mem_sUnion_of_mem hx ht.1.1, hSi t ht.1.1, ?_⟩
  intro K' htK' hK'W hK'i
  obtain ⟨t', ht', hK't'⟩ := hS K' hK'i hK'W
  have : t' ⊆ t := ht.2 ⟨ht', ht.1.2.trans (htK'.trans hK't')⟩ (htK'.trans hK't')
  exact subset_antisymm (hK't'.trans this) htK'

theorem finite_setOf_compIn {W : Set X} (hW : IsClosed W) : {K | IsCompIn K W}.Finite := by
  obtain ⟨S, hSf, -, hSi, hWS, hS⟩ := exists_mem_of_isIrreducible_subset hW
  refine hSf.subset fun K hK => ?_
  obtain ⟨t, ht, hKt⟩ := hS K hK.2.1 hK.1
  have := hK.2.2 t hKt (fun x hx => hWS ▸ Set.mem_sUnion_of_mem hx ht) (hSi t ht)
  rwa [← this]

theorem exists_compIn_mem {W : Set X} (hW : IsClosed W) {x : X} (hx : x ∈ W) :
    ∃ K, x ∈ K ∧ IsCompIn K W := by
  obtain ⟨K, hxK, hK⟩ := exists_compIn_superset hW isIrreducible_singleton
    (Set.singleton_subset_iff.mpr hx)
  exact ⟨K, hxK rfl, hK⟩

end Components

/-! ## Components in `E.G` and in `ℙ^σ` -/

attribute [local instance] zariski

variable {E : ProjGroup σ}

theorem noetherianSpace_zariski : NoetherianSpace E.G := isInducing_ι.noetherianSpace

attribute [local instance] noetherianSpace_zariski

theorem preimage_closure_image {K : Set E.G} (hK : IsClosed K) :
    E.ι ⁻¹' closure (E.ι '' K) = K := by
  rw [← isInducing_ι.closure_eq_preimage_closure_image, hK.closure_eq]

/-- The closure of a component of `E.G ∩ Z(f)` is a component of `closure E.G ∩ Z(f)`. -/
theorem isComponentOf_closure_image {f : Set (MvPolynomial σ ℂ)}
    (hf : ∀ p ∈ f, ∃ n, p.IsHomogeneous n) {K : Set E.G}
    (hK : IsCompIn K (E.ι ⁻¹' PS.zeroLocus f)) :
    PS.IsComponentOf (closure (E.ι '' K)) (closure (Set.range E.ι) ∩ PS.zeroLocus f) := by
  have hKi : IsIrreducible (E.ι '' K) := hK.2.1.image _ continuous_ι.continuousOn
  have hY : IsClosed (closure (Set.range E.ι) ∩ PS.zeroLocus f) :=
    isClosed_closure.inter (PS.isClosed_zeroLocus hf)
  have hsub : closure (E.ι '' K) ⊆ closure (Set.range E.ι) ∩ PS.zeroLocus f := by
    refine closure_minimal ?_ hY
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨subset_closure (Set.mem_range_self x), hK.1 hx⟩
  refine ⟨hsub, hKi.closure, isClosed_closure, ?_⟩
  intro Z' hZ' hZ'sub hZ'i
  obtain ⟨U, C, hU, hC, hX⟩ := E.isLocallyClosed
  have hXC : closure (Set.range E.ι) ⊆ C := closure_minimal (hX ▸ Set.inter_subset_right) hC
  have hT : Z' ∩ U ⊆ Set.range E.ι := fun x hx => by
    rw [hX]
    exact ⟨hx.2, hXC (hZ'sub hx.1).1⟩
  have hrU : Set.range E.ι ⊆ U := hX ▸ Set.inter_subset_left
  have hpre : E.ι ⁻¹' Z' = E.ι ⁻¹' (Z' ∩ U) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, iff_self_and]
    exact fun _ => hrU (Set.mem_range_self x)
  have hKK : K ⊆ E.ι ⁻¹' Z' := fun x hx => hZ' (subset_closure ⟨x, hx, rfl⟩)
  have hK''i : IsIrreducible (E.ι ⁻¹' Z') := by
    refine ⟨hK.2.1.nonempty.mono hKK, ?_⟩
    rw [hpre]
    exact isPreirreducible_preimage_of_isInducing isInducing_ι
      (isPreirreducible_inter_isOpen hZ'i.2 hU) hT
  have hK'' : E.ι ⁻¹' Z' = K :=
    hK.2.2 _ hKK (fun x hx => (hZ'sub hx).2) hK''i
  have himg : Z' ∩ U = E.ι '' K := by
    rw [← hK'', hpre, Set.image_preimage_eq_of_subset hT]
  refine subset_antisymm ?_ hZ'
  have hne : (Z' ∩ U).Nonempty := himg ▸ hKi.nonempty
  calc Z' ⊆ closure (Z' ∩ U) := subset_closure_inter_of_isPreirreducible_of_isOpen hZ'i.2 hU hne
    _ = closure (E.ι '' K) := by rw [himg]

/-! ## Dimension in `E.G` -/

omit [Fintype σ] in
theorem dim_closure (S : Set (PS σ)) [Fintype σ] : PS.dim (closure S) = PS.dim S := by
  unfold PS.dim
  rw [PS.hilbertFn_closure]

omit [Fintype σ] in
theorem deg_closure (S : Set (PS σ)) [Fintype σ] : PS.deg (closure S) = PS.deg S := by
  unfold PS.deg
  rw [dim_closure, PS.hilbertFn_closure]

/-- **Strict monotonicity** of the dimension on closed subsets of `E.G`. -/
theorem dim_image_lt {K K' : Set E.G} (hK : IsClosed K) (hK' : IsClosed K')
    (hi : IsIrreducible K') (hne : K.Nonempty) (hsub : K ⊆ K') (hneq : K ≠ K') :
    PS.dim (E.ι '' K) < PS.dim (E.ι '' K') := by
  rw [← dim_closure, ← dim_closure (E.ι '' K')]
  refine dim_lt_of_ssubset isClosed_closure isClosed_closure
    (hi.image _ continuous_ι.continuousOn).closure ((hne.image _).mono subset_closure)
    (closure_mono (Set.image_mono hsub)) fun h => hneq ?_
  rw [← preimage_closure_image hK, h, preimage_closure_image hK']

theorem eq_of_dim_image_le {K K' : Set E.G} (hK : IsClosed K) (hK' : IsClosed K')
    (hi : IsIrreducible K') (hne : K.Nonempty) (hsub : K ⊆ K')
    (hle : PS.dim (E.ι '' K') ≤ PS.dim (E.ι '' K)) : K = K' := by
  by_contra h
  exact absurd (dim_image_lt hK hK' hi hne hsub h) (not_lt.mpr hle)

/-- A nonempty closed subset of `E.G` has a component of the same dimension. -/
theorem exists_compIn_dim_eq {W : Set E.G} (hW : IsClosed W) (hne : W.Nonempty) :
    ∃ K, IsCompIn K W ∧ PS.dim (E.ι '' K) = PS.dim (E.ι '' W) := by
  classical
  by_contra! h
  have hlt : ∀ K, IsCompIn K W → PS.dim (E.ι '' K) < PS.dim (E.ι '' W) := fun K hK =>
    lt_of_le_of_ne (S6b.dim_mono (Set.image_mono hK.1)) (h K hK)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨K₀, -, hK₀⟩ := exists_compIn_mem hW hx
  have hpos := hlt K₀ hK₀
  set F := (finite_setOf_compIn hW).toFinset
  have hcov : E.ι '' W ⊆ ⋃ K ∈ F, E.ι '' K := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨K, hyK, hK⟩ := exists_compIn_mem hW hy
    exact Set.mem_iUnion₂.mpr ⟨K, (finite_setOf_compIn hW).mem_toFinset.mpr hK, y, hyK, rfl⟩
  have := (S6b.dim_mono hcov).trans (dim_biUnion_le F (fun K => E.ι '' K)
    (e := PS.dim (E.ι '' W) - 1) fun K hK =>
      Nat.le_pred_of_lt (hlt K ((finite_setOf_compIn hW).mem_toFinset.mp hK)))
  omega

/-! ## Translates -/

/-- If `E.G` has two points, the addition law has positive degree in the first variable. -/
theorem one_le_lawData_a {x y : E.G} (hxy : x ≠ y) : 1 ≤ (lawData E).a := by
  set L := lawData E
  by_contra h
  have ha : L.a = 0 := by omega
  have hconst : ∀ j i (u v : σ → ℂ),
      eval u (L.spec j 0 i) = eval v (L.spec j 0 i) := by
    intro j i u v
    have hh := L.isHomogeneous_spec j 0 i
    rw [ha] at hh
    obtain ⟨c, hc⟩ : ∃ c, L.spec j 0 i = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hh.totalDegree_le)⟩
    rw [hc, eval_C, eval_C]
  obtain ⟨j, hj⟩ := L.cover x 0
  have hv : (fun i => eval (Sum.elim (E.ι x).rep (E.ι 0).rep) (L.F j i)) =
      fun i => eval (Sum.elim (E.ι y).rep (E.ι 0).rep) (L.F j i) := by
    funext i
    rw [← L.eval_spec, ← L.eval_spec]
    exact hconst j i _ _
  have h1 := L.represents x 0 j hj
  have h2 := L.represents y 0 j (hv ▸ hj)
  have : E.ι (x + 0) = E.ι (y + 0) := by
    rw [← h1, ← h2]
    congr 1
  exact hxy (by simpa using E.injective this)

theorem hilbertFn_image_add_right_le (A : Set E.G) (g : E.G) (ν : ℕ) :
    PS.hilbertFn (E.ι '' ((· + g) '' A)) ν ≤
      Fintype.card (lawData E).J * PS.hilbertFn (E.ι '' A) ((lawData E).a * ν) := by
  refine hilbertFn_le_of_pull (fun j => bind₁ ((lawData E).spec j g))
    (fun j q d hq => (lawData E).isHomogeneous_pull j g hq) (fun q d hq h y hy => ?_) ν
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
  exact ((lawData E).eval_add_eq_zero_iff hq x g).mpr fun j => h j _ ⟨x, hx, rfl⟩

theorem image_add_right_neg (A : Set E.G) (g : E.G) :
    (· + -g) '' ((· + g) '' A) = A := by
  rw [Set.image_image]
  simp

theorem dim_image_add_right (A : Set E.G) (g : E.G) (ha : 1 ≤ (lawData E).a) :
    PS.dim (E.ι '' ((· + g) '' A)) = PS.dim (E.ι '' A) := by
  refine le_antisymm (dim_le_of_le_comp ha (hilbertFn_image_add_right_le A g)) ?_
  have := dim_le_of_le_comp ha (hilbertFn_image_add_right_le ((· + g) '' A) (-g))
  rwa [image_add_right_neg] at this

theorem deg_le_deg_image_add_right (A : Set E.G) (g : E.G) (ha : 1 ≤ (lawData E).a) :
    PS.deg (E.ι '' A) ≤ (Fintype.card (lawData E).J : ℝ) *
      ((lawData E).a : ℝ) ^ PS.dim (E.ι '' A) * PS.deg (E.ι '' ((· + g) '' A)) := by
  have hle : ∀ ν, (PS.hilbertFn (E.ι '' A) ν : ℝ) ≤ (Fintype.card (lawData E).J : ℝ) *
      PS.hilbertFn (E.ι '' ((· + g) '' A)) ((lawData E).a * ν) := by
    intro ν
    have := hilbertFn_image_add_right_le ((· + g) '' A) (-g) ν
    rw [image_add_right_neg] at this
    exact_mod_cast this
  have := deg_le_of_le_comp (Nat.cast_nonneg _) ha hle (dim_image_add_right A g ha).symm
  rwa [dim_image_add_right A g ha] at this

end S7b

end

end SectionConjecture.Masser
