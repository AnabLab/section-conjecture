import SectionConjecture.AbelianVarieties.ClosedDimension
import SectionConjecture.Phase2.HighProjection.Differential
import SectionConjecture.Standard.FiberDimension
import SectionConjecture.Standard.TorsionFinite

/-!
# Fiber dimensions for one quotient step

§3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026), proof of `lemma:projection`.
When a parent `Y` of a marked point `y` is replaced by its image under the quotient by an
abelian subvariety `C`, the local fiber bound for the distinguished subgroup drops by the
dimension of the fibers of the quotient, up to the dimension of `C` modulo the distinguished
subgroup (`eq:projected-fiber-bound`). Everything is stated on rational points, and quotients
are realized as endomorphisms up to isogeny.
-/

open SAV CategoryTheory AlgebraicGeometry

namespace SectionConjecture.Phase2.HighProjection

open AV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}

/-- The dimension of a subset as a natural number. It is only used for irreducible subsets. -/
def dimN (Z : Set G.sch.left) : ℕ := ((topologicalKrullDim Z).unbotD 0).toNat

/-- For irreducible subsets `dimN` is the Krull dimension. -/
theorem dimN_eq {Z : Set G.sch.left} (hZ : IsIrreducible Z) :
    (dimN Z : WithBot ℕ∞) = topologicalKrullDim Z := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : WithBot ℕ∞) = G.dim := ⟨_, G.toTC.finrank_tangentSpace_eq_dim⟩
  have hle : topologicalKrullDim Z ≤ D := by
    rw [hD, ← Subvariety.whole_dim G]
    exact (Topology.IsEmbedding.inclusion (Set.subset_univ Z)).isInducing.topologicalKrullDim_le
  have h0 : 0 ≤ topologicalKrullDim Z := by
    have : IrreducibleSpace Z := isIrreducible_iff_irreducibleSpace.mp hZ
    exact Order.krullDim_nonneg_iff.mpr
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ Z, isClosed_univ⟩⟩
  unfold dimN
  generalize topologicalKrullDim Z = x at hle h0 ⊢
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      rw [← WithBot.coe_natCast, WithBot.coe_le_coe, top_le_iff] at hle
      exact absurd hle (ENat.natCast_ne_top D)
    | coe d => rfl

/-- A natural-number bound on `dimN` is equivalent to the same Krull dimension bound. -/
theorem dimN_le_iff {Z : Set G.sch.left} (hZ : IsIrreducible Z) {n : ℕ} :
    dimN Z ≤ n ↔ topologicalKrullDim Z ≤ n := by
  rw [← dimN_eq hZ, Nat.cast_le]

/-- The natural-number dimension is monotone on irreducible subsets. -/
theorem dimN_mono {Z Z' : Set G.sch.left} (hZ : IsIrreducible Z) (hZ' : IsIrreducible Z')
    (h : Z ⊆ Z') : dimN Z ≤ dimN Z' := by
  rw [dimN_le_iff hZ, dimN_eq hZ']
  exact (Topology.IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

/-- A singleton has natural-number dimension zero. -/
theorem dimN_singleton (x : G.sch.left) : dimN ({x} : Set G.sch.left) = 0 :=
  Nat.le_zero.mp <| (dimN_le_iff isIrreducible_singleton).mpr <| by
    rw [Nat.cast_zero]
    exact topologicalKrullDim_zero_of_discreteTopology _

/-- The map of underlying spaces of the morphism representing an endomorphism. -/
def act {f : G.Point k →+ G.Point k} (hf : Represented f) : G.sch.left ⟶ G.sch.left :=
  hf.choose.left

section act

variable {f : G.Point k →+ G.Point k} (hf : Represented f)

/-- The underlying morphism sends the scheme point of `p` to the scheme point of `f p`. -/
theorem act_image (p : G.Point k) : act hf (image p) = image (f p) := by
  unfold image
  rw [hf.choose_spec]
  rfl

/-- The morphism representing an endomorphism is a closed map. -/
theorem act_isClosedMap : IsClosedMap (act hf) := by
  have : IsProper (act hf ≫ G.sch.hom) := by
    unfold act
    rw [Over.w]
    infer_instance
  have : IsProper (act hf) := IsProper.of_comp _ G.sch.hom
  exact (act hf).isClosedMap

/-- The image of an irreducible subset under a represented endomorphism is irreducible. -/
theorem isIrreducible_act {Z : Set G.sch.left} (hZ : IsIrreducible Z) :
    IsIrreducible (act hf '' Z) :=
  hZ.image _ (act hf).continuous.continuousOn

variable [IsAlgClosed k]

/-- A rational point lies in the image of a closed set exactly when it has a rational lift. -/
theorem mem_act {Z : Set G.sch.left} (hZ : IsClosed Z) {b : G.Point k} :
    image b ∈ act hf '' Z ↔ ∃ a, image a ∈ Z ∧ f a = b := by
  refine ⟨?_, fun ⟨a, ha, h⟩ => ⟨image a, ha, by rw [act_image, h]⟩⟩
  rintro ⟨x, hx, he⟩
  obtain ⟨a, ha⟩ := exists_point_of_nonempty (G := G) (U := Z ∩ act hf ⁻¹' {image b})
    ⟨x, hx, he⟩ (hZ.inter ((isClosed_image b).preimage (act hf).continuous)).isLocallyClosed
  exact ⟨a, ha.1, image_injective ((act_image hf a).symm.trans ha.2)⟩

/-- The image under a composite endomorphism is the successive image under its factors. -/
theorem act_comp {g : G.Point k →+ G.Point k} (hg : Represented g) {Z : Set G.sch.left}
    (hZ : IsClosed Z) : act (hg.comp hf) '' Z = act hg '' (act hf '' Z) := by
  have h1 := act_isClosedMap (hg.comp hf) _ hZ
  have h2 := act_isClosedMap hf _ hZ
  have h3 := act_isClosedMap hg _ h2
  have key (p : G.Point k) :
      image p ∈ act (hg.comp hf) '' Z ↔ image p ∈ act hg '' (act hf '' Z) := by
    rw [mem_act _ hZ, mem_act _ h2]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨f a, (mem_act hf hZ).mpr ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (mem_act hf hZ).mp hb
      exact ⟨a, ha, rfl⟩
  exact (closed_subset_of_points h1 h3 fun p => (key p).mp).antisymm
    (closed_subset_of_points h3 h1 fun p => (key p).mpr)

/-- The fiber dimension theorem for an endomorphism, on rational points. -/
theorem exists_fiber_dim {Z : Set G.sch.left} (hZ : IsClosed Z) (hi : IsIrreducible Z) :
    ∃ n : ℕ, dimN Z = n + dimN (act hf '' Z) ∧
      (∀ p, image p ∈ Z → ∃ C ⊆ Z, IsClosed C ∧ IsIrreducible C ∧ image p ∈ C ∧
        (∀ q, image q ∈ C → f q = f p) ∧ n ≤ dimN C) ∧
      ∃ T : Set G.sch.left, IsClosed T ∧ ¬ Z ⊆ T ∧ ∀ p, image p ∈ Z → image p ∉ T →
        ∀ C ⊆ Z, IsClosed C → IsIrreducible C → image p ∈ C →
          (∀ q, image q ∈ C → f q = f p) → dimN C ≤ n := by
  obtain ⟨n, hdim, hlow, U, hU, ⟨a, haU, haZ⟩, hup⟩ := Standard.exists_fiber_dimension G.sch.hom
    G.sch.hom (act hf) (Over.w hf.choose) hZ hi
  rw [(act_isClosedMap hf _ hZ).closure_eq, ← dimN_eq hi, ← dimN_eq (isIrreducible_act hf hi)]
    at hdim
  refine ⟨n, by exact_mod_cast hdim, fun p hp => ?_, Uᶜ, hU.isClosed_compl,
    fun h => h haZ haU, fun p hp hpT C hCZ hC hCi hpC hq => ?_⟩
  · obtain ⟨C, hCZ, hC, hCi, hpC, hn⟩ := hlow _ hp (isClosed_image p)
    refine ⟨C, fun x hx => (hCZ hx).1, hC, hCi, hpC, fun q hq => ?_, ?_⟩
    · have h : act hf (image q) = act hf (image p) := (hCZ hq).2
      rw [act_image, act_image] at h
      exact image_injective h
    · rw [← dimN_eq hCi] at hn
      exact_mod_cast hn
  · rw [dimN_le_iff hCi]
    refine hup _ ⟨not_not.mp hpT, hp⟩ C (Set.subset_inter hCZ ?_) hC hCi hpC
    rw [act_image]
    refine closed_subset_of_points hC ((isClosed_image _).preimage (act hf).continuous)
      fun q h => ?_
    change act hf (image q) = _
    rw [act_image, hq q h]

end act

variable [IsAlgClosed k]

/-- An irreducible closed set whose points differ from a marked point by elements of the image
of `B` up to torsion lies in one coset of the image of `B`. -/
theorem sub_mem_range [CharZero k] {B : G.Point k →+ G.Point k} (hB : Represented B)
    {K : Set G.sch.left} (hK : IsClosed K) (hi : IsIrreducible K) {y : G.Point k}
    (hy : image y ∈ K) {N : ℕ}
    (hN : 0 < N) (h : ∀ p, image p ∈ K → ∃ t, N • (p - y) = B t) :
    ∀ p, image p ∈ K → ∃ t, p - y = B t := by
  have : Finite {x : G.Point k // N • x = 0} := Standard.finite_nsmul_eq_zero G k hN
  let S : Set G.sch.left := act hB '' Set.univ
  have hS : IsClosed S := act_isClosedMap hB _ isClosed_univ
  have hmem (p : G.Point k) : image p ∈ S ↔ ∃ t, B t = p := by
    rw [mem_act hB isClosed_univ]
    simp
  have hV (t : G.Point k) : IsClosed ((shift (y + t)).left ⁻¹' S) :=
    hS.preimage (shift (y + t)).left.continuous
  have hsub : K ⊆ ⋃ t : {x : G.Point k // N • x = 0}, (shift (y + t.1)).left ⁻¹' S := by
    refine closed_subset_of_points hK (isClosed_iUnion_of_finite fun t => hV _) fun p hp => ?_
    obtain ⟨t, ht⟩ := h p hp
    obtain ⟨t', rfl⟩ := SAV.PowAPI.surj G k hN t
    refine Set.mem_iUnion.mpr ⟨⟨p - y - B t', ?_⟩, ?_⟩
    · rw [smul_sub, ht, map_nsmul, sub_self]
    · rw [Set.mem_preimage, shift_image, hmem]
      exact ⟨t', by rw [← sub_sub, sub_sub_cancel]⟩
  have hgen := hi.isGenericPoint_genericPoint hK
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hsub hgen.mem)
  have hKt : K ⊆ (shift (y + t.1)).left ⁻¹' S := by
    have := closure_minimal (Set.singleton_subset_iff.mpr ht) (hV t.1)
    rwa [hgen.def] at this
  intro p hp
  have h1 := hKt hp
  have h2 := hKt hy
  rw [Set.mem_preimage, shift_image, hmem] at h1 h2
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a - b, by rw [map_sub, ha, hb]; abel⟩

/-- An irreducible closed set in one coset of the image of `B` has at most its dimension. -/
theorem dimN_le_of_sub_mem_range {B : G.Point k →+ G.Point k} (hB : Represented B)
    {K : Set G.sch.left} (hK : IsClosed K) (hi : IsIrreducible K) {y : G.Point k}
    (h : ∀ p, image p ∈ K → ∃ t, p - y = B t) :
    dimN K ≤ dimN (act hB '' (Set.univ : Set G.sch.left)) := by
  have hirr : IrreducibleSpace G.sch.left :=
    inferInstanceAs (IrreducibleSpace G.toTC.toScheme)
  let S : Set G.sch.left := act hB '' Set.univ
  have hS : IsClosed S := act_isClosedMap hB _ isClosed_univ
  have hSi : IsIrreducible S := isIrreducible_act hB (IrreducibleSpace.isIrreducible_univ _)
  have hmem (p : G.Point k) : image p ∈ S ↔ ∃ t, B t = p := by
    rw [mem_act hB isClosed_univ]
    simp
  let τ : G.sch.left ⟶ G.sch.left := (shift (-y)).left
  have hτ (p : G.Point k) : τ (image p) = image (p + y) := by
    rw [← sub_neg_eq_add]
    exact shift_image _ _
  have hτc : IsClosedMap τ := by
    have : IsProper (τ ≫ G.sch.hom) := by
      rw [Over.w (shift (-y))]
      infer_instance
    have : IsProper τ := IsProper.of_comp _ G.sch.hom
    exact τ.isClosedMap
  let K' : Set G.sch.left := τ ⁻¹' K
  have hK' : IsClosed K' := hK.preimage τ.continuous
  have hK'S : K' ⊆ S := closed_subset_of_points hK' hS fun p hp => by
    rw [Set.mem_preimage, hτ] at hp
    obtain ⟨t, ht⟩ := h _ hp
    exact (hmem p).mpr ⟨t, by rw [← ht, add_sub_cancel_right]⟩
  have hKK' : K ⊆ τ '' K' := closed_subset_of_points hK (hτc _ hK') fun p hp =>
    ⟨image (p - y), by rw [Set.mem_preimage, hτ, sub_add_cancel]; exact hp,
      by rw [hτ, sub_add_cancel]⟩
  change dimN K ≤ dimN S
  rw [dimN_le_iff hi]
  refine (Topology.IsEmbedding.inclusion hKK').isInducing.topologicalKrullDim_le.trans ?_
  rw [Set.image_eq_range]
  refine topologicalKrullDim_range (τ.continuous.comp continuous_subtype_val)
    (hτc.comp hK'.isClosedMap_subtype_val) ?_
  rw [dimN_eq hSi]
  exact (Topology.IsEmbedding.inclusion hK'S).isInducing.topologicalKrullDim_le

/-- An irreducible closed set of dimension zero in a finite set of cosets is a point. This is
`sub_mem_range` for the trivial subgroup. -/
theorem dimN_eq_zero [CharZero k] {K : Set G.sch.left} (hK : IsClosed K) (hi : IsIrreducible K)
    {y : G.Point k} (hy : image y ∈ K) {N : ℕ} (hN : 0 < N)
    (h : ∀ p, image p ∈ K → N • (p - y) = 0) : dimN K = 0 := by
  have hsub := sub_mem_range (B := 0) Represented.zero hK hi hy hN
    fun p hp => ⟨0, by rw [h p hp, map_zero]⟩
  have hKy : K ⊆ {image y} := closed_subset_of_points hK (isClosed_image y) fun p hp => by
    obtain ⟨t, ht⟩ := hsub p hp
    rw [AddMonoidHom.zero_apply, sub_eq_zero] at ht
    rw [ht, Set.mem_singleton_iff]
  rw [hKy.antisymm (Set.singleton_subset_iff.mpr hy), dimN_singleton]

/-- **The fiber bound of the projected parent** (`eq:projected-fiber-bound`). Here `D` is the
limit of the violating subvarieties, `ψ` the quotient by the image of `B`, `q` the quotient by
the distinguished subgroup and `χ` the quotient by both, each up to isogeny. The number `n`
bounds the local fibers of `q` on `D` at the marked point `y`. -/
theorem dimN_le_of_fiber [CharZero k] {D : Set G.sch.left} (hD : IsClosed D) (hDi : IsIrreducible D)
    {y : G.Point k} (hy : image y ∈ D) {q θ B : G.Point k →+ G.Point k} (hq : Represented q)
    (hθ : Represented θ) (hB : Represented B) {N : ℕ} (hN : 0 < N)
    (hθq : ∀ x, θ x = 0 → ∃ t, N • q x = q (B t)) {n : ℕ}
    (hn : ∀ K ⊆ D, IsClosed K → IsIrreducible K → image y ∈ K →
      (∀ p, image p ∈ K → q p = q y) → dimN K ≤ n) :
    dimN D ≤ dimN (act hθ '' D) + n +
      dimN (act (hq.comp hB) '' (Set.univ : Set G.sch.left)) := by
  obtain ⟨a, ha, hlow, -⟩ := exists_fiber_dim hθ hD hDi
  obtain ⟨K, hKD, hK, hKi, hyK, hKθ, haK⟩ := hlow y hy
  obtain ⟨b, hb, hlow', -⟩ := exists_fiber_dim hq hK hKi
  obtain ⟨K', hK'K, hK', hK'i, hyK', hK'q, hbK'⟩ := hlow' y hyK
  have h1 := hn K' (hK'K.trans hKD) hK' hK'i hyK' hK'q
  have h2 : dimN (act hq '' K) ≤ dimN (act (hq.comp hB) '' (Set.univ : Set G.sch.left)) := by
    have hqK := act_isClosedMap hq _ hK
    have hqKi := isIrreducible_act hq hKi
    refine dimN_le_of_sub_mem_range (hq.comp hB) hqK hqKi (y := q y) ?_
    refine sub_mem_range (hq.comp hB) hqK hqKi ((mem_act hq hK).mpr ⟨y, hyK, rfl⟩) hN ?_
    intro p hp
    obtain ⟨x, hx, rfl⟩ := (mem_act hq hK).mp hp
    obtain ⟨t, ht⟩ := hθq (x - y) (by rw [map_sub, hKθ x hx, sub_self])
    exact ⟨t, by rw [← map_sub, ht]; rfl⟩
  omega

end

end SectionConjecture.Phase2.HighProjection
