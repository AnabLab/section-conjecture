import SectionConjecture.Phase2.PrefixSequence
import SectionConjecture.Phase2.PoincareIdempotent
import SectionConjecture.Phase2.LowProjection.Evaluation
import SectionConjecture.Phase2.HighProjection.CopiesMatrix
import SectionConjecture.Phase2.Northcott
import SectionConjecture.AbelianVarieties.PointField
import SectionConjecture.AbelianVarieties.Subvariety.Component
import SectionConjecture.Phase2.CopiesRank
import OAI.NumberTheory.ShaAV.Pow.Points

/-!
# Projections of sequence data with a low factor

The projection reduction of §3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026),
`lemma:projection`, applied to data with a low factor. All factors stay in one abelian variety
`G`, since a quotient of `G` is isogenous to an abelian subvariety. The limit projector becomes
a real matrix `∑ a, w a • F a` of endomorphisms of `G`.

* If the low factor disappears, the remaining data are all-high, and the height bound of §4
  for a real matrix with the projection exclusion gives a contradiction.
* If the low factor survives, its marked points take each value finitely often
  (`false_of_fixed_low_point`, §5, `lemma:fixed-low-point`). So the low auxiliary variety of §5
  has positive dimension.

The result is `exists_low_projection_excluded`.
-/

open SAV CategoryTheory AlgebraicGeometry
open Filter (Tendsto atTop)
open scoped Topology

namespace SectionConjecture.Phase2

open AV

section Avoid

variable {k : Type} [Field k] {G : AbVar k}

open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.SubsetDimensionDrop in
/-- A proper closed subset of an irreducible subset of an abelian variety has smaller
dimension. -/
theorem topologicalKrullDim_lt_of_subset_ne {S T : Set G.sch.left} (hS : IsClosed S)
    (hT : IsIrreducible T) (h : S ⊆ T) (hne : S ≠ T) :
    topologicalKrullDim S < topologicalKrullDim T := by
  obtain ⟨n, hn⟩ := exists_nat_eq_topologicalKrullDim hT
  have : IrreducibleSpace T := isIrreducible_iff_irreducibleSpace.mp hT
  have hlt := properClosed_topologicalKrullDim_lt (X := T) (Subtype.val ⁻¹' S)
    (hS.preimage continuous_subtype_val) (fun he => hne (h.antisymm fun x hx =>
      (he.symm ▸ Set.mem_univ (⟨x, hx⟩ : T) : (⟨x, hx⟩ : T) ∈ Subtype.val ⁻¹' S))) n hn.le
  rw [hn]
  refine lt_of_le_of_lt ?_ hlt
  let f : S → (Subtype.val ⁻¹' S : Set T) := fun x => ⟨⟨x.1, h x.2⟩, x.2⟩
  have hf : Topology.IsInducing f :=
    Topology.IsInducing.of_comp (f := f) (g := fun x => (x.1.1 : G.sch.left)) (by fun_prop)
      (by fun_prop) Topology.IsInducing.subtypeVal
  exact hf.topologicalKrullDim_le

/-- An irreducible closed set of dimension zero has at most one rational point. -/
theorem eq_of_topologicalKrullDim_le_zero {S : Set G.sch.left} (hi : IsIrreducible S)
    (hd : topologicalKrullDim S ≤ 0) {a b : G.Point k} (ha : image a ∈ S) (hb : image b ∈ S) :
    a = b := by
  have h (c : G.Point k) (hc : image c ∈ S) : {image c} = S := by
    by_contra hne
    have := topologicalKrullDim_lt_of_subset_ne (isClosed_image c) hi
      (Set.singleton_subset_iff.mpr hc) hne
    exact (this.trans_le hd).not_ge
      (topologicalKrullDim_nonneg_of_isIrreducible isIrreducible_singleton)
  exact image_injective (Set.mem_singleton_iff.mp ((h b hb).symm ▸ ha))

variable [IsAlgClosed k]

/-- **Avoidance after a projection**, §3, `lemma:projection` (`03-tangent.tex`, lines 127–129).
Points of an abelian subvariety `W` that eventually avoid each proper torsion coset of `W` have
images that eventually avoid each torsion coset whose subgroup does not contain the image of `W`:
the inverse image of such a coset in `W` lies in finitely many proper torsion cosets. -/
theorem eventually_notMem_torsionCoset_map [CharZero k] (W : Subvariety G)
    {y : ℕ → G.Point k} (hy : ∀ i, y i ∈ W.points)
    (havoid : ∀ C : TorsionCoset G, C.B.dim < W.dim → ∀ᶠ i in atTop, y i ∉ C.points)
    {g : G.Point k →+ G.Point k} (hg : Represented g) (C : TorsionCoset G)
    (hproper : ∃ t ∈ W.points, g t ∉ C.B.points) : ∀ᶠ i in atTop, g (y i) ∉ C.points := by
  obtain ⟨f, hf⟩ := hg
  let S := W.carrier ∩ f.left ⁻¹' C.B.carrier
  have hS : IsClosed S := W.closed.inter (C.B.closed.preimage f.left.continuous)
  have hm (x : G.Point k) : image x ∈ S ↔ x ∈ W.points ∧ g x ∈ C.B.points := by
    change image x ∈ W.carrier ∧ f.left (image x) ∈ C.B.carrier ↔ _
    rw [left_image_of_represented hf]
    rfl
  have h₀ : image (0 : G.Point k) ∈ S := (hm 0).mpr (by simp)
  have hsub (a b : G.Point k) (ha : image a ∈ S) (hb : image b ∈ S) :
      image (a - b) ∈ S := (hm (a - b)).mpr ⟨W.points.sub_mem ((hm a).mp ha).1 ((hm b).mp hb).1, by
        rw [map_sub]
        exact C.B.points.sub_mem ((hm a).mp ha).2 ((hm b).mp hb).2⟩
  let B := identityComponent S hS h₀ hsub
  have hBS : B.carrier ⊆ S := connectedComponentIn_subset _ _
  have hB : B.dim < W.dim := by
    refine topologicalKrullDim_lt_of_subset_ne B.closed W.irreducible
      (hBS.trans Set.inter_subset_left) fun he => ?_
    obtain ⟨t, ht, htC⟩ := hproper
    exact htC ((hm t).mp (hBS (he.symm ▸ ht))).2
  obtain ⟨a, ha, haS⟩ := exists_nsmul_mem_identityComponent hS h₀ hsub
  obtain ⟨b, hb, hτ⟩ := C.torsion
  let N := a * b
  have hN : 0 < N := Nat.mul_pos ha hb
  have hNB {x : G.Point k} (hxW : x ∈ W.points) (hx : g x ∈ C.points) : N • x ∈ B.points := by
    rw [show N = a * b from rfl, mul_smul]
    apply haS
    apply (hm (b • x)).mpr
    refine ⟨W.points.nsmul_mem hxW b, ?_⟩
    have hp := C.B.points.nsmul_mem (show g x - C.τ ∈ C.B.points from hx) b
    rw [smul_sub, hτ, sub_zero] at hp
    rwa [map_nsmul]
  let T : Set (G.Point k) := {x | N • x = 0}
  have : Finite T := (PowAPI.finite G k hN).to_subtype
  let C' (t : T) : TorsionCoset G := ⟨B, t.val, N, hN, t.property⟩
  have hav : ∀ᶠ i in atTop, ∀ t : T, y i ∉ (C' t).points := Filter.eventually_all.mpr
    fun t => havoid (C' t) hB
  filter_upwards [hav] with i hi
  intro hC
  obtain ⟨z, hz⟩ := (B.range_embed (N • y i)).mpr (hNB (hy i) hC)
  obtain ⟨w, hw⟩ := PowAPI.surj B.variety k hN z
  change N • w = z at hw
  let t : T := ⟨y i - B.embed w, by
    change N • (y i - B.embed w) = 0
    rw [smul_sub, ← map_nsmul, hw, hz, sub_self]⟩
  apply hi t
  change y i - (y i - B.embed w) ∈ B.points
  rw [sub_sub_cancel]
  exact (B.range_embed _).mp ⟨w, rfl⟩

end Avoid

section Low

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- The small-projection condition after the projection reduction, §3, `lemma:projection`
(`03-tangent.tex`, lines 87–99): the identity `Φ'π = Φ'πΦ` of `exists_high_projection_excluded`
turns the limit `eq:forbidden-sequence` into the same limit for the projected points. -/
theorem tendsto_normalizedHighImage_of_factor {G : AbVar k} {s m t r n : ℕ} (hn : 0 < n)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : G.Point k →+ V) (hh : IsHeightNorm h)
    (e : Fin s → (G.Point k →+ G.Point k)) (E : Fin m → (G.Point k →+ G.Point k)) (z : Fin m → ℝ)
    (y : ℕ → Fin s → G.Point k) (R : ℕ → Fin s → ℝ)
    (hΦ : ∀ l, Tendsto (fun i => highResidual h n e E z (y i) (R i) l) atTop (𝓝 0))
    (κ : Fin t → Fin s) {π : Fin t → (G.Point k →+ G.Point k)} (hπ : ∀ j, Represented (π j))
    {F : Fin r → Fin t → Fin t → (G.Point k →+ G.Point k)} (hF : ∀ a l j, Represented (F a l j))
    (w : Fin r → ℝ)
    (hfactor : ∀ (x : Fin s → G.Point k) (R : Fin s → ℝ) (l : Fin t),
      ((n : ℝ) ^ 2) • normalizedHighImage h F w (fun j => π j (x (κ j))) (R ∘ κ) l =
        ∑ a, ∑ j, w a • highResidual (h.comp ((F a l j).comp (π j))) n e E z x R (κ j))
    (l : Fin t) :
    Tendsto (fun i => normalizedHighImage h F w (fun j => π j (y i (κ j))) (R i ∘ κ) l)
      atTop (𝓝 0) := by
  have hterm (a : Fin r) (j : Fin t) := (tendsto_highResidual_comp h hh n e E z y R (κ j)
    (hΦ (κ j)) ((hF a l j).comp (hπ j))).const_smul (w a)
  have hsum := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun j _ => hterm a j
  have hn' : (n : ℝ) ^ 2 ≠ 0 := by positivity
  simp only [smul_zero, Finset.sum_const_zero, ← hfactor] at hsum
  have hdiv := hsum.const_smul (((n : ℝ) ^ 2)⁻¹)
  rw [smul_zero] at hdiv
  exact hdiv.congr fun i => inv_smul_smul₀ hn' _

/-- A real matrix with the projection exclusion cannot send normalized all-high points to zero.
This is the conclusion of the proof of `thm:all-high` (§4, `04-high.tex`, lines 353–433) from
the uniform lower bound at rational matrices near the limit. -/
theorem false_of_high_projection_excluded [Algebra k ℂ] {G : AbVar k}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) {s m : ℕ} [Nonempty (Fin s)]
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (y : ℕ → Fin s → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (R : ℕ → Fin s → ℝ) (hR : ∀ i l, 1 ≤ R i l)
    (hbound : ∀ l, ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (hgrow : ∀ l, Tendsto (fun i => R i l) atTop atTop)
    (hlower : ∀ l, ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖(R i l)⁻¹ • h (y i l)‖)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (w : Fin m → ℝ) (hexcl : HighProjectionExcluded Y y F hF w)
    (hsmall : ∀ l, Tendsto (fun i => normalizedHighImage h F w (y i) (R i) l) atTop (𝓝 0)) :
    False := by
  have hlim := tendsto_sum_norm_normalizedHighImage h hh y R hbound F hF w hsmall
  obtain ⟨c, hc, hlb⟩ := eventually_le_sum_norm_normalizedHighImage h hh Y hYc hYi y hy
    R hR hbound hsep hgrow hlower F hF w hexcl
  have hdense : DenseRange (fun q : Fin m → ℚ => fun a => (q a : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq₁, hq₂⟩ := hdense.mem_nhds (hlb.and (hlim.eventually (gt_mem_nhds hc)).curry)
  obtain ⟨i, hle, hlt⟩ := ((hq₁ fun a => ⟨q a, rfl⟩).and hq₂).exists
  exact (not_lt_of_ge hle) hlt

omit [Algebra.IsAlgebraic ℚ k] in
/-- Every abelian subvariety is the image of a represented endomorphism. This is
`AllHigh.exists_endomorphism_range`, under the name used in this file. -/
theorem exists_represented_points_iff {G : AbVar k} (A : Subvariety G) :
    ∃ f : G.Point k →+ G.Point k, Represented f ∧ ∀ q, q ∈ A.points ↔ ∃ t, f t = q :=
  AllHigh.exists_endomorphism_range A

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- A point lies in the translate of an abelian subvariety by itself. -/
theorem image_mem_shift_preimage {G : AbVar k} (A : Subvariety G) (p : G.Point k) :
    image p ∈ (shift p).left ⁻¹' A.carrier := by
  change (shift p).left (image p) ∈ A.carrier
  rw [shift_image, sub_self]
  exact A.zero

omit [Algebra.IsAlgebraic ℚ k] in
/-- An endomorphism taking a point of `A` outside the smaller torsion cosets to torsion vanishes
on `A`, so its composite with every endomorphism with values in `A` is zero.
This is the evaluation argument in §5, proof of `lemma:fixed-low-point` (`05-minimal.tex`,
lines 251–253), of *The Abelian Zilber–Pink Conjecture* (24 September 2026). -/
theorem comp_eq_zero_of_nsmul_apply_eq_zero {G : AbVar k} (A : Subvariety G) {p : G.Point k}
    (hpA : p ∈ A.points) (havoid : ∀ C : TorsionCoset G, C.B.dim < A.dim → p ∉ C.points)
    {φ : G.Point k →+ G.Point k} (hφ : Represented φ) {n : ℕ} (hn : 0 < n) (h0 : n • φ p = 0)
    {B : G.Point k →+ G.Point k} (hBA : ∀ t, B t ∈ A.points) : φ.comp B = 0 := by
  have hbot (x : G.Point k) : x ∈ (Subvariety.bot G).points ↔ x = 0 :=
    ⟨fun hx => image_injective hx, fun hx => hx ▸ (Subvariety.bot G).points.zero_mem⟩
  by_contra hne
  obtain ⟨t, ht⟩ : ∃ t, φ (B t) ≠ 0 := by
    by_contra! h
    exact hne (AddMonoidHom.ext h)
  obtain ⟨u, rfl⟩ := PowAPI.surj G k hn t
  let C : TorsionCoset G := ⟨Subvariety.bot G, 0, 1, one_pos, smul_zero 1⟩
  obtain ⟨i, hi⟩ := (eventually_notMem_torsionCoset_map A (y := fun _ => p) (fun _ => hpA)
    (fun C hC => Filter.Eventually.of_forall fun _ => havoid C hC) (hφ.nsmul n) C
    ⟨B u, hBA u, fun hu => ht (by
      rw [map_nsmul, map_nsmul]
      exact (hbot _).mp hu)⟩).exists
  apply hi
  change n • φ p - 0 ∈ (Subvariety.bot G).points
  rw [h0, sub_zero]
  exact (hbot 0).mpr rfl

/-- **Evaluation at a point outside the smaller torsion cosets**, §5 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026), proof of `lemma:fixed-low-point` (`05-minimal.tex`, lines
245–254), with §2, `lemma:real-calculus`. Let `p` be a point of an abelian subvariety `A` which
lies in no torsion coset of smaller dimension, and let `B` be an endomorphism with values in
`A`. Take one entry `(l, j)` of a family of matrices `F a` of endomorphisms. If the real
combination `∑ a, w a • F a l j` sends `p` to zero in the real height space, then the
differential of `∑ a, w a • (F a l j ∘ B)` is zero.

A homomorphism from `A` which takes `p` to torsion is zero: otherwise `p` lies in a torsion coset
of the identity component of its kernel. So evaluation at `p` is injective on `Hom(A, G) ⊗ ℚ`,
and on `Hom(A, G) ⊗ ℝ`, as `ℝ` is flat over `ℚ`. The height norm is injective on the real span of
finitely many points: a nonzero real vector in its kernel would give infinitely many points of
one finitely generated group, near the line it spans, with bounded height norm, against
Northcott's theorem. Hence `∑ a, w a • F a l j` vanishes on `A` in `Hom(A, G) ⊗ ℝ`, so
`∑ a, w a • (F a l j ∘ B) = 0` in `End(G) ⊗ ℝ`, and the differential is additive.

The formal proof applies `sum_smul_eq_zero_of_finite_norm_le` to `φ ↦ h (φ p)` and
`φ ↦ d(φ ∘ B)` on represented endomorphisms: Northcott makes the finitely generated height image
a lattice, and the second map extends real linearly from this lattice because it kills the
kernel of the first map by the torsion evaluation argument. -/
theorem sum_highDifferential_apply_eq_zero [Algebra k ℂ] {G : AbVar k}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) {s m : ℕ}
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (w : Fin m → ℝ) (l j : Fin s) (A : Subvariety G) (p : G.Point k) (hpA : p ∈ A.points)
    (havoid : ∀ C : TorsionCoset G, C.B.dim < A.dim → p ∉ C.points)
    (hzero : ∑ a, w a • h (F a l j p) = 0)
    {B : G.Point k →+ G.Point k} (hB : Represented B) (hBA : ∀ t, B t ∈ A.points)
    (v : HighLie G) :
    ∑ a, (w a : ℂ) • highDifferential ((hF a l j).comp hB) v = 0 := by
  obtain ⟨D, hD⟩ := exists_lieRep_highLie (G := G) fun f hf => Standard.exists_regular hf
  let f (a : Fin m) : HighProjection.endRing G := ⟨F a l j, hF a l j⟩
  let ev : HighProjection.endRing G →+ G.Point k :=
    (AddMonoidHom.eval p).comp (HighProjection.endRing G).subtype.toAddMonoidHom
  let d : HighProjection.endRing G →+ Module.End ℂ (HighLie G) :=
    D.D.toAddMonoidHom.comp (AddMonoidHom.mulRight ⟨B, hB⟩)
  have key : ∑ a, (w a : ℂ) • d (f a) = 0 := by
    refine sum_smul_eq_zero_of_finite_norm_le (h.comp ev) d (fun x hx => ?_) f (fun R => ?_) w
      hzero
    · obtain ⟨n, hn, h0⟩ := hh.exists_nsmul_eq_zero hx
      have hxB : x * ⟨B, hB⟩ = 0 :=
        Subtype.ext (comp_eq_zero_of_nsmul_apply_eq_zero A hpA havoid x.2 hn h0 hBA)
      change D.D (x * ⟨B, hB⟩) = 0
      rw [hxB, map_zero]
    · refine ((hh.finite_norm_le (Set.finite_range fun a => ev (f a)) R).image h).subset ?_
      rintro _ ⟨x, ⟨hx, hR⟩, rfl⟩
      refine ⟨ev x, ⟨?_, hR⟩, rfl⟩
      have := AddSubgroup.mem_map_of_mem ev hx
      rwa [AddMonoidHom.map_closure, ← Set.range_comp] at this
  have hv := congrArg (fun T : Module.End ℂ (HighLie G) => T v) key
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at hv
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hv
  rw [hD]
  rfl

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The differential of a represented endomorphism does not depend on the proof that it is
represented. -/
theorem highDifferential_congr [Algebra k ℂ] {G : AbVar k} {g : G.Point k →+ G.Point k}
    (h₁ h₂ : Represented g) : highDifferential h₁ = highDifferential h₂ :=
  rfl

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- With only one column `l₀`, the projection exclusion fails for a nonzero direction `B` on
which the real matrix vanishes, that is, if the differential of
`∑ a, w a • (F a l₀ l₀ ∘ B l₀)` is zero: take the marked points themselves as the subsets. -/
theorem HighProjectionExcluded.false_of_single [Algebra k ℂ] {G : AbVar k} {s m : ℕ}
    {Y : Fin s → Set G.sch.left} {y : ℕ → Fin s → G.Point k}
    {F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)} {hF : ∀ a l j, Represented (F a l j)}
    {w : Fin m → ℝ} (hexcl : HighProjectionExcluded Y y F hF w) (hy : ∀ i l, image (y i l) ∈ Y l)
    (l₀ : Fin s) (hl₀ : ∀ l, l = l₀) (C : Fin s → Subvariety G)
    (B : Fin s → (G.Point k →+ G.Point k)) (hB : ∀ j, Represented (B j))
    (hC : ∀ j p, p ∈ (C j).points ↔ ∃ t, B j t = p) (hB0 : ∃ j, B j ≠ 0)
    (hzero : ∀ v, ∑ a, (w a : ℂ) • highDifferential ((hF a l₀ l₀).comp (hB l₀)) v = 0) :
    False := by
  obtain ⟨i, hi⟩ := (hexcl C B hB hC hB0).exists
  have hlt := hi (fun l => {image (y i l)}) fun l =>
    ⟨isClosed_image _, isIrreducible_singleton, Set.mem_singleton _, by
      rintro _ rfl
      exact ⟨hy i l, image_mem_shift_preimage (C l) (y i l)⟩⟩
  rw [Submodule.span_eq_bot.mpr, finrank_bot, Nat.cast_zero] at hlt
  · exact hlt.not_ge (Finset.sum_nonneg fun _ _ =>
      topologicalKrullDim_nonneg_of_isIrreducible isIrreducible_singleton)
  rintro _ ⟨x, rfl⟩
  funext l
  simp only [Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hl₀ l, hl₀ j]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (hzero (x l₀))
  exact congrArg (fun φ : HighLie G →ₗ[ℂ] HighLie G => (w a : ℂ) • φ (x l₀))
    (highDifferential_congr _ _)

/-- The order of the columns of `c` copies of `t` columns, through `finProdFinEquiv`: an
earlier column lies in an earlier copy, or in the same copy at an earlier place. -/
theorem lt_or_eq_and_lt_of_finProdFinEquiv {c t : ℕ} {q q' : Fin (c * t)} (h : q < q') :
    (finProdFinEquiv.symm q).1 < (finProdFinEquiv.symm q').1 ∨
      ((finProdFinEquiv.symm q).1 = (finProdFinEquiv.symm q').1 ∧
        (finProdFinEquiv.symm q).2 < (finProdFinEquiv.symm q').2) := by
  simp only [finProdFinEquiv_symm_apply, Fin.lt_def, Fin.ext_iff, Fin.coe_divNat,
    Fin.coe_modNat]
  rw [Fin.lt_def] at h
  by_cases hd : (q : ℕ) / t = (q' : ℕ) / t
  · right
    refine ⟨hd, ?_⟩
    have h1 := Nat.div_add_mod (q : ℕ) t
    have h2 := Nat.div_add_mod (q' : ℕ) t
    rw [hd] at h1
    omega
  · left
    exact lt_of_le_of_ne (Nat.div_le_div_right h.le) hd

/-- **Interleaved subsequences**, §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026),
proof of `lemma:fixed-low-point` (`05-minimal.tex`, lines 278–284). Let the scales `R i l` of `t`
columns tend to infinity, each column of smaller order than the next. Then `c` subsequences can be
chosen so that, with the copies put one after the other, every scale is of smaller order than
every later one: choose each copy so far out that its smallest scale is much larger than the
largest scale of the previous copy. The column `q` of the copies is the column
`(finProdFinEquiv.symm q).2` of the copy `(finProdFinEquiv.symm q).1`. -/
theorem exists_interleaved_subsequences {t : ℕ} (R : ℕ → Fin t → ℝ) (hR : ∀ i l, 1 ≤ R i l)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (hgrow : ∀ l, Tendsto (fun i => R i l) atTop atTop) (c : ℕ) :
    ∃ φ : Fin c → ℕ → ℕ, (∀ j, StrictMono (φ j)) ∧ ∀ q q' : Fin (c * t), q < q' →
      Tendsto (fun i => R (φ (finProdFinEquiv.symm q).1 i) (finProdFinEquiv.symm q).2 /
        R (φ (finProdFinEquiv.symm q').1 i) (finProdFinEquiv.symm q').2) atTop (𝓝 0) := by
  -- `B N` bounds every scale at an index at most `N`.
  let B : ℕ → ℝ := fun N => ∑ n ∈ Finset.range (N + 1), ∑ l, R n l
  have hpos (n : ℕ) (l : Fin t) : 0 < R n l := zero_lt_one.trans_le (hR n l)
  have hBmono : Monotone B := fun N N' hN => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.succ_le_succ hN))
    fun n _ _ => Finset.sum_nonneg fun l _ => (hpos n l).le
  have hRB (n : ℕ) (l : Fin t) : R n l ≤ B n :=
    (Finset.single_le_sum (fun l _ => (hpos n l).le) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun n => ∑ l, R n l)
        (fun n _ => Finset.sum_nonneg fun l _ => (hpos n l).le)
        (Finset.self_mem_range_succ n))
  have hB0 (N : ℕ) : 0 ≤ B N :=
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun l _ => (hpos n l).le
  -- The next index makes every scale larger than `(N + 1) * B N`.
  have hex (N : ℕ) : ∃ k, N < k ∧ ∀ l, ((N : ℝ) + 1) * B N ≤ R k l := by
    obtain ⟨k, hk, hkN⟩ := ((Filter.eventually_all.2 fun l =>
      (hgrow l).eventually_ge_atTop (((N : ℝ) + 1) * B N)).and
        (Filter.eventually_gt_atTop N)).exists
    exact ⟨k, hkN, hk⟩
  choose ψ hψlt hψ using hex
  let g : ℕ → ℕ := fun n => ψ^[n] 0
  have hg_succ (n : ℕ) : g (n + 1) = ψ (g n) := Function.iterate_succ_apply' ψ n 0
  have hgmono : StrictMono g := strictMono_nat_of_lt_succ fun n => by
    rw [hg_succ]; exact hψlt _
  -- Scales at a later index of `g` dominate `(g a + 1) * B (g a)`.
  have hlater {a b : ℕ} (hab : a < b) (l : Fin t) :
      ((g a : ℝ) + 1) * B (g a) ≤ R (g b) l := by
    obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
    rw [hg_succ]
    refine le_trans ?_ (hψ (g d) l)
    have hle : g a ≤ g d := hgmono.monotone (by omega)
    exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hle) (hBmono hle) (hB0 _)
      (by positivity)
  refine ⟨fun j i => g (c * i + j), fun j a b hab => hgmono ?_, fun q q' hqq' => ?_⟩
  · have hc : 0 < c := Nat.zero_lt_of_lt j.isLt
    have := Nat.mul_lt_mul_of_pos_left hab hc
    omega
  rcases lt_or_eq_and_lt_of_finProdFinEquiv hqq' with hj | ⟨hj, hl⟩
  · -- Different copies: the ratio is at most `1 / (i + 1)`.
    refine squeeze_zero (fun i => div_nonneg (hpos _ _).le (hpos _ _).le) (fun i => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    set a := c * i + ((finProdFinEquiv.symm q).1 : ℕ)
    set b := c * i + ((finProdFinEquiv.symm q').1 : ℕ)
    have hab : a < b := by simp only [a, b]; exact Nat.add_lt_add_left hj _
    have hga : (i : ℝ) + 1 ≤ (g a : ℝ) + 1 := by
      have hc : 0 < c := Nat.zero_lt_of_lt (finProdFinEquiv.symm q).1.isLt
      have hia : i ≤ a := le_trans (Nat.le_mul_of_pos_left i hc) (Nat.le_add_right _ _)
      exact_mod_cast Nat.succ_le_succ (hia.trans (hgmono.id_le a))
    have hBa : 0 < B (g a) := (hpos (g a) (finProdFinEquiv.symm q).2).trans_le (hRB _ _)
    rw [div_le_iff₀ (hpos _ _)]
    calc R (g a) (finProdFinEquiv.symm q).2 ≤ B (g a) := hRB _ _
      _ = 1 / ((g a : ℝ) + 1) * (((g a : ℝ) + 1) * B (g a)) := by field_simp
      _ ≤ 1 / ((i : ℝ) + 1) * R (g b) (finProdFinEquiv.symm q').2 :=
        mul_le_mul (one_div_le_one_div_of_le (by positivity) hga) (hlater hab _)
          (by positivity) (by positivity)
  · -- The same copy: the separation of the columns along a subsequence.
    have hc : 0 < c := Nat.zero_lt_of_lt (finProdFinEquiv.symm q).1.isLt
    have hsub : Tendsto (fun i => g (c * i + ((finProdFinEquiv.symm q).1 : ℕ))) atTop atTop :=
      hgmono.tendsto_atTop.comp (Filter.tendsto_atTop_mono (fun i => le_trans
        (Nat.le_mul_of_pos_left i hc) (Nat.le_add_right _ _)) Filter.tendsto_id)
    have := (hsep _ _ hl).comp hsub
    simpa only [hj, Function.comp_def] using this

/-- A represented endomorphism applied after the real matrix keeps the normalized images tending
to zero, by the comparison of height norms of §2, `lemma:real-calculus`. -/
theorem tendsto_normalizedHighImage_comp {G : AbVar k} {s m : ℕ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (w : Fin m → ℝ)
    (y : ℕ → Fin s → G.Point k) (R : ℕ → Fin s → ℝ) (l : Fin s)
    (hlim : Tendsto (fun i => normalizedHighImage h F w (y i) (R i) l) atTop (𝓝 0))
    {g : G.Point k →+ G.Point k} (hg : Represented g) :
    Tendsto (fun i => normalizedHighImage (h.comp g) F w (y i) (R i) l) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hh.exists_norm_sum_smul_map_le hh hg
  refine squeeze_zero_norm (a := fun i => C * ‖normalizedHighImage h F w (y i) (R i) l‖)
    (fun i => ?_) (by simpa using hlim.norm.const_mul C)
  simpa only [normalizedHighImage, Fintype.sum_prod_type, smul_smul, AddMonoidHom.comp_apply]
    using hC Finset.univ (fun q : Fin m × Fin s => w q.1 * (R i q.2)⁻¹)
      (fun q => F q.1 l q.2 (y i q.2))

-- The statement keeps the section's `[Algebra.IsAlgebraic ℚ k]`, although the proof does not
-- use it.
set_option linter.unusedSectionVars false in
/-- **The real matrix of the copies**, §5 of *The Abelian Zilber–Pink Conjecture* (24 September
2026), proof of `lemma:fixed-low-point` (`05-minimal.tex`, lines 286–306), with §2,
`lemma:real-calculus` (`02-sequences.tex`, lines 32–81). Let `Φ = ∑ a, w a • F a` act on `t + 1`
columns, the column `0` being low. Take `c` copies of the high columns: the column `q` of the
copies is the column `(finProdFinEquiv.symm q).2.succ` of the copy `(finProdFinEquiv.symm q).1`.
Let `T` send `(v_0, v_1, …, v_c)` to `(Φ (v_0, v_j))_j` and let `π₊` forget `v_0`. On the Lie
algebras `π₊ (ker T)` is the space `V_*` of the tuples `(v_1, …, v_c)` for which some `v_0` puts
every `(v_0, v_j)` in the kernel of `Φ`. The projector `Φ_* = ∑ a, w' a • F' a` with kernel `V_*`,
orthogonal for a polarization, satisfies `Φ_* π₊ = Φ_* π₊ T^† T`, with `T^†` the generalized
inverse of `lemma:real-calculus`. The real matrix `∑ b, μ b • M b = Φ_* π₊ T^†` then gives the
identity of normalized images below, for points whose low coordinate and low scale agree in all
copies. The proof is in `HighProjection.exists_copies_matrix`, where the projector and the
generalized inverse come from semisimplicity of the real endomorphism algebra instead of
polarization adjoints. -/
theorem exists_copies_projector [Algebra k ℂ] {G : AbVar k} {t m : ℕ}
    (F : Fin m → Fin (t + 1) → Fin (t + 1) → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (w : Fin m → ℝ) (c : ℕ) :
    ∃ (m' : ℕ) (F' : Fin m' → Fin (c * t) → Fin (c * t) → (G.Point k →+ G.Point k))
      (hF' : ∀ a q q', Represented (F' a q q')) (w' : Fin m' → ℝ) (r : ℕ)
      (M : Fin r → Fin (c * t) → Fin c → Fin (t + 1) → (G.Point k →+ G.Point k))
      (_ : ∀ b q j l, Represented (M b q j l)) (μ : Fin r → ℝ),
      (∀ v : Fin (c * t) → HighLie G,
        (∀ q, ∑ a, ∑ q', (w' a : ℂ) • highDifferential (hF' a q q') (v q') = 0) ↔
          ∃ v₀ : HighLie G, ∀ (j : Fin c) (l : Fin (t + 1)),
            ∑ a, ∑ l', (w a : ℂ) • highDifferential (hF a l l')
              ((Fin.cons v₀ fun ℓ => v (finProdFinEquiv (j, ℓ)) : Fin (t + 1) → HighLie G) l') =
                0) ∧
      ∀ {T : Type} [AddCommGroup T] [Module ℝ T] (h : G.Point k →+ T)
        (x : Fin c → Fin (t + 1) → G.Point k) (ρ : Fin c → Fin (t + 1) → ℝ),
        (∀ j j', x j 0 = x j' 0) → (∀ j j', ρ j 0 = ρ j' 0) → ∀ q,
          normalizedHighImage h F' w'
              (fun q => x (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2.succ)
              (fun q => ρ (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2.succ) q =
            ∑ b, ∑ j, ∑ l, μ b • normalizedHighImage (h.comp (M b q j l)) F w (x j) (ρ j) l := by
  have : Module.Finite ℤ (HighProjection.endRing G) := Standard.finite_endomorphisms G k
  have hreg : HighProjection.RegularEnd G := fun _ hf => Standard.exists_regular hf
  obtain ⟨D, hD⟩ := exists_lieRep_highLie hreg
  obtain ⟨m', F', w', r, M, μ, hker, hfactor⟩ := HighProjection.exists_copies_matrix
    (A := HighProjection.endRing G) (fun x => by
      obtain ⟨y, N, hN, hx⟩ := hreg.exists_inverse x
      exact ⟨y, N, hN, by simpa only [smul_mul_assoc, one_mul] using hx⟩)
    (fun a l j => ⟨F a l j, hF a l j⟩) w c
  refine ⟨m', fun a q q' => HighProjection.hom (F' a q q'), fun _ _ _ => HighProjection.rep _,
    w', r, fun b q j l => HighProjection.hom (M b q j l), fun _ _ _ _ => HighProjection.rep _, μ,
    fun v => ?_, fun {T} _ _ h x ρ hx hρ q => ?_⟩
  · simp only [hD]
    exact hker D.D v
  · let g (j : Fin c) (l : Fin (t + 1)) : HighProjection.endRing G →+ T :=
      { toFun := fun f => (ρ j l)⁻¹ • h (HighProjection.hom f (x j l))
        map_zero' := (congrArg _ (map_zero h)).trans (smul_zero _)
        map_add' := fun _ _ => (congrArg _ (map_add h _ _)).trans (smul_add _ _ _) }
    refine (hfactor g (fun j j' => ?_) q).trans ?_
    · ext f
      change (ρ j 0)⁻¹ • h (HighProjection.hom f (x j 0)) =
        (ρ j' 0)⁻¹ • h (HighProjection.hom f (x j' 0))
      rw [hx j j', hρ j j']
    · simp only [normalizedHighImage, Finset.smul_sum, smul_smul (μ _) (w _)]
      rfl

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The differential of a composite is the composite of the differentials, for any proof that the
composite is represented. -/
theorem highDifferential_comp [Algebra k ℂ] {G : AbVar k} {f g : G.Point k →+ G.Point k}
    (hf : Represented f) (hg : Represented g) (hfg : Represented (f.comp g)) :
    highDifferential hfg = highDifferential hf ∘ₗ highDifferential hg :=
  lieMap_comp hg hf hfg

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The differential of the zero endomorphism is zero. -/
theorem highDifferential_zero [Algebra k ℂ] {G : AbVar k}
    (h : Represented (0 : G.Point k →+ G.Point k)) : highDifferential h = 0 :=
  lieMap_zero h

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The differential depends only on the endomorphism, not on the proof that it is represented. -/
theorem highDifferential_eq_of_eq [Algebra k ℂ] {G : AbVar k} {f g : G.Point k →+ G.Point k}
    (hf : Represented f) (hg : Represented g) (h : f = g) :
    highDifferential hf = highDifferential hg := by
  subst h
  rfl

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The zero abelian subvariety, as the image of the zero endomorphism. -/
theorem exists_subvariety_points_zero (G : AbVar k) :
    ∃ C : Subvariety G, ∀ p, p ∈ C.points ↔ ∃ u, (0 : G.Point k →+ G.Point k) u = p := by
  obtain ⟨φ₀, hφ₀⟩ := id (Represented.zero (A := G) (B := G) (K := k))
  obtain ⟨C, hC⟩ := image_subgroup φ₀ hφ₀
  exact ⟨C, fun p => by rw [Subvariety.mem_points C, hC, image_membership hφ₀]⟩

omit [Algebra.IsAlgebraic ℚ k] in
/-- A closed irreducible set through the point `y` that lies in the translate by `y` of the zero
abelian subvariety has dimension zero. -/
theorem dimN_eq_zero_of_subset_shift {G : AbVar k} {C : Subvariety G}
    (hC : ∀ p, p ∈ C.points ↔ ∃ u, (0 : G.Point k →+ G.Point k) u = p) {Z : Set G.sch.left}
    (hcl : IsClosed Z) (hirr : IsIrreducible Z) {y : G.Point k} (hy : image y ∈ Z)
    (hsub : Z ⊆ (shift y).left ⁻¹' C.carrier) : HighProjection.dimN Z = 0 := by
  refine HighProjection.dimN_eq_zero hcl hirr hy one_pos fun p hp => ?_
  have h := hsub hp
  rw [Set.mem_preimage, shift_image] at h
  obtain ⟨u, hu⟩ := (hC _).mp ((Subvariety.mem_points _ _).mpr h)
  simpa using hu.symm

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The projection exclusion in one direction along a sequence of indices tending to infinity,
with the dimensions in `ℕ`. The differentials of the composites are given as `D a l j ∘ₗ E j`, so
that the rank is that of a fixed matrix of linear maps. -/
theorem HighProjectionExcluded.eventually_sum_dimN_lt [Algebra k ℂ] {G : AbVar k} {s m : ℕ}
    {Y : Fin s → Set G.sch.left} {y : ℕ → Fin s → G.Point k}
    {F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)} {hF : ∀ a l j, Represented (F a l j)}
    {w : Fin m → ℝ} (hexcl : HighProjectionExcluded Y y F hF w) (C : Fin s → Subvariety G)
    (B : Fin s → (G.Point k →+ G.Point k)) (hB : ∀ j, Represented (B j))
    (hC : ∀ j p, p ∈ (C j).points ↔ ∃ t, B j t = p) (hB0 : ∃ j, B j ≠ 0) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) (D : Fin m → Fin s → Fin s → (HighLie G →ₗ[ℂ] HighLie G))
    (E : Fin s → (HighLie G →ₗ[ℂ] HighLie G))
    (hDE : ∀ a l j (p : Represented ((F a l j).comp (B j))),
      highDifferential p = D a l j ∘ₗ E j) :
    ∀ᶠ i in atTop, ∀ Z : Fin s → Set G.sch.left,
      (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l) ∧ image (y (ψ i) l) ∈ Z l ∧
        Z l ⊆ Y l ∩ (shift (y (ψ i) l)).left ⁻¹' (C l).carrier) →
      ∑ l, HighProjection.dimN (Z l) < Module.finrank ℂ (Submodule.span ℂ (Set.range
        fun x : Fin s → HighLie G => fun l => ∑ a, ∑ j, (w a : ℂ) • D a l j (E j (x j)))) := by
  filter_upwards [hψ.eventually (hexcl C B hB hC hB0)] with i hi Z hZ
  -- Rewrite the differentials by exact matching only: unfolding them is expensive.
  have h1 : ∑ l, topologicalKrullDim (Z l) < (Module.finrank ℂ (Submodule.span ℂ (Set.range
      fun x : Fin s → HighLie G => fun l => ∑ a, ∑ j, (w a : ℂ) • D a l j (E j (x j)))) :
        WithBot ℕ∞) :=
    lt_finrank_of_eq (funext fun x => funext fun l => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun j _ => by rw [hDE, LinearMap.comp_apply]) (hi Z hZ)
  have h2 : ∑ l, topologicalKrullDim (Z l) =
      ((∑ l, HighProjection.dimN (Z l) : ℕ) : WithBot ℕ∞) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun l _ => (HighProjection.dimN_eq (hZ l).2.1).symm
  rw [h2] at h1
  exact_mod_cast h1

set_option linter.unusedSectionVars false in
/-- **Projection exclusion for the copies**, §5 of *The Abelian Zilber–Pink Conjecture* (24
September 2026), proof of `lemma:fixed-low-point` (`05-minimal.tex`, lines 258–310), with §3,
`lemma:projection`. Let `Φ = ∑ a, w a • F a` on `t + 1` columns, the column `0` being low,
satisfy the projection exclusion. Take `c > dim G` copies of the high columns along subsequences
`φ j`, and a real matrix `Φ_*` of the copies whose kernel on the Lie algebras is the space `V_*`
of the tuples `(v_1, …, v_c)` for which some `v_0` puts every `(v_0, v_j)` in the kernel of `Φ`,
as in `exists_copies_projector`. Then `Φ_*` satisfies the projection exclusion for the copies.

Fix a nonzero direction of the copies, with Lie algebra `H_j` in the copy `j`, and let `N_j` be
the kernel of `Φ` on `0 ⊕ H_j`. If `H_j ≠ 0`, the exclusion for `Φ` in the direction `0 ⊕ H_j`,
with the marked low point as the low subset, bounds the dimensions in the copy `j` by
`dim H_j - dim N_j - 1`, along the subsequence `φ j`. Fibering over the low vector, the rank of
`Φ_*` on `⊕ H_j` is `∑ (dim H_j - dim N_j) - (dim ⋂ U_j - dim U)`, where `U_j` is the space of
`v_0` with `(v_0, v) ∈ ker Φ` for some `v ∈ H_j`, and `U ⊆ U_j` the space of `v_0` with
`(v_0, 0) ∈ ker Φ`. If some `H_j` is zero, then `⋂ U_j = U`. Otherwise
`dim ⋂ U_j - dim U ≤ dim G < c`. Either way it is less than the number of copies with
`H_j ≠ 0`, which gives the strict inequality. The paper counts instead the codimension of `V_*`
for the whole high direction (lines 258–277), using that the kernel of `Φ` projects onto the low
Lie algebra; the exclusion for every direction needs neither. -/
theorem highProjectionExcluded_copies [Algebra k ℂ] {G : AbVar k} {t m m' c : ℕ}
    {Y : Fin (t + 1) → Set G.sch.left} {y : ℕ → Fin (t + 1) → G.Point k}
    {F : Fin m → Fin (t + 1) → Fin (t + 1) → (G.Point k →+ G.Point k)}
    {hF : ∀ a l j, Represented (F a l j)} {w : Fin m → ℝ}
    (hexcl : HighProjectionExcluded Y y F hF w) (hy : ∀ i l, image (y i l) ∈ Y l)
    (φ : Fin c → ℕ → ℕ) (hφ : ∀ j, Tendsto (φ j) atTop atTop)
    (hc : Module.finrank ℂ (HighLie G) < c)
    (F' : Fin m' → Fin (c * t) → Fin (c * t) → (G.Point k →+ G.Point k))
    (hF' : ∀ a q q', Represented (F' a q q')) (w' : Fin m' → ℝ)
    (hker : ∀ v : Fin (c * t) → HighLie G,
      (∀ q, ∑ a, ∑ q', (w' a : ℂ) • highDifferential (hF' a q q') (v q') = 0) ↔
        ∃ v₀ : HighLie G, ∀ (j : Fin c) (l : Fin (t + 1)),
          ∑ a, ∑ l', (w a : ℂ) • highDifferential (hF a l l')
            ((Fin.cons v₀ fun ℓ => v (finProdFinEquiv (j, ℓ)) : Fin (t + 1) → HighLie G) l') =
              0) :
    HighProjectionExcluded (fun q => Y (finProdFinEquiv.symm q).2.succ)
      (fun i q => y (φ (finProdFinEquiv.symm q).1 i) (finProdFinEquiv.symm q).2.succ)
      F' hF' w' := by
  classical
  intro C' B' hB' hC' hB'0
  -- Name the differentials, so that no step below unfolds them.
  obtain ⟨D, hD⟩ : ∃ D : Fin m → Fin (t + 1) → Fin (t + 1) → (HighLie G →ₗ[ℂ] HighLie G),
      ∀ a l l', highDifferential (hF a l l') = D a l l' := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : Fin m' → Fin (c * t) → Fin (c * t) → (HighLie G →ₗ[ℂ] HighLie G),
      ∀ a q q', highDifferential (hF' a q q') = D' a q q' := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Fin (c * t) → (HighLie G →ₗ[ℂ] HighLie G),
      ∀ q, highDifferential (hB' q) = E q := ⟨_, fun _ => rfl⟩
  simp only [hD, hD'] at hker
  -- The direction in the copy `j`, zero in the low column.
  obtain ⟨C₀, hC₀⟩ := exists_subvariety_points_zero G
  obtain ⟨Bc, hBc⟩ : ∃ Bc : Fin c → Fin (t + 1) → (G.Point k →+ G.Point k),
      ∀ j, Bc j = Fin.cons 0 fun ℓ => B' (finProdFinEquiv (j, ℓ)) := ⟨_, fun _ => rfl⟩
  have hBc0 (j : Fin c) : Bc j 0 = 0 := by rw [hBc, Fin.cons_zero]
  have hBcs (j : Fin c) (ℓ : Fin t) : Bc j ℓ.succ = B' (finProdFinEquiv (j, ℓ)) := by
    rw [hBc, Fin.cons_succ]
  have hBcr (j : Fin c) (l : Fin (t + 1)) : Represented (Bc j l) := by
    refine Fin.cases ?_ (fun ℓ => ?_) l
    · rw [hBc0]
      exact Represented.zero
    · rw [hBcs]
      exact hB' _
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : Fin c → Fin (t + 1) → (HighLie G →ₗ[ℂ] HighLie G),
      ∀ j l, highDifferential (hBcr j l) = E₀ j l := ⟨_, fun _ _ => rfl⟩
  have hE₀0 (j : Fin c) : E₀ j 0 = 0 := by
    rw [← hE₀, highDifferential_eq_of_eq _ Represented.zero (hBc0 j), highDifferential_zero]
  have hE₀s (j : Fin c) (ℓ : Fin t) : E₀ j ℓ.succ = E (finProdFinEquiv (j, ℓ)) := by
    rw [← hE₀, ← hE]
    exact highDifferential_eq_of_eq _ _ (hBcs j ℓ)
  have hDE₀ (j : Fin c) (a : Fin m) (l l' : Fin (t + 1))
      (p : Represented ((F a l l').comp (Bc j l'))) :
      highDifferential p = D a l l' ∘ₗ E₀ j l' := by
    rw [highDifferential_comp (hF a l l') (hBcr j l') p, hD, hE₀]
  let Cc (j : Fin c) : Fin (t + 1) → Subvariety G :=
    Fin.cons C₀ fun ℓ => C' (finProdFinEquiv (j, ℓ))
  have hCc (j : Fin c) (l : Fin (t + 1)) (p : G.Point k) :
      p ∈ (Cc j l).points ↔ ∃ u, Bc j l u = p := by
    refine Fin.cases ?_ (fun ℓ => ?_) l
    · rw [hBc0]
      exact hC₀ p
    · rw [hBcs]
      exact hC' _ p
  -- The copies with a nonzero direction.
  let S : Finset (Fin c) := Finset.univ.filter fun j => ∃ ℓ, B' (finProdFinEquiv (j, ℓ)) ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨q, hq⟩ := hB'0
    refine ⟨(finProdFinEquiv.symm q).1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (finProdFinEquiv.symm q).2, ?_⟩⟩
    rwa [Prod.mk.eta, Equiv.apply_symm_apply]
  have hES (j : Fin c) (ℓ : Fin t) (h : E (finProdFinEquiv (j, ℓ)) ≠ 0) : j ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ, fun h0 => h ?_⟩
    rw [← hE, highDifferential_eq_of_eq _ Represented.zero h0, highDifferential_zero]
  -- The rank inequality on the Lie algebras.
  have hrank := sum_finrank_span_lt (fun a => (w a : ℂ)) D (fun a => (w' a : ℂ)) D' hker E E₀
    hE₀0 hE₀s hc S hS hES
  -- The exclusion in each copy with a nonzero direction.
  have hcopy := (Filter.eventually_all_finset S).mpr fun j hj =>
    hexcl.eventually_sum_dimN_lt (Cc j) (Bc j) (hBcr j) (hCc j)
      (by
        obtain ⟨ℓ₀, hℓ₀⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨ℓ₀.succ, by rwa [hBcs]⟩) (hφ j) D (E₀ j) (hDE₀ j)
  filter_upwards [hcopy] with i hi Z hZ
  -- The bound in each copy, with one more for a copy with a nonzero direction.
  have hj (j : Fin c) : ∑ ℓ, HighProjection.dimN (Z (finProdFinEquiv (j, ℓ))) +
      (if j ∈ S then 1 else 0) ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range
        fun x : Fin (t + 1) → HighLie G => fun l => ∑ a, ∑ l', (w a : ℂ) •
          D a l l' (E₀ j l' (x l')))) := by
    by_cases hjS : j ∈ S
    · have h1 := hi j hjS (Fin.cons {image (y (φ j i) 0)} fun ℓ => Z (finProdFinEquiv (j, ℓ)))
        fun l => by
          refine Fin.cases ?_ (fun ℓ => ?_) l
          · exact ⟨isClosed_image _, isIrreducible_singleton, Set.mem_singleton _, by
              rintro _ rfl
              exact ⟨hy _ 0, image_mem_shift_preimage _ _⟩⟩
          · have h2 := hZ (finProdFinEquiv (j, ℓ))
            simp only [Equiv.symm_apply_apply] at h2
            exact h2
      rw [Fin.sum_univ_succ] at h1
      simp only [Fin.cons_zero, Fin.cons_succ, HighProjection.dimN_singleton, zero_add] at h1
      simp only [hjS, ite_true]
      omega
    · have hzero (ℓ : Fin t) : HighProjection.dimN (Z (finProdFinEquiv (j, ℓ))) = 0 := by
        have hB0 : B' (finProdFinEquiv (j, ℓ)) = 0 := by
          by_contra hne
          exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ, hne⟩)
        obtain ⟨hcl, hirr, hmem, hsub⟩ := hZ (finProdFinEquiv (j, ℓ))
        simp only [Equiv.symm_apply_apply] at hmem hsub
        exact dimN_eq_zero_of_subset_shift (fun p => by rw [hC', hB0]) hcl hirr hmem
          fun _ hp => (hsub hp).2
      simp [hzero, hjS]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Nat.cast_id] at hsum
  have hdim : ∑ q, HighProjection.dimN (Z q) =
      ∑ j, ∑ ℓ, HighProjection.dimN (Z (finProdFinEquiv (j, ℓ))) := by
    rw [← finProdFinEquiv.sum_comp (fun q => HighProjection.dimN (Z q)), Fintype.sum_prod_type]
  refine lt_finrank_of_eq (f' := fun x : Fin (c * t) → HighLie G => fun q =>
      ∑ a, ∑ q', (w' a : ℂ) • D' a q q' (E q' (x q')))
    (funext fun x => funext fun q => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl
      fun q' _ => by rw [highDifferential_comp (hF' a q q') (hB' q'), hD', hE,
        LinearMap.comp_apply]) ?_
  have h2 : ∑ q, topologicalKrullDim (Z q) =
      ((∑ q, HighProjection.dimN (Z q) : ℕ) : WithBot ℕ∞) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun q _ => (HighProjection.dimN_eq (hZ q).2.1).symm
  rw [h2]
  have h3 : ∑ q, HighProjection.dimN (Z q) < Module.finrank ℂ (Submodule.span ℂ (Set.range
      fun x : Fin (c * t) → HighLie G => fun q => ∑ a, ∑ q', (w' a : ℂ) •
        D' a q q' (E q' (x q')))) := by
    rw [hdim]
    omega
  exact_mod_cast h3

/-- **No fixed low point beside a high factor**, §5 of *The Abelian Zilber–Pink Conjecture* (24
September 2026), `lemma:fixed-low-point` (`05-minimal.tex`, lines 258–310), for the data of
`false_of_fixed_low_point` when there is a high factor. Only the equality of the low points is
used, not the abelian subvariety `A` or the avoidance.

The low column is the first one, and the high scales tend to infinity by `hsep` and `hR₀`. Take
`c = dim G + 1` copies of the high columns along interleaved subsequences
(`exists_interleaved_subsequences`, lines 278–284) and the real matrix `Φ_*` of the copies
(`exists_copies_projector`, lines 286–306). The copies satisfy the projection exclusion
(`highProjectionExcluded_copies`). Their normalized images under `Φ_*` tend to zero, since
`Φ_* π₊ = Φ_* π₊ T^† T` and the low points and low scales agree in all copies. Then §4,
`thm:all-high`, in the form `false_of_high_projection_excluded`, gives a contradiction
(lines 309–310). -/
theorem false_of_fixed_low_point_of_high [Algebra k ℂ] {G : AbVar k}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) {s m : ℕ}
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (y : ℕ → Fin s → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (R : ℕ → Fin s → ℝ) (hR : ∀ i l, 1 ≤ R i l)
    (hbound : ∀ l, ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (l₀ : Fin s) (hfirst : ∀ l, l₀ ≤ l) (hR₀ : ∀ i, R i l₀ = 1)
    (hlower : ∀ l, l ≠ l₀ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖(R i l)⁻¹ • h (y i l)‖)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (w : Fin m → ℝ) (hexcl : HighProjectionExcluded Y y F hF w)
    (hsmall : ∀ l, Tendsto (fun i => normalizedHighImage h F w (y i) (R i) l) atTop (𝓝 0))
    (p : G.Point k) (hp : ∀ i, y i l₀ = p) (hhigh : ∃ l, l ≠ l₀) :
    False := by
  -- The low column is the column `0` of `Fin (t + 1)`, and there are `t > 0` high columns.
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, (Nat.sub_add_cancel l₀.pos).symm⟩
  obtain rfl : l₀ = 0 := le_antisymm (hfirst 0) (Fin.zero_le _)
  obtain ⟨l₁, hl₁⟩ := hhigh
  have ht : 0 < t := by
    rcases t with _ | t
    · exact absurd (Fin.fin_one_eq_zero l₁) hl₁
    · exact Nat.succ_pos _
  -- The high scales tend to infinity.
  have hgrow (ℓ : Fin t) : Tendsto (fun i => R i ℓ.succ) atTop atTop := by
    have h0 : Tendsto (fun i => (R i ℓ.succ)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hR₀, one_div] using hsep 0 ℓ.succ ℓ.succ_pos,
        Filter.Eventually.of_forall fun i => inv_pos.mpr (zero_lt_one.trans_le (hR i _))⟩
    exact h0.inv_tendsto_nhdsGT_zero.congr fun i => inv_inv _
  obtain ⟨c, hc⟩ : ∃ c, Module.finrank ℂ (HighLie G) < c := ⟨_, Nat.lt_succ_self _⟩
  obtain ⟨φ, hφ, hsep'⟩ := exists_interleaved_subsequences (fun i (ℓ : Fin t) => R i ℓ.succ)
    (fun i ℓ => hR i _) (fun j l hjl => hsep _ _ (Fin.succ_lt_succ_iff.mpr hjl)) hgrow c
  obtain ⟨m', F', hF', w', r, M, hM, μ, hker, hfactor⟩ := exists_copies_projector F hF w c
  have : Nonempty (Fin (c * t)) := ⟨⟨0, Nat.mul_pos (Nat.zero_lt_of_lt hc) ht⟩⟩
  refine false_of_high_projection_excluded h hh
    (fun q => Y (finProdFinEquiv.symm q).2.succ) (fun q => hYc _) (fun q => hYi _)
    (fun i q => y (φ (finProdFinEquiv.symm q).1 i) (finProdFinEquiv.symm q).2.succ)
    (fun i q => hy _ _)
    (fun i q => R (φ (finProdFinEquiv.symm q).1 i) (finProdFinEquiv.symm q).2.succ)
    (fun i q => hR _ _) (fun q => ?_) hsep' (fun q => (hgrow _).comp (hφ _).tendsto_atTop)
    (fun q => ?_) F' hF' w'
    (highProjectionExcluded_copies hexcl hy φ (fun j => (hφ j).tendsto_atTop) hc F' hF' w' hker)
    fun q => ?_
  · obtain ⟨C, hC⟩ := hbound (finProdFinEquiv.symm q).2.succ
    exact ⟨C, (hφ _).tendsto_atTop.eventually hC⟩
  · obtain ⟨b, hb, hlb⟩ := hlower (finProdFinEquiv.symm q).2.succ (Fin.succ_ne_zero _)
    exact ⟨b, hb, (hφ _).tendsto_atTop.eventually hlb⟩
  -- The normalized images of the copies factor through those of `Φ` in each copy.
  have hterm (b : Fin r) (j : Fin c) (l : Fin (t + 1)) : Tendsto (fun i => μ b •
      normalizedHighImage (h.comp (M b q j l)) F w (y (φ j i)) (R (φ j i)) l) atTop (𝓝 0) := by
    have hb := ((tendsto_normalizedHighImage_comp h hh F w y R l (hsmall l)
      (hM b q j l)).comp (hφ j).tendsto_atTop).const_smul (μ b)
    rw [smul_zero] at hb
    exact hb
  have hsum := tendsto_finsetSum Finset.univ fun b _ => tendsto_finsetSum Finset.univ
    fun j _ => tendsto_finsetSum Finset.univ fun l _ => hterm b j l
  simp only [Finset.sum_const_zero] at hsum
  exact hsum.congr fun i => (hfactor h (fun j => y (φ j i)) (fun j => R (φ j i))
    (fun j j' => (hp _).trans (hp _).symm) (fun j j' => (hR₀ _).trans (hR₀ _).symm) q).symm

/-- **No fixed low point**, §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026),
`lemma:fixed-low-point` (`05-minimal.tex`, lines 235–311), for the data left by the projection
reduction of §3. The columns are the factors, with parents `Y l`, marked points `y i l` and
scales `R i l ^ 2`; the column `l₀` is the low factor. The real matrix `Φ = ∑ a, w a • F a`
satisfies the projection exclusion and sends the normalized points to zero. Then the low points
cannot all be equal to one point `p` which lies in a nonzero abelian subvariety `A` and in no
torsion coset of smaller dimension. The parent `Y l₀` is not assumed to lie in `A`.

If there are high factors, this is `false_of_fixed_low_point_of_high`, which uses neither `A`
nor the avoidance. If the low factor is the only one, then `Φ p = 0` in the real height space,
as the normalized points are constant. By `sum_highDifferential_apply_eq_zero` (lines 245–254),
`Φ` vanishes on the Lie algebra of `A`.
Take an endomorphism with image `A` (`exists_represented_points_iff`). The exclusion for the
direction `A` and the subset `{p}` then says `0 < 0` (`HighProjectionExcluded.false_of_single`,
lines 255–256). -/
theorem false_of_fixed_low_point [Algebra k ℂ] {G : AbVar k}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) {s m : ℕ}
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (y : ℕ → Fin s → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (R : ℕ → Fin s → ℝ) (hR : ∀ i l, 1 ≤ R i l)
    (hbound : ∀ l, ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (l₀ : Fin s) (hfirst : ∀ l, l₀ ≤ l) (hR₀ : ∀ i, R i l₀ = 1)
    (hlower : ∀ l, l ≠ l₀ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖(R i l)⁻¹ • h (y i l)‖)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (w : Fin m → ℝ) (hexcl : HighProjectionExcluded Y y F hF w)
    (hsmall : ∀ l, Tendsto (fun i => normalizedHighImage h F w (y i) (R i) l) atTop (𝓝 0))
    (A : Subvariety G) (hA : ∃ q ∈ A.points, q ≠ 0) (p : G.Point k) (hpA : p ∈ A.points)
    (hp : ∀ i, y i l₀ = p) (havoid : ∀ C : TorsionCoset G, C.B.dim < A.dim → p ∉ C.points) :
    False := by
  by_cases hhigh : ∃ l, l ≠ l₀
  · exact false_of_fixed_low_point_of_high h hh Y hYc hYi y hy R hR hbound hsep l₀ hfirst hR₀
      hlower F hF w hexcl hsmall p hp hhigh
  push Not at hhigh
  -- The low factor is the only one, so `Φ p = 0` in the real height space.
  have hconst (i : ℕ) : normalizedHighImage h F w (y i) (R i) l₀ =
      ∑ a, w a • h (F a l₀ l₀ p) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_eq_single l₀ fun j hj => absurd (hhigh j) hj, hR₀, hp, inv_one, one_smul]
  have hzero : ∑ a, w a • h (F a l₀ l₀ p) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds ((hsmall l₀).congr hconst)
  -- Endomorphisms with image `A`, one for each column.
  obtain ⟨f, hf, hrange⟩ := exists_represented_points_iff A
  obtain ⟨B, hB, hBA⟩ : ∃ B : Fin s → (G.Point k →+ G.Point k), (∀ j, Represented (B j)) ∧
      ∀ j q, q ∈ A.points ↔ ∃ t, B j t = q := ⟨fun _ => f, fun _ => hf, fun _ => hrange⟩
  have hB0 : B l₀ ≠ 0 := by
    intro h0
    obtain ⟨q, hq, hq0⟩ := hA
    obtain ⟨t, rfl⟩ := (hBA l₀ q).mp hq
    rw [h0] at hq0
    exact hq0 (AddMonoidHom.zero_apply t)
  have hdiff := sum_highDifferential_apply_eq_zero h hh F hF w l₀ l₀ A p hpA havoid hzero (hB l₀)
    fun t => (hBA l₀ _).mpr ⟨t, rfl⟩
  -- The exclusion for the direction `A`, on which `Φ` vanishes.
  exact hexcl.false_of_single hy l₀ hhigh (fun _ => A) B hB hBA ⟨l₀, hB0⟩ hdiff

/-- **Projection exclusion for data with a low factor**, §3, `lemma:projection`, and §5,
`lemma:fixed-low-point`, of *The Abelian Zilber–Pink Conjecture* (24 September 2026), for the
data of `thm:sequence` with a low factor on one ambient variety `G`.

The projection reduction gives new parents, points and scales on a subsequence, and a real
matrix `∑ a, w a • F a` which satisfies the projection exclusion and sends the normalized points
to zero. The low factor survives as the first column `j₀`, since all-high data are impossible.
Its points take each value only finitely often. -/
theorem exists_low_projection_excluded (G : AbVar k)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h)
    {s : ℕ} (e : Fin s → (G.Point k →+ G.Point k)) (he : ∀ l, Represented (e l))
    (hne : ∀ l, e l ≠ 0) {n : ℕ} (hn : 0 < n) (hsum : ∑ l, e l = n • AddMonoidHom.id _)
    (hsquare : ∀ l, (e l).comp (e l) = n • e l)
    (hdisj : ∀ j l, j ≠ l → (e j).comp (e l) = 0)
    (W : Fin s → Subvariety G) (hW : ∀ l p, p ∈ (W l).points ↔ ∃ t, e l t = p)
    (l₀ : Fin s) (hfirst : ∀ l, l₀ ≤ l)
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (hYW : Y l₀ ⊆ (W l₀).carrier)
    (μ : Fin s → ℕ) (y : ℕ → Fin s → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (havoid : ∀ C : TorsionCoset G, C.B.dim < (W l₀).dim →
      ∀ᶠ i in atTop, y i l₀ ∉ C.points)
    (R : ℕ → Fin s → ℝ) (hR : ∀ i l, 1 ≤ R i l) (hR₀ : ∀ i, R i l₀ = 1)
    (hfib : ∀ᶠ i in atTop, ∀ l,
      LocalDimLE (Y l ∩ (shift (y i l)).left ⁻¹' (W l).carrier) (image (y i l)) (μ l))
    (hbound : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ l, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (hgrow : ∀ l, l ≠ l₀ → Tendsto (fun i => R i l) atTop atTop)
    (hnd : ∀ l, l ≠ l₀ → ∀ g : G.Point k →+ G.Point k, Represented g → g.comp (e l) ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖(R i l)⁻¹ • h (g (y i l))‖)
    (d : ℕ) (hd : ((d + ∑ l, μ l : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hΦ : ∀ l, Tendsto (fun i => highResidual h n e E z (y i) (R i) l) atTop (𝓝 0)) :
    ∃ (_ : Algebra k ℂ) (t : ℕ) (j₀ : Fin t) (Y' : Fin t → Set G.sch.left)
      (y' : ℕ → Fin t → G.Point k) (R' : ℕ → Fin t → ℝ) (r : ℕ)
      (F : Fin r → Fin t → Fin t → (G.Point k →+ G.Point k))
      (hF : ∀ a l j, Represented (F a l j)) (w : Fin r → ℝ),
      (∀ l, j₀ ≤ l) ∧ (∀ l, IsClosed (Y' l)) ∧ (∀ l, IsIrreducible (Y' l)) ∧
      (∀ i l, image (y' i l) ∈ Y' l) ∧ (∀ i l, 1 ≤ R' i l) ∧ (∀ i, R' i j₀ = 1) ∧
      (∀ l, ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R' i l)⁻¹ • h (y' i l)‖ ≤ C) ∧
      (∀ j l, j < l → Tendsto (fun i => R' i j / R' i l) atTop (𝓝 0)) ∧
      HighProjectionExcluded Y' y' F hF w ∧
      (∀ l, Tendsto (fun i => normalizedHighImage h F w (y' i) (R' i) l) atTop (𝓝 0)) ∧
      ∀ p : G.Point k, ∀ᶠ i in atTop, y' i j₀ ≠ p := by
  obtain ⟨ak, t, ht, κ, u, π, Y', r, F, hF, w, hκ, hu, hπ, hπe, hYc', hYi', hy',
    hexcl, hfactor⟩ := exists_high_projection_excluded G e he hne hn hsum hsquare hdisj
      W hW Y hYc hYi μ y hy hfib d hd E hE z hz
  let y' (i : ℕ) (j : Fin t) := π j (y (u i) (κ j))
  let R' (i : ℕ) := R (u i) ∘ κ
  have hbound' (j : Fin t) : ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R' i j)⁻¹ • h (y' i j)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbound
    exact exists_bound_normalized_high_map h hh (fun i => y (u i) (κ j)) (fun i => R' i j)
      ⟨C, (hu.tendsto_atTop.eventually hC).mono fun _ hi => hi (κ j)⟩ (hπ j)
  have hlower' (j : Fin t) (hj : κ j ≠ l₀) :
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖(R' i j)⁻¹ • h (y' i j)‖ := by
    obtain ⟨c, hc, hev⟩ := hnd (κ j) hj (π j) (hπ j) (hπe j)
    exact ⟨c, hc, hu.tendsto_atTop.eventually hev⟩
  have hsep' (j l : Fin t) (hj : j < l) : Tendsto (fun i => R' i j / R' i l) atTop (𝓝 0) :=
    (hsep _ _ (hκ hj)).comp hu.tendsto_atTop
  have hsmall (l : Fin t) :
      Tendsto (fun i => normalizedHighImage h F w (y' i) (R' i) l) atTop (𝓝 0) :=
    (tendsto_normalizedHighImage_of_factor hn h hh e E z y R hΦ κ hπ hF w
      (fun x R l => hfactor h x R l) l).comp hu.tendsto_atTop
  by_cases hlow : ∃ j₀, κ j₀ = l₀
  swap
  · -- The low factor has disappeared: the remaining data are all-high.
    have hκ₀ (j : Fin t) : κ j ≠ l₀ := fun hj => hlow ⟨j, hj⟩
    exact (false_of_high_projection_excluded h hh Y' hYc' hYi' y' hy' R'
      (fun i j => hR (u i) (κ j)) hbound' hsep'
      (fun j => (hgrow (κ j) (hκ₀ j)).comp hu.tendsto_atTop) (fun j => hlower' j (hκ₀ j))
      F hF w hexcl hsmall).elim
  obtain ⟨j₀, hj₀⟩ := hlow
  have hfirst' (l : Fin t) : j₀ ≤ l := hκ.le_iff_le.mp (hj₀ ▸ hfirst _)
  have hR₀' (i : ℕ) : R' i j₀ = 1 := by simp only [R', Function.comp_apply, hj₀, hR₀]
  refine ⟨ak, t, j₀, Y', y', R', r, F, hF, w, hfirst', hYc', hYi', hy',
    fun i j => hR (u i) (κ j), hR₀', hbound', hsep', hexcl, hsmall, fun p => ?_⟩
  -- A value taken infinitely often would be a fixed low point on a subsequence.
  by_contra hfreq
  simp only [ne_eq, Filter.not_eventually, not_not] at hfreq
  obtain ⟨v, hv, hvp⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hyW (i : ℕ) : y (u i) l₀ ∈ (W l₀).points := hYW (hy _ _)
  have hπe₀ : (π j₀).comp (e l₀) ≠ 0 := hj₀ ▸ hπe j₀
  obtain ⟨A, hA⟩ := exists_image_subvarieties (fun _ : Unit => (π j₀).comp (e l₀))
    fun _ => (hπ j₀).comp (he l₀)
  replace hA := hA ()
  have hpy (i : ℕ) (hi : y' i j₀ = p) : π j₀ (y (u i) l₀) = p := by
    rw [← hi, ← hj₀]
  refine false_of_fixed_low_point h hh Y' hYc' hYi' (y' ∘ v) (fun i => hy' (v i)) (R' ∘ v)
    (fun i j => hR (u (v i)) (κ j)) (fun l => ?_)
    (fun j l hj => (hsep' j l hj).comp hv.tendsto_atTop) j₀ hfirst' (fun i => hR₀' (v i))
    (fun l hl => ?_) F hF w (fun C B hB hC hne' => hv.tendsto_atTop.eventually
      (hexcl C B hB hC hne')) (fun l => (hsmall l).comp hv.tendsto_atTop)
    (A ()) ?_ p ?_ hvp fun C hC hpC => ?_
  · obtain ⟨C, hC⟩ := hbound' l
    exact ⟨C, hv.tendsto_atTop.eventually hC⟩
  · obtain ⟨c, hc, hev⟩ := hlower' l fun hκl => hl (hκ.injective (hκl.trans hj₀.symm))
    exact ⟨c, hc, hv.tendsto_atTop.eventually hev⟩
  · obtain ⟨t', ht'⟩ := DFunLike.ne_iff.mp hπe₀
    exact ⟨_, (hA _).mpr ⟨t', rfl⟩, ht'⟩
  · obtain ⟨t', ht'⟩ := (hW l₀ _).mp (hyW (v 0))
    exact (hA p).mpr ⟨t', by rw [AddMonoidHom.comp_apply, ht', hpy _ (hvp 0)]⟩
  · have hproper : ∃ t' ∈ (W l₀).points, π j₀ t' ∉ C.B.points := by
      by_contra! hle
      refine hC.not_ge ((Topology.IsEmbedding.inclusion
        (closed_subset_of_points (A ()).closed C.B.closed fun q hq => ?_)).isInducing
          |>.topologicalKrullDim_le)
      obtain ⟨t', rfl⟩ := (hA q).mp hq
      exact hle _ ((hW l₀ _).mpr ⟨t', rfl⟩)
    have hev := eventually_notMem_torsionCoset_map (W l₀) (y := fun i => y (u i) l₀) hyW
      (fun C' hC' => hu.tendsto_atTop.eventually (havoid C' hC')) (hπ j₀) C hproper
    obtain ⟨i, hi, hi'⟩ := (hfreq.and_eventually hev).exists
    exact hi' (hpy i hi ▸ hpC)

end Low

end SectionConjecture.Phase2
