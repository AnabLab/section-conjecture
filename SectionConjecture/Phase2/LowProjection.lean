import SectionConjecture.Phase2.PrefixSequence
import SectionConjecture.Phase2.PoincareIdempotent
import SectionConjecture.AbelianVarieties.Subvariety.Component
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
/-- Every abelian subvariety is the image of a represented endomorphism: take an endomorphism
with values in `A` which is multiplication by `N > 0` on `A`, and use that the points of `A` are
divisible. -/
theorem exists_represented_points_iff {G : AbVar k} (A : Subvariety G) :
    ∃ f : G.Point k →+ G.Point k, Represented f ∧ ∀ q, q ∈ A.points ↔ ∃ t, f t = q := by
  obtain ⟨f, N, hf, hN, hfA, hfN⟩ := exists_subvariety_idempotent A
  refine ⟨f, hf, fun q => ⟨fun hq => ?_, fun ⟨t, ht⟩ => ht ▸ hfA t⟩⟩
  obtain ⟨z, rfl⟩ := (A.range_embed q).mpr hq
  obtain ⟨u, hu⟩ := PowAPI.surj A.variety k hN z
  change N • u = z at hu
  refine ⟨A.embed u, ?_⟩
  rw [hfN _ ((A.range_embed _).mp ⟨u, rfl⟩), ← map_nsmul, hu]

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- A point lies in the translate of an abelian subvariety by itself. -/
theorem image_mem_shift_preimage {G : AbVar k} (A : Subvariety G) (p : G.Point k) :
    image p ∈ (shift p).left ⁻¹' A.carrier := by
  change (shift p).left (image p) ∈ A.carrier
  rw [shift_image, sub_self]
  exact A.zero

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
This needs further decomposition. -/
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
  sorry

/-- **No fixed low point beside a high factor**, §5 of *The Abelian Zilber–Pink Conjecture* (24
September 2026), `lemma:fixed-low-point` (`05-minimal.tex`, lines 235–311), for the data of
`false_of_fixed_low_point` when there is a high factor.

First the kernel of `Φ` on the Lie algebras projects onto `Lie A` in the low column (lines
245–254). Otherwise a nonzero real endomorphism `P` kills the low projection of the kernel but
not `Lie A`. Then `P` composed with the low projection factors through `Φ`, and the
small-projection hypothesis gives `P p = 0` in the real height space. Evaluation at `p` is
injective on real homomorphisms from `A`, as in `sum_highDifferential_apply_eq_zero`, so `P`
vanishes on `A`, a contradiction. Then compare copies of the high part (lines 258–310). Choose
`c` subsequences with interleaved scales (lines 278–284); the high scales tend to infinity by
`hsep`, `hfirst` and `hR₀`. Consider the tuples of high vectors `(v_1, …, v_c)` for which some
low vector `v_0` puts every `(v_0, v_j)` in the kernel. By the surjectivity onto `Lie A`, their
codimension grows like `c` times the codimension of the kernel (lines 258–277). For `c` large
this gives the projection exclusion for the repeated high data. The map `T` sending
`(v_0, v_1, …, v_c)` to `(Φ (v_0, v_j))_j`, composed with its generalized inverse (§2,
`lemma:real-calculus`, `02-sequences.tex`, lines 32–81), gives a real matrix of endomorphisms of
the repeated high product whose values at the normalized points tend to zero. Then §4,
`thm:all-high`, in the form `false_of_high_projection_excluded`, gives a contradiction.
This needs further decomposition. -/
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
    (A : Subvariety G) (hA : ∃ q ∈ A.points, q ≠ 0) (p : G.Point k) (hpA : p ∈ A.points)
    (hp : ∀ i, y i l₀ = p) (havoid : ∀ C : TorsionCoset G, C.B.dim < A.dim → p ∉ C.points)
    (hhigh : ∃ l, l ≠ l₀) :
    False := by
  sorry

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

/-- **No fixed low point**, §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026),
`lemma:fixed-low-point` (`05-minimal.tex`, lines 235–311), for the data left by the projection
reduction of §3. The columns are the factors, with parents `Y l`, marked points `y i l` and
scales `R i l ^ 2`; the column `l₀` is the low factor. The real matrix `Φ = ∑ a, w a • F a`
satisfies the projection exclusion and sends the normalized points to zero. Then the low points
cannot all be equal to one point `p` which lies in a nonzero abelian subvariety `A` and in no
torsion coset of smaller dimension. The parent `Y l₀` is not assumed to lie in `A`.

If there are high factors, this is `false_of_fixed_low_point_of_high`. If the low factor is the
only one, then `Φ p = 0` in the real height space, as the normalized points are constant. By
`sum_highDifferential_apply_eq_zero` (lines 245–254), `Φ` vanishes on the Lie algebra of `A`.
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
      hlower F hF w hexcl hsmall A hA p hpA hp havoid hhigh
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
