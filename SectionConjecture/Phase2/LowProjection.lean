import SectionConjecture.Phase2.PrefixSequence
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

/-- **No fixed low point**, §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026),
`lemma:fixed-low-point` (`05-minimal.tex`, lines 235–311), for the data left by the projection
reduction of §3. The columns are the factors, with parents `Y l`, marked points `y i l` and
scales `R i l ^ 2`; the column `l₀` is the low factor. The real matrix `Φ = ∑ a, w a • F a`
satisfies the projection exclusion and sends the normalized points to zero. Then the low points
cannot all be equal to one point `p` which lies in a nonzero abelian subvariety `A` and in no
torsion coset of smaller dimension. The parent `Y l₀` is not assumed to lie in `A`.

If there are high factors, follow lines 258–310 and compare copies of the high part. Choose
`c > dim (G ^ s)` subsequences with interleaved scales (lines 278–284). The consecutive
differences of `Φ (p, x_1), …, Φ (p, x_c)` do not involve `p` and tend to zero. By the count of
§3, `eq:difference-direction-deficit` (`03-tangent.tex`, lines 473–492), these differences
satisfy the projection exclusion on the repeated high product: the exclusion for `Φ` on
directions with zero low part gives a deficit of at least one in each copy with a nonzero
direction. The difference map has more rows than columns. Composing it with its adjoint for a
polarization (§2, `lemma:real-calculus`, `02-sequences.tex`, lines 32–81) gives a square real
matrix of endomorphisms of the repeated high product with the same kernel on the Lie algebras,
whose values at the normalized points still tend to zero. Then §4, `thm:all-high`, in the form
`false_of_high_projection_excluded`, gives a contradiction. In this case `A` and the avoidance
are not used. If the low factor is the only one, then `Φ p = 0` in the real height space.
Evaluation at `p` is injective on real homomorphisms from `A` (lines 248–256), so `Φ` vanishes on
`A`, against the exclusion for the direction `A` and the subset `{p}`.
This needs further decomposition. -/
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
  sorry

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
