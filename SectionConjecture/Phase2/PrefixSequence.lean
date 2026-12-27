import OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs
import SectionConjecture.Phase2.GenericSequence
import SectionConjecture.Phase2.ScaledProjectors
import SectionConjecture.Phase2.HighProjection.Main
import SectionConjecture.AbelianVarieties.Subvariety.Image
import SectionConjecture.AbelianVarieties.ClosedDimension
import SectionConjecture.AbelianVarieties.RationalPoints
import SectionConjecture.Standard.FiberDimension
import SectionConjecture.Standard.RationalEndomorphisms
import SectionConjecture.Standard.TorsionFinite
import SectionConjecture.Phase2.RealCalculus

/-!
# Prefix data for the auxiliary sequence theorem

In the proof of `prop:sequence-implies-nondensity` in §2 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026), the sequence theorem is applied to enlarged products
which retain copies of all slower coordinates. On one abelian variety with projections
`e l` up to a common factor, the `l`-th enlarged point is, up to isogeny, the prefix sum
`∑ j ∈ Finset.Iic l, e j (x i)`. Its parent is the image of `X` under the prefix sum.
Genericity gives the local fiber bounds `eq:sequence-fibers` after discarding finitely
many terms. Only the decomposition enters the fiber bounds, so they apply with or without
a bounded factor.
-/

open SAV CategoryTheory AlgebraicGeometry
open Filter (Tendsto atTop)
open scoped Topology

namespace SectionConjecture.Phase2

open AV

/-- Every irreducible closed subset of `Z` through `z` has dimension at most `n`. This bounds
the local dimension of `Z` at `z` in the convention of §2 of the abelian Zilber–Pink preprint
(`02-sequences.tex`, lines 92–94): the maximum of the dimensions of the irreducible
components through the point. -/
def LocalDimLE {T : Type*} [TopologicalSpace T] (Z : Set T) (z : T) (n : ℕ) : Prop :=
  ∀ C ⊆ Z, IsClosed C → IsIrreducible C → z ∈ C → topologicalKrullDim C ≤ n


/-- A smaller set has the smaller local dimension. -/
theorem LocalDimLE.mono {T : Type*} [TopologicalSpace T] {Z Z' : Set T} {z : T} {n : ℕ}
    (h : Z ⊆ Z') (hz : LocalDimLE Z' z n) : LocalDimLE Z z n :=
  fun C hC => hz C (hC.trans h)

/-- A nonempty irreducible set has nonnegative dimension. -/
theorem topologicalKrullDim_nonneg_of_isIrreducible {T : Type*} [TopologicalSpace T]
    {S : Set T} (h : IsIrreducible S) : 0 ≤ topologicalKrullDim S := by
  have : IrreducibleSpace S := isIrreducible_iff_irreducibleSpace.mp h
  exact Order.krullDim_nonneg_iff.mpr
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ S, isClosed_univ⟩⟩

/-- Partial sums bounded by a chain of dimensions. If `a l = n l + c l` and `a l ≤ c (l + 1)`,
the first `L + 1` terms `n l` sum to at most `a L`. This is the telescoping in the proof of
`prop:sequence-implies-nondensity` (`02-sequences.tex`, lines 292–293). -/
theorem sum_le_of_steps {N : ℕ} (n a c : ℕ → WithBot ℕ∞) (hac : ∀ l < N, a l = n l + c l)
    (hstep : ∀ l, l + 1 < N → a l ≤ c (l + 1)) (h0 : 0 ≤ c 0) :
    ∀ L < N, ∑ l ∈ Finset.range (L + 1), n l ≤ a L := by
  intro L
  induction L with
  | zero =>
    intro h
    rw [Finset.sum_range_one, hac 0 h]
    exact le_add_of_nonneg_right h0
  | succ L ih =>
    intro h
    rw [Finset.sum_range_succ, hac (L + 1) h, add_comm (n (L + 1))]
    exact add_le_add ((ih (by omega)).trans (hstep L h)) le_rfl

section Fibers

variable {k : Type} [Field k] [IsAlgClosed k] {G : AbVar k}

omit [IsAlgClosed k] in
/-- A representing morphism acts on the underlying scheme points as the homomorphism. -/
theorem left_image_of_represented {f : G.Point k →+ G.Point k} {g : G.sch ⟶ G.sch}
    (hg : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ g) (y : G.Point k) :
    g.left (image y) = image (f y) := by
  unfold image
  rw [hg]
  rfl

omit [IsAlgClosed k] in
/-- An endomorphism of the scheme of an abelian variety over `k` is proper, so it is closed. -/
theorem isClosedMap_left (g : G.sch ⟶ G.sch) : IsClosedMap g.left := by
  have : IsProper (g.left ≫ G.sch.hom) := by rw [Over.w]; infer_instance
  have : IsProper g.left := IsProper.of_comp _ G.sch.hom
  exact g.left.isClosedMap

/-- A rational point in the image of a closed set lifts to a rational point of the set. -/
theorem exists_point_of_mem_image (g : G.sch ⟶ G.sch) {S : Set G.sch.left} (hS : IsClosed S)
    {b : G.Point k} (hb : image b ∈ g.left '' S) :
    ∃ a : G.Point k, image a ∈ S ∧ g.left (image a) = image b := by
  obtain ⟨x, hx, he⟩ := hb
  obtain ⟨a, ha⟩ := exists_point_of_nonempty (G := G) (U := S ∩ g.left ⁻¹' {image b})
    ⟨x, hx, he⟩ (hS.inter ((isClosed_image b).preimage g.left.continuous)).isLocallyClosed
  exact ⟨a, ha.1, ha.2⟩

omit [IsAlgClosed k] in
/-- An irreducible subset of an abelian variety has finite dimension. -/
theorem exists_nat_eq_topologicalKrullDim {S : Set G.sch.left} (hS : IsIrreducible S) :
    ∃ d : ℕ, topologicalKrullDim S = d := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : WithBot ℕ∞) = G.dim := ⟨_, G.toTC.finrank_tangentSpace_eq_dim⟩
  have hle : topologicalKrullDim S ≤ D := by
    rw [hD, ← Subvariety.whole_dim G]
    exact (Topology.IsEmbedding.inclusion (Set.subset_univ S)).isInducing.topologicalKrullDim_le
  have h0 := topologicalKrullDim_nonneg_of_isIrreducible hS
  generalize topologicalKrullDim S = x at hle h0 ⊢
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      rw [← WithBot.coe_natCast, WithBot.coe_le_coe, top_le_iff] at hle
      exact absurd hle (ENat.natCast_ne_top D)
    | coe d => exact ⟨d, rfl⟩

omit [IsAlgClosed k] in
/-- The dimension of a closed irreducible image is at most the dimension of the source. -/
theorem topologicalKrullDim_image_le (g : G.sch ⟶ G.sch) {S : Set G.sch.left}
    (hS : IsClosed S) (hi : IsIrreducible S) :
    topologicalKrullDim (g.left '' S) ≤ topologicalKrullDim S := by
  obtain ⟨d, hd⟩ := exists_nat_eq_topologicalKrullDim hi
  rw [hd, Set.image_eq_range]
  exact topologicalKrullDim_range (g.left.continuous.comp continuous_subtype_val)
    ((isClosedMap_left g).comp hS.isClosedMap_subtype_val) hd.le

/-- Multiplication by a positive integer does not lower the dimension of an irreducible
closed set. Its fibers on rational points are cosets of the finite `m`-torsion
(`Standard.finite_nsmul_eq_zero`), so the fiber dimension theorem
(`Standard.exists_fiber_dimension`) gives the generic fiber dimension zero. -/
theorem topologicalKrullDim_le_nsmul_image {m : ℕ} (hm : 0 < m) {g : G.sch ⟶ G.sch}
    (hg : ∀ x : G.Point k, Additive.toMul (m • x) = Additive.toMul x ≫ g)
    {Z : Set G.sch.left} (hZ : IsClosed Z) (hi : IsIrreducible Z) :
    topologicalKrullDim Z ≤ topologicalKrullDim (g.left '' Z) := by
  have hg' : ∀ x : G.Point k, Additive.toMul ((m • AddMonoidHom.id (G.Point k)) x) =
      Additive.toMul x ≫ g := fun x => hg x
  obtain ⟨n, hdim, hlow, -⟩ := Standard.exists_fiber_dimension G.sch.hom G.sch.hom g.left
    (Over.w g) hZ hi
  obtain ⟨a, ha⟩ := exists_point_of_nonempty (G := G) hi.nonempty hZ.isLocallyClosed
  obtain ⟨C, hCZ, hCc, hCi, -, hnC⟩ := hlow _ ha (isClosed_image a)
  have : Finite {x : G.Point k // m • x = 0} := Standard.finite_nsmul_eq_zero G k hm
  let S : Set G.sch.left := ⋃ t : {x : G.Point k // m • x = 0}, {image (a + t.1)}
  have hS : IsClosed S := isClosed_iUnion_of_finite fun t => isClosed_image _
  have hCS : C ⊆ S := closed_subset_of_points hCc hS fun b hb => by
    have h1 : g.left (image b) = g.left (image a) := (hCZ hb).2
    rw [left_image_of_represented hg', left_image_of_represented hg'] at h1
    have h2 : m • b = m • a := by simpa using image_injective h1
    exact Set.mem_iUnion.mpr ⟨⟨b - a, by rw [smul_sub, h2, sub_self]⟩, by simp⟩
  have hgen := hCi.isGenericPoint_genericPoint hCc
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hCS hgen.mem)
  have hC : C = {image (a + t.1)} := by
    rw [← hgen.def, Set.mem_singleton_iff.mp ht, (isClosed_image _).closure_eq]
  have hC0 : topologicalKrullDim C ≤ 0 := by
    rw [hC]
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hn : n = 0 := by
    have h := hnC.trans hC0
    exact Nat.le_zero.mp (by exact_mod_cast h)
  rw [hdim, hn, Nat.cast_zero, zero_add, (isClosedMap_left g _ hZ).closure_eq]

/-- The images of a family of algebraic endomorphisms, as abelian subvarieties. For the
projections of a height decomposition these are the distinguished subgroups `W_ℓ` of
`def:sequence-data` in §2 of the abelian Zilber–Pink preprint. -/
theorem exists_image_subvarieties {ι : Type*} (e : ι → G.Point k →+ G.Point k)
    (he : ∀ l, Represented (e l)) :
    ∃ W : ι → Subvariety G, ∀ l y, y ∈ (W l).points ↔ ∃ t, e l t = y := by
  have hW (l : ι) : ∃ B : Subvariety G, ∀ y, y ∈ B.points ↔ ∃ t, e l t = y := by
    obtain ⟨f, hf⟩ := he l
    obtain ⟨B, hB⟩ := image_subgroup f hf
    exact ⟨B, fun y => by rw [Subvariety.mem_points, hB, image_membership hf]⟩
  choose W hW using hW
  exact ⟨W, hW⟩

/-- **Fiber bounds for the prefix projections**, §2, proof of
`prop:sequence-implies-nondensity` (`02-sequences.tex`, lines 284–298), in *The Abelian
Zilber–Pink Conjecture* (24 September 2026). Let `Y l` be the image of `X` under the prefix
sum `∑ j ∈ Finset.Iic l, e j`, closed by properness. The prefix sum before `l` kills the image
of `e l` and maps `Y l` onto `m` times the preceding parent. Take `μ l` to be the difference
of the dimensions of these two parents. By the fiber dimension theorem (Hartshorne,
*Algebraic Geometry*, II, Exercise 3.22), the local dimension of the fiber is `μ l` on a
nonempty open subset of `Y l`. Its complement pulls back to a proper closed subset of `X`.
The integers telescope to `dim X`, since the full sum is the isogeny `m`. This needs further
decomposition. -/
theorem exists_prefix_fiber_bounds (X : Set G.sch.left) (hc : IsClosed X)
    (hi : IsIrreducible X) {s : ℕ} (e : Fin s → G.Point k →+ G.Point k)
    (he : ∀ l, Represented (e l)) {m : ℕ} (hm : 0 < m)
    (hsum : ∑ l, e l = m • AddMonoidHom.id _) (hsquare : ∀ l, (e l).comp (e l) = m • e l)
    (hdisj : ∀ j l, j ≠ l → (e j).comp (e l) = 0)
    (W : Fin s → Subvariety G) (hW : ∀ l y, y ∈ (W l).points ↔ ∃ t, e l t = y) :
    ∃ (Y : Fin s → Set G.sch.left) (μ : Fin s → ℕ), (∀ l, IsClosed (Y l)) ∧
      (∀ l, IsIrreducible (Y l)) ∧
      (∀ y : G.Point k, image y ∈ X → ∀ l, image (∑ j ∈ Finset.Iic l, e j y) ∈ Y l) ∧
      ((∑ l, μ l : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X ∧
      ∃ T : Set G.sch.left, IsClosed T ∧ ¬ X ⊆ T ∧
        ∀ y : G.Point k, image y ∈ X → image y ∉ T → ∀ l,
          LocalDimLE (Y l ∩ (shift (∑ j ∈ Finset.Iic l, e j y)).left ⁻¹' (W l).carrier)
            (image (∑ j ∈ Finset.Iic l, e j y)) (μ l) := by
  classical
  have hPr (l : Fin s) : Represented (∑ j ∈ Finset.Iic l, e j) :=
    Represented.sum _ fun j _ => he j
  have hQr (l : Fin s) : Represented (∑ j ∈ Finset.Iio l, e j) :=
    Represented.sum _ fun j _ => he j
  choose gP hgP using hPr
  choose gQ hgQ using hQr
  obtain ⟨gm, hgm⟩ := (Represented.id (A := G) (K := k)).nsmul m
  have hgm' : ∀ x : G.Point k, Additive.toMul (m • x) = Additive.toMul x ≫ gm :=
    fun x => hgm x
  have hPimg (l : Fin s) (y : G.Point k) :
      (gP l).left (image y) = image (∑ j ∈ Finset.Iic l, e j y) := by
    rw [left_image_of_represented (hgP l), AddMonoidHom.finsetSum_apply]
  have hQimg (l : Fin s) (y : G.Point k) :
      (gQ l).left (image y) = image (∑ j ∈ Finset.Iio l, e j y) := by
    rw [left_image_of_represented (hgQ l), AddMonoidHom.finsetSum_apply]
  have hmimg (y : G.Point k) : gm.left (image y) = image (m • y) :=
    left_image_of_represented (f := m • AddMonoidHom.id _) hgm y
  -- The prefix sum before `l` kills `e l` and multiplies the prefix sum up to `l` by `m`.
  have hQP (l : Fin s) (y : G.Point k) :
      ∑ i ∈ Finset.Iio l, e i (∑ j ∈ Finset.Iic l, e j y) =
        m • ∑ i ∈ Finset.Iio l, e i y := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_sum, Finset.sum_eq_single i]
    · exact DFunLike.congr_fun (hsquare i) y
    · intro j _ hji
      exact DFunLike.congr_fun (hdisj i j (Ne.symm hji)) y
    · intro hi'
      exact absurd (Finset.mem_Iic.mpr (Finset.mem_Iio.mp hi).le) hi'
  have hQe (l : Fin s) (t : G.Point k) : ∑ i ∈ Finset.Iio l, e i (e l t) = 0 :=
    Finset.sum_eq_zero fun i hi => DFunLike.congr_fun (hdisj i l (Finset.mem_Iio.mp hi).ne) t
  -- The parents `Y l`: images of `X` under the prefix sums.
  let Y : Fin s → Set G.sch.left := fun l => (gP l).left '' X
  have hYc (l : Fin s) : IsClosed (Y l) := isClosedMap_left _ _ hc
  have hYi (l : Fin s) : IsIrreducible (Y l) := hi.image _ (gP l).left.continuous.continuousOn
  have hXY (y : G.Point k) (hy : image y ∈ X) (l : Fin s) :
      image (∑ j ∈ Finset.Iic l, e j y) ∈ Y l := ⟨image y, hy, hPimg l y⟩
  -- The fiber dimension theorem for the prefix sum before `l` on `Y l`.
  choose μ hdim _ U hUo hUne hfib using fun l => Standard.exists_fiber_dimension G.sch.hom
    G.sch.hom (gQ l).left (Over.w (gQ l)) (hYc l) (hYi l)
  refine ⟨Y, μ, hYc, hYi, hXY, ?_, ?_⟩
  · have hc' (l : Fin s) : topologicalKrullDim (Y l) =
        μ l + topologicalKrullDim ((gQ l).left '' Y l) := by
      rw [hdim l, (isClosedMap_left _ _ (hYc l)).closure_eq]
    -- The image of `Y l'` before `l'` contains `m • Y l`, of the same dimension as `Y l`.
    have hstep (l l' : Fin s) (h : (l' : ℕ) = l + 1) :
        topologicalKrullDim (Y l) ≤ topologicalKrullDim ((gQ l').left '' Y l') := by
      refine (topologicalKrullDim_le_nsmul_image hm hgm' (hYc l) (hYi l)).trans ?_
      refine (Topology.IsEmbedding.inclusion ?_).isInducing.topologicalKrullDim_le
      refine closed_subset_of_points (isClosedMap_left _ _ (hYc l))
        (isClosedMap_left _ _ (hYc l')) fun b hb => ?_
      obtain ⟨b', hb'Y, hb'⟩ := exists_point_of_mem_image gm (hYc l) hb
      obtain ⟨a, haX, ha⟩ := exists_point_of_mem_image (gP l) hc hb'Y
      rw [hmimg] at hb'
      rw [hPimg] at ha
      have e1 := image_injective hb'
      have e2 := image_injective ha
      have hI : Finset.Iio l' = Finset.Iic l := by
        ext j
        simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]
        constructor <;> intro <;> omega
      refine ⟨image (∑ j ∈ Finset.Iic l', e j a), hXY a haX l', ?_⟩
      rw [hQimg, hQP, hI, e2, e1]
    rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero]
      exact topologicalKrullDim_nonneg_of_isIrreducible hi
    obtain ⟨N, rfl⟩ : ∃ N, s = N + 1 := ⟨s - 1, by omega⟩
    let n' : ℕ → WithBot ℕ∞ := fun L => if h : L < N + 1 then (μ ⟨L, h⟩ : WithBot ℕ∞) else 0
    let a' : ℕ → WithBot ℕ∞ := fun L =>
      if h : L < N + 1 then topologicalKrullDim (Y ⟨L, h⟩) else 0
    let c' : ℕ → WithBot ℕ∞ := fun L =>
      if h : L < N + 1 then topologicalKrullDim ((gQ ⟨L, h⟩).left '' Y ⟨L, h⟩) else 0
    have key := sum_le_of_steps (N := N + 1) n' a' c'
      (fun l hl => by simp only [n', a', c', hl, ↓reduceDIte]; exact hc' _)
      (fun l hl => by
        simp only [a', c', hl, show l < N + 1 by omega, ↓reduceDIte]
        exact hstep _ _ rfl)
      (by
        simp only [c', Nat.succ_pos N, ↓reduceDIte]
        exact topologicalKrullDim_nonneg_of_isIrreducible
          ((hYi _).image _ (gQ _).left.continuous.continuousOn))
      N (Nat.lt_succ_self N)
    have hsum' : ((∑ l, μ l : ℕ) : WithBot ℕ∞) = ∑ L ∈ Finset.range (N + 1), n' L := by
      rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [n', l.isLt, ↓reduceDIte]
    rw [hsum']
    refine key.trans ?_
    simp only [a', Nat.lt_succ_self N, ↓reduceDIte]
    exact topologicalKrullDim_image_le _ hc hi
  · -- The complement of the open sets pulls back to a proper closed subset of `X`.
    have hTl (l : Fin s) : IsClosed (X ∩ (gP l).left ⁻¹' (U l)ᶜ) :=
      hc.inter ((hUo l).isClosed_compl.preimage (gP l).left.continuous)
    refine ⟨⋃ l, X ∩ (gP l).left ⁻¹' (U l)ᶜ, isClosed_iUnion_of_finite hTl, fun hXT => ?_,
      fun y hy hyT l => ?_⟩
    · have hgen := hi.isGenericPoint_genericPoint hc
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (hXT hgen.mem)
      have hsub := closure_minimal (Set.singleton_subset_iff.mpr hl) (hTl l)
      rw [hgen.def] at hsub
      obtain ⟨p, hpU, x, hxX, rfl⟩ := hUne l
      exact (hsub hxX).2 hpU
    · set z := ∑ j ∈ Finset.Iic l, e j y with hz
      have hxU : image z ∈ U l := by
        by_contra hn
        exact hyT (Set.mem_iUnion.mpr ⟨l, hy, by rw [Set.mem_preimage, hPimg]; exact hn⟩)
      have hsub' : (shift z).left ⁻¹' (W l).carrier ⊆
          (gQ l).left ⁻¹' {(gQ l).left (image z)} := by
        rw [hQimg]
        refine closed_subset_of_points ((W l).closed.preimage (shift z).left.continuous)
          ((isClosed_image _).preimage (gQ l).left.continuous) fun a ha => ?_
        rw [Set.mem_preimage, shift_image] at ha
        obtain ⟨t, ht⟩ := (hW l (a - z)).mp ha
        rw [Set.mem_preimage, hQimg, Set.mem_singleton_iff, ← sub_add_cancel a z, ← ht]
        simp only [map_add, Finset.sum_add_distrib, hQe, zero_add]
      exact LocalDimLE.mono (Set.inter_subset_inter_right _ hsub')
        (hfib l _ ⟨hxU, hXY y hy l⟩)

/-- **Fiber bounds along a generic sequence**, §2, proof of
`prop:sequence-implies-nondensity` (`02-sequences.tex`, lines 284–299). A generic sequence
eventually avoids the proper closed subset of `exists_prefix_fiber_bounds`. Thus
`eq:sequence-fibers` holds for the prefix points after discarding finitely many terms. -/
theorem exists_prefix_fiber_bounds_of_generic (X : Set G.sch.left)
    (hc : IsClosed X) (hi : IsIrreducible X) (x : ℕ → G.Point k) (hx : ∀ i, image (x i) ∈ X)
    (hgen : ZariskiGeneric X x) {s : ℕ} (e : Fin s → G.Point k →+ G.Point k)
    (he : ∀ l, Represented (e l)) {m : ℕ} (hm : 0 < m)
    (hsum : ∑ l, e l = m • AddMonoidHom.id _) (hsquare : ∀ l, (e l).comp (e l) = m • e l)
    (hdisj : ∀ j l, j ≠ l → (e j).comp (e l) = 0)
    (W : Fin s → Subvariety G) (hW : ∀ l y, y ∈ (W l).points ↔ ∃ t, e l t = y) :
    ∃ (Y : Fin s → Set G.sch.left) (μ : Fin s → ℕ), (∀ l, IsClosed (Y l)) ∧
      (∀ l, IsIrreducible (Y l)) ∧ (∀ i l, image (∑ j ∈ Finset.Iic l, e j (x i)) ∈ Y l) ∧
      ((∑ l, μ l : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X ∧
      ∀ᶠ i in atTop, ∀ l,
        LocalDimLE (Y l ∩ (shift (∑ j ∈ Finset.Iic l, e j (x i))).left ⁻¹' (W l).carrier)
          (image (∑ j ∈ Finset.Iic l, e j (x i))) (μ l) := by
  obtain ⟨Y, μ, hYc, hYi, hXY, hμ, T, hT, hXT, hfib⟩ :=
    exists_prefix_fiber_bounds X hc hi e he hm hsum hsquare hdisj W hW
  refine ⟨Y, μ, hYc, hYi, fun i => hXY (x i) (hx i), hμ, ?_⟩
  filter_upwards [hgen T hT hXT] with i hiT
  exact hfib (x i) (hx i) hiT

end Fibers

section AllHigh

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- The complex Lie algebra at the origin, using the differential of the structural
morphism in OAI to define the relative tangent space. -/
noncomputable abbrev HighLie [Algebra k ℂ] (G : AbVar k) :=
  G.sch.hom.Tangent (schemePt (0 : G.Point ℂ))

/-- The complex differential at zero of the morphism representing an endomorphism.
The geometric origin comes from the rational origin by base change. -/
noncomputable def highDifferential [Algebra k ℂ] {G : AbVar k} {g : G.Point k →+ G.Point k}
    (hg : Represented g) : HighLie G →ₗ[ℂ] HighLie G := by
  let f := hg.choose
  have h : Additive.toMul (0 : G.Point k) = Additive.toMul (0 : G.Point k) ≫ f := by
    simpa only [map_zero] using hg.choose_spec 0
  refine f.left.dPt (𝟙 _) (f := G.sch.hom) (g := G.sch.hom)
    (by rw [Over.w, Category.comp_id]) ?_
  let ι := Algebra.ofId k ℂ
  rw [← map_zero (G.map ι)]
  change schemePt (Additive.ofMul (Additive.toMul (G.map ι 0) ≫ f) : G.Point ℂ) = _
  congr 1
  change Additive.ofMul ((specMap ι ≫ Additive.toMul (0 : G.Point k)) ≫ f) =
    Additive.ofMul (specMap ι ≫ Additive.toMul (0 : G.Point k))
  rw [Category.assoc, ← h]

/-- Projection exclusion in §3 (`eq:excluded-tangent-configuration`).
Test the matrix `∑ a, w a • F a` on the product of the images of the endomorphisms
`B j`. These exhaust the abelian product directions by Poincaré reducibility. The
dimension on the left is tested on every choice of irreducible closed subsets of
the indicated local fibers through the marked points. The column compositions
with the `B j` compute the rank on the right by surjectivity onto the image Lie
algebras. The cutoff index may depend on the chosen direction. -/
def HighProjectionExcluded [Algebra k ℂ] {G : AbVar k} {s m : ℕ}
    (Y : Fin s → Set G.sch.left) (y : ℕ → Fin s → G.Point k)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (w : Fin m → ℝ) : Prop :=
  ∀ (C : Fin s → Subvariety G) (B : Fin s → (G.Point k →+ G.Point k)),
    ∀ hB : ∀ j, Represented (B j),
      (∀ j p, p ∈ (C j).points ↔ ∃ t, B j t = p) → (∃ j, B j ≠ 0) →
      ∀ᶠ i in atTop, ∀ Z : Fin s → Set G.sch.left,
        (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l) ∧ image (y i l) ∈ Z l ∧
          Z l ⊆ Y l ∩ (shift (y i l)).left ⁻¹' (C l).carrier) →
        (∑ l, topologicalKrullDim (Z l)) <
          (Module.finrank ℂ (Submodule.span ℂ (Set.range (fun x : Fin s → HighLie G =>
            fun l : Fin s => ∑ a, ∑ j,
              (w a : ℂ) • highDifferential ((hF a l j).comp (hB j)) (x j)))) : WithBot ℕ∞)

/-- One output coordinate of a real matrix of homomorphisms applied to the
height vectors after dividing column `j` by `R j`. -/
noncomputable def normalizedHighImage {G : AbVar k} {s m : ℕ}
    {V : Type} [AddCommGroup V] [Module ℝ V]
    (h : G.Point k →+ V) (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (w : Fin m → ℝ) (y : Fin s → G.Point k) (R : Fin s → ℝ) (l : Fin s) : V :=
  ∑ a, ∑ j, w a • ((R j)⁻¹ • h (F a l j (y j)))

/-- The complementary operator `n² (1 - j P ρ)` of the all-high theorem,
evaluated in a real module by applying `h` to the points in each term. -/
noncomputable def highResidual {G : AbVar k} {s m : ℕ}
    {V : Type} [AddCommGroup V] [Module ℝ V] (h : G.Point k →+ V) (n : ℕ)
    (e : Fin s → (G.Point k →+ G.Point k)) (E : Fin m → (G.Point k →+ G.Point k))
    (z : Fin m → ℝ) (y : Fin s → G.Point k) (R : Fin s → ℝ) (l : Fin s) : V :=
  ((n : ℝ) ^ 2 * (R l)⁻¹) • h (y l) -
    ∑ a, ∑ j, (z a * (R j)⁻¹) • h (e l (E a (e j (y j))))

/-- The rank of the span of a family depends only on the family. -/
theorem lt_finrank_of_eq {V ι : Type*} [AddCommGroup V] [Module ℂ V] {f f' : ι → V} (h : f = f')
    {N : WithBot ℕ∞}
    (hN : N < (Module.finrank ℂ (Submodule.span ℂ (Set.range f')) : WithBot ℕ∞)) :
    N < (Module.finrank ℂ (Submodule.span ℂ (Set.range f)) : WithBot ℕ∞) := by
  rw [h]
  exact hN

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- Exclusion on the endomorphism ring gives exclusion for abelian subvarieties. -/
theorem lt_finrank_of_dimN {G : AbVar k} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (R : HighProjection.LieRep G V) {t r : ℕ} (w : Fin r → ℝ) (Y : Fin t → Set G.sch.left)
    (y : ℕ → Fin t → G.Point k) (F : Fin r → Fin t → Fin t → HighProjection.endRing G)
    (hexcl : ∀ B : Fin t → HighProjection.endRing G, (∃ j, B j ≠ 0) →
      ∀ᶠ i in atTop, ∀ Z : Fin t → Set G.sch.left,
        (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l) ∧ image (y i l) ∈ Z l ∧ Z l ⊆ Y l ∧
          ∀ p, image p ∈ Z l → ∃ q, p - y i l = HighProjection.hom (B l) q) →
        ∑ l, HighProjection.dimN (Z l) < Module.finrank ℂ (Submodule.span ℂ (Set.range
          fun (x : Fin t → V) (l : Fin t) =>
            ∑ c, ∑ j, (w c : ℂ) • R.D (F c l j * B j) (x j)))) :
    ∀ (C : Fin t → Subvariety G) (B : Fin t → (G.Point k →+ G.Point k)),
      ∀ hB : ∀ j, Represented (B j),
        (∀ j p, p ∈ (C j).points ↔ ∃ t, B j t = p) → (∃ j, B j ≠ 0) →
        ∀ᶠ i in atTop, ∀ Z : Fin t → Set G.sch.left,
          (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l) ∧ image (y i l) ∈ Z l ∧
            Z l ⊆ Y l ∩ (shift (y i l)).left ⁻¹' (C l).carrier) →
          (∑ l, topologicalKrullDim (Z l)) <
            (Module.finrank ℂ (Submodule.span ℂ (Set.range (fun x : Fin t → V =>
              fun l : Fin t => ∑ a, ∑ j, (w a : ℂ) • R.D (F a l j * ⟨B j, hB j⟩) (x j)))) :
                WithBot ℕ∞) := by
  intro C B hB hC ⟨j₀, hj₀⟩
  let B₀ (j : Fin t) : HighProjection.endRing G := ⟨B j, hB j⟩
  filter_upwards [hexcl B₀ ⟨j₀, fun h0 => hj₀ (congrArg Subtype.val h0)⟩] with i hi Z hZ
  have h1 := hi Z fun l => by
    obtain ⟨hc, hir, hz, hsub⟩ := hZ l
    refine ⟨hc, hir, hz, fun x hx => (hsub hx).1, fun p hp => ?_⟩
    have h2 := (hsub hp).2
    rw [Set.mem_preimage, shift_image] at h2
    obtain ⟨q, hq⟩ := (hC l _).mp h2
    exact ⟨q, hq.symm⟩
  have h2 : ∑ l, topologicalKrullDim (Z l) = ((∑ l, HighProjection.dimN (Z l) : ℕ) :
      WithBot ℕ∞) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun l _ => (HighProjection.dimN_eq (hZ l).2.1).symm
  rw [h2]
  exact_mod_cast h1

/-- Reordering of a fourfold sum. -/
theorem sum_rotate {M α β γ δ : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
  calc
    _ = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ a, ∑ c, f a b c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The action on the Lie algebra, as a representation of the endomorphism ring. -/
theorem exists_lieRep_highLie [Algebra k ℂ] {G : AbVar k} (hreg : HighProjection.RegularEnd G) :
    ∃ R : HighProjection.LieRep G (HighLie G), ∀ (g : G.Point k →+ G.Point k) (hg : Represented g),
      highDifferential hg = R.D ⟨g, hg⟩ := by
  obtain ⟨R, hR⟩ := hreg.exists_lieRep
  exact ⟨R, fun g hg => (hR ⟨g, hg⟩).symm⟩

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- Exclusion on the endomorphism ring gives `HighProjectionExcluded`. -/
theorem highProjectionExcluded_of_dimN [Algebra k ℂ] {G : AbVar k}
    (R : HighProjection.LieRep G (HighLie G)) {t r : ℕ} (w : Fin r → ℝ)
    (Y : Fin t → Set G.sch.left) (y : ℕ → Fin t → G.Point k)
    (F₀ : Fin r → Fin t → Fin t → HighProjection.endRing G)
    (F : Fin r → Fin t → Fin t → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (h₀ : ∀ a l j, F a l j = HighProjection.hom (F₀ a l j))
    (h : ∀ (g : G.Point k →+ G.Point k) (hg : Represented g), highDifferential hg = R.D ⟨g, hg⟩)
    (hexcl : ∀ B : Fin t → HighProjection.endRing G, (∃ j, B j ≠ 0) →
      ∀ᶠ i in atTop, ∀ Z : Fin t → Set G.sch.left,
        (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l) ∧ image (y i l) ∈ Z l ∧ Z l ⊆ Y l ∧
          ∀ p, image p ∈ Z l → ∃ q, p - y i l = HighProjection.hom (B l) q) →
        ∑ l, HighProjection.dimN (Z l) < Module.finrank ℂ (Submodule.span ℂ (Set.range
          fun (x : Fin t → HighLie G) (l : Fin t) =>
            ∑ c, ∑ j, (w c : ℂ) • R.D (F₀ c l j * B j) (x j)))) :
    HighProjectionExcluded Y y F hF w := by
  intro C B hB hC hne
  filter_upwards [lt_finrank_of_dimN R w Y y F₀ hexcl C B hB hC hne] with i hi Z hZ
  refine lt_finrank_of_eq (funext fun x => funext fun l => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun j _ => ?_) (hi Z hZ)
  exact congrArg (fun M : HighLie G →ₗ[ℂ] HighLie G => (w a : ℂ) • M (x j)) ((h _ _).trans
    (congrArg R.D (Subtype.ext
      (congrArg (fun g : G.Point k →+ G.Point k => g.comp (B j)) (h₀ a l j)))))

/-- `exists_high_projection_excluded`, from finite generation and Poincaré reducibility of the
endomorphism ring. The quotient construction is `HighProjection.State.exists_excluded`; the
matrix comes from `HighProjection.exists_complementary_matrix`. -/
theorem exists_high_projection_excluded_of_regular (G : AbVar k)
    [Module.Finite ℤ (HighProjection.endRing G)] (hreg : HighProjection.RegularEnd G)
    {s : ℕ} (e : Fin s → (G.Point k →+ G.Point k)) (he : ∀ l, Represented (e l))
    {n : ℕ} (hn : 0 < n) (hsum : ∑ l, e l = n • AddMonoidHom.id _)
    (W : Fin s → Subvariety G) (hW : ∀ l p, p ∈ (W l).points ↔ ∃ t, e l t = p)
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (μ : Fin s → ℕ) (y : ℕ → Fin s → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (hfib : ∀ᶠ i in atTop, ∀ l,
      LocalDimLE (Y l ∩ (shift (y i l)).left ⁻¹' (W l).carrier) (image (y i l)) (μ l))
    (d : ℕ) (hd : ((d + ∑ l, μ l : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d)) :
    ∃ (_ : Algebra k ℂ) (t : ℕ) (_ : Nonempty (Fin t)) (κ : Fin t → Fin s)
      (u : ℕ → ℕ) (π : Fin t → (G.Point k →+ G.Point k)) (Y' : Fin t → Set G.sch.left)
      (r : ℕ) (F : Fin r → Fin t → Fin t → (G.Point k →+ G.Point k))
      (hF : ∀ a l j, Represented (F a l j)) (w : Fin r → ℝ),
      StrictMono κ ∧ StrictMono u ∧ (∀ j, Represented (π j)) ∧
      (∀ j, (π j).comp (e (κ j)) ≠ 0) ∧
      (∀ l, IsClosed (Y' l)) ∧ (∀ l, IsIrreducible (Y' l)) ∧
      (∀ i l, image (π l (y (u i) (κ l))) ∈ Y' l) ∧
      HighProjectionExcluded Y' (fun i l => π l (y (u i) (κ l))) F hF w ∧
      ∀ {T : Type} [AddCommGroup T] [Module ℝ T] (h : G.Point k →+ T)
          (x : Fin s → G.Point k) (R : Fin s → ℝ) (l : Fin t),
        ((n : ℝ) ^ 2) • normalizedHighImage h F w (fun j => π j (x (κ j))) (R ∘ κ) l =
          ∑ a, ∑ j, w a • highResidual (h.comp ((F a l j).comp (π j))) n e E z x R (κ j) := by
  obtain ⟨alg⟩ : Nonempty (Algebra k ℂ) :=
    ⟨(IsAlgClosed.lift (R := ℚ) (S := k) (M := ℂ)).toRingHom.toAlgebra⟩
  obtain ⟨R, hR⟩ := exists_lieRep_highLie hreg
  let e₀ (l : Fin s) : HighProjection.endRing G := ⟨e l, he l⟩
  let E₀ (a : Fin m) : HighProjection.endRing G := ⟨E a, hE a⟩
  have hsum₀ : ∑ l, e₀ l = n • 1 := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hsum
  obtain ⟨t, ht, κ, u, π, Y', r, F, w, hκ, hu, hne', hYc', hYi', hmem, hexcl, hF⟩ :=
    HighProjection.exists_projection R hreg e₀ hn hsum₀ Y hYc hYi μ y hy (by
      filter_upwards [hfib] with i hi l K hK hKc hKi hyK hKe
      rw [HighProjection.dimN_le_iff hKi]
      refine hi l K (Set.subset_inter hK ?_) hKc hKi hyK
      refine closed_subset_of_points hKc ((W l).closed.preimage (shift (y i l)).left.continuous)
        fun p hp => ?_
      obtain ⟨q, hq⟩ := hKe p hp
      rw [Set.mem_preimage, shift_image, hq]
      exact (hW l _).mpr ⟨q, rfl⟩) d hd E₀ z hz
  refine ⟨alg, t, ht, κ, u, fun j => HighProjection.hom (π j), Y', r,
    fun a l j => HighProjection.hom (F a l j), fun a l j => HighProjection.rep _, w, hκ, hu,
    fun j => HighProjection.rep _, fun j h0 => hne' j (Subtype.ext h0), hYc', hYi', hmem, ?_, ?_⟩
  · exact highProjectionExcluded_of_dimN R w Y' _ F _ _ (fun _ _ _ => rfl) hR hexcl
  · intro T _ _ h x Q l
    -- The relation of the matrix with the projected projector, at the point `e i (x i)`.
    let g (i : Fin s) : HighProjection.endRing G →+ T :=
      { toFun := fun f => h (HighProjection.hom f (e i (x i)))
        map_zero' := map_zero h
        map_add' := fun _ _ => map_add h _ _ }
    have h0 : ∑ a, ∑ j, w a • ∑ b, ∑ i, (z b * (Q i)⁻¹) •
        g i (F a l j * (π j * e₀ (κ j) * E₀ b)) = 0 := by
      have h1 : ∑ i, (Q i)⁻¹ • ∑ j, ∑ b, ∑ a, (w a * z b) •
          g i (F a l j * (π j * e₀ (κ j) * E₀ b)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hF, smul_zero]
      rw [← h1]
      simp only [Finset.smul_sum, smul_smul]
      rw [sum_rotate]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      congr 1
      ring
    simp only [normalizedHighImage, highResidual, smul_sub, Finset.sum_sub_distrib]
    refine Eq.trans ?_ ((sub_zero _).symm.trans (congrArg _ h0.symm))
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    change ((n : ℝ) ^ 2 * (w a * (Q (κ j))⁻¹)) • _ = (w a * ((n : ℝ) ^ 2 * (Q (κ j))⁻¹)) • _
    rw [mul_left_comm]
    rfl

/-- Projection reduction, §3, `lemma:projection`, and §2, `lemma:real-calculus`.
Iterate the quotient construction while a product direction violates exclusion.
The gain in fiber bounds pays for the loss of rank (`eq:projection-codimension`).
Discard factors with trivial distinguished subgroup. Realize the surviving quotient
maps up to isogeny as endomorphisms `π j` into `G`, take closures of generic
subsequences as parents and extend the final projector by the identity on
complementary factors. The final identity is `Φ'π = Φ'πΦ` evaluated on arbitrary
real combinations. This step uses no heights. This needs further decomposition. -/
theorem exists_high_projection_excluded (G : AbVar k)
    {s : ℕ} (e : Fin s → (G.Point k →+ G.Point k)) (he : ∀ l, Represented (e l))
    (hne : ∀ l, e l ≠ 0) {n : ℕ} (hn : 0 < n) (hsum : ∑ l, e l = n • AddMonoidHom.id _)
    (hsquare : ∀ l, (e l).comp (e l) = n • e l)
    (hdisj : ∀ j l, j ≠ l → (e j).comp (e l) = 0)
    (W : Fin s → Subvariety G) (hW : ∀ l p, p ∈ (W l).points ↔ ∃ t, e l t = p)
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (μ : Fin s → ℕ) (y : ℕ → Fin s → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (hfib : ∀ᶠ i in atTop, ∀ l,
      LocalDimLE (Y l ∩ (shift (y i l)).left ⁻¹' (W l).carrier) (image (y i l)) (μ l))
    (d : ℕ) (hd : ((d + ∑ l, μ l : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d)) :
    ∃ (_ : Algebra k ℂ) (t : ℕ) (_ : Nonempty (Fin t)) (κ : Fin t → Fin s)
      (u : ℕ → ℕ) (π : Fin t → (G.Point k →+ G.Point k)) (Y' : Fin t → Set G.sch.left)
      (r : ℕ) (F : Fin r → Fin t → Fin t → (G.Point k →+ G.Point k))
      (hF : ∀ a l j, Represented (F a l j)) (w : Fin r → ℝ),
      StrictMono κ ∧ StrictMono u ∧ (∀ j, Represented (π j)) ∧
      (∀ j, (π j).comp (e (κ j)) ≠ 0) ∧
      (∀ l, IsClosed (Y' l)) ∧ (∀ l, IsIrreducible (Y' l)) ∧
      (∀ i l, image (π l (y (u i) (κ l))) ∈ Y' l) ∧
      HighProjectionExcluded Y' (fun i l => π l (y (u i) (κ l))) F hF w ∧
      ∀ {T : Type} [AddCommGroup T] [Module ℝ T] (h : G.Point k →+ T)
          (x : Fin s → G.Point k) (R : Fin s → ℝ) (l : Fin t),
        ((n : ℝ) ^ 2) • normalizedHighImage h F w (fun j => π j (x (κ j))) (R ∘ κ) l =
          ∑ a, ∑ j, w a • highResidual (h.comp ((F a l j).comp (π j))) n e E z x R (κ j) := by
  have : Module.Finite ℤ (HighProjection.endRing G) := Standard.finite_endomorphisms G k
  exact exists_high_projection_excluded_of_regular G (fun _ hf => Standard.exists_regular hf)
    e he hn hsum W hW Y hYc hYi μ y hy hfib d hd E hE z hz

/-- Uniform lower bound for rational homomorphisms in a neighborhood of the limiting
map. Use §3, `prop:tangent`, and §4, `lemma:intersection-lower-bound`, to fix the
multiplicative constant in `thm:dill-form`. The dyadic balancing and comparison in
`thm:all-high` then give the bound, with a cutoff that may depend on the rational
map. For one factor apply the duplication argument to any violating subsequence.
This needs further decomposition. -/
theorem eventually_le_sum_norm_normalizedHighImage [Algebra k ℂ] {G : AbVar k}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h)
    {s m : ℕ} [Nonempty (Fin s)]
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (y : ℕ → Fin s → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (R : ℕ → Fin s → ℝ) (hR : ∀ i l, 1 ≤ R i l)
    (hbound : ∀ l, ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (hgrow : ∀ l, Tendsto (fun i => R i l) atTop atTop)
    (hlower : ∀ l, ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖(R i l)⁻¹ • h (y i l)‖)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (w : Fin m → ℝ) (hexcl : HighProjectionExcluded Y y F hF w) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : Fin m → ℝ in 𝓝 w, (∀ a, ∃ b : ℚ, q a = (b : ℝ)) →
      ∀ᶠ i in atTop, c ≤ ∑ l, ‖normalizedHighImage h F q (y i) (R i) l‖ := by
  sorry

omit [IsAlgClosed k] in
/-- The upper scale bound is preserved by a fixed homomorphism (§3, `lemma:projection`). -/
theorem exists_bound_normalized_high_map {G : AbVar k}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h)
    (y : ℕ → G.Point k) (R : ℕ → ℝ) (hbound : ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R i)⁻¹ • h (y i)‖ ≤ C)
    {g : G.Point k →+ G.Point k} (hg : Represented g) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R i)⁻¹ • h (g (y i))‖ ≤ C := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨K, hK⟩ := hh.exists_norm_map_le hh hg
  refine ⟨|K| * C, ?_⟩
  filter_upwards [hC] with i hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (abs_nonneg K))
  rw [norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((hK _).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))) (norm_nonneg _)

/-- Apply a represented endomorphism to every term of the complementary image.
The result still tends to zero by §2, `lemma:real-calculus`. -/
theorem tendsto_highResidual_comp {G : AbVar k} {s m : ℕ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) (n : ℕ)
    (e : Fin s → (G.Point k →+ G.Point k)) (E : Fin m → (G.Point k →+ G.Point k))
    (z : Fin m → ℝ) (y : ℕ → Fin s → G.Point k) (R : ℕ → Fin s → ℝ) (l : Fin s)
    (hlim : Tendsto (fun i => highResidual h n e E z (y i) (R i) l) atTop (𝓝 0))
    {g : G.Point k →+ G.Point k} (hg : Represented g) :
    Tendsto (fun i => highResidual (h.comp g) n e E z (y i) (R i) l) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hh.exists_norm_sum_smul_map_le hh hg
  refine squeeze_zero_norm (a := fun i => C * ‖highResidual h n e E z (y i) (R i) l‖)
    (fun i => ?_) (by simpa using hlim.norm.const_mul C)
  let c : Unit ⊕ (Fin m × Fin s) → ℝ :=
    Sum.elim (fun _ => (n : ℝ) ^ 2 * (R i l)⁻¹) fun q => -(z q.1 * (R i q.2)⁻¹)
  let p : Unit ⊕ (Fin m × Fin s) → G.Point k :=
    Sum.elim (fun _ => y i l) fun q => e l (E q.1 (e q.2 (y i q.2)))
  simpa only [c, p, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    Fintype.sum_prod_type, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg,
    highResidual, AddMonoidHom.comp_apply] using hC Finset.univ c p

omit [IsAlgClosed k] in
/-- Passing to nearby homomorphisms in the real height space, as in
`eq:high-small-image` of §4. The normalized inputs are bounded, so convergence
to zero persists in the joint limit of coefficients and sequence index. -/
theorem tendsto_sum_norm_normalizedHighImage {G : AbVar k}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h)
    {s m : ℕ} (y : ℕ → Fin s → G.Point k) (R : ℕ → Fin s → ℝ)
    (hbound : ∀ l, ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (w : Fin m → ℝ)
    (hsmall : ∀ l, Tendsto (fun i => normalizedHighImage h F w (y i) (R i) l) atTop (𝓝 0)) :
    Tendsto (fun p : (Fin m → ℝ) × ℕ => ∑ l,
      ‖normalizedHighImage h F p.1 (y p.2) (R p.2) l‖) (𝓝 w ×ˢ atTop) (𝓝 0) := by
  let L := 𝓝 w ×ˢ (atTop : Filter ℕ)
  have hq : Tendsto Prod.fst L (𝓝 w) := Filter.tendsto_fst
  have hi : Tendsto Prod.snd L atTop := Filter.tendsto_snd
  have hterm (l : Fin s) (a : Fin m) (j : Fin s) :
      Tendsto (fun p : (Fin m → ℝ) × ℕ =>
        (p.1 a - w a) • ((R p.2 j)⁻¹ • h (F a l j (y p.2 j)))) L (𝓝 0) := by
    refine (tendsto_sub_nhds_zero_iff.2 (tendsto_pi_nhds.1 hq a)).zero_smul_isBoundedUnder_le ?_
    obtain ⟨C, hC⟩ := exists_bound_normalized_high_map h hh
      (fun i => y i j) (fun i => R i j) (hbound j) (hF a l j)
    exact ⟨C, hi.eventually hC⟩
  have hrow (l : Fin s) :
      Tendsto (fun p => normalizedHighImage h F p.1 (y p.2) (R p.2) l) L (𝓝 0) := by
    have hdiff := tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_finsetSum Finset.univ fun j _ => hterm l a j
    simpa only [normalizedHighImage, sub_smul, Finset.sum_sub_distrib, Finset.sum_const_zero,
      Function.comp_apply, sub_add_cancel, add_zero] using
      hdiff.add ((hsmall l).comp hi)
  simpa only [norm_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun l _ => (hrow l).norm

/-- **The all-high sequence theorem on one ambient variety**, §2 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `02-sequences.tex`): `def:sequence-data` (lines 120–155) and
`thm:sequence` (lines 162–178) for all-high data, which §4 proves as `thm:all-high`
(`04-high.tex`, lines 193–433).

Every ambient `A_ℓ` is `G`, with distinguished subgroup `W l`, the image of the projection
`e l`, parent `Y l`, integer `μ l`, marked points `y i l` and scale `R i l ^ 2`. The
hypotheses are `eq:sequence-fibers`, after discarding finitely many terms, the conditions on
the scales, and `eq:sequence-nondegenerate` for endomorphisms; other targets reduce to these
by composing with a homomorphism back, by Poincaré reducibility. The map `j` sending `p` to
`(e l p)_l` is an isogeny onto `∏ W l`, with left inverse `ρ = n⁻² ∑ l, e l ∘ pr_l`. The
limit `P = ∑ a, z a • E a` of rational projectors is idempotent and has complex Lie rank at
most `d`, by continuity of minors. Hence `V = j (im P)` is the image of the idempotent
`j P ρ` and has codimension greater than `∑ l, μ l` in `Lie (∏ W l)`. The last hypothesis
says that `n ^ 2` times the complementary idempotent `1 - j P ρ`, whose kernel is `V`, sends
the normalized points `(y i l / R i l)_l` to zero. By `lemma:real-calculus` so does the
orthogonal projector with kernel `V`. This is `eq:forbidden-sequence`. The proof passes
to the quotient maps of `exists_high_projection_excluded` and applies the height bound
to one fixed rational approximation. -/
theorem no_forbidden_sequence_allHigh (G : AbVar k)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h)
    {s : ℕ} (e : Fin s → (G.Point k →+ G.Point k)) (he : ∀ l, Represented (e l))
    (hne : ∀ l, e l ≠ 0) {n : ℕ} (hn : 0 < n) (hsum : ∑ l, e l = n • AddMonoidHom.id _)
    (hsquare : ∀ l, (e l).comp (e l) = n • e l)
    (hdisj : ∀ j l, j ≠ l → (e j).comp (e l) = 0)
    (W : Fin s → Subvariety G) (hW : ∀ l p, p ∈ (W l).points ↔ ∃ t, e l t = p)
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (μ : Fin s → ℕ) (y : ℕ → Fin s → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (R : ℕ → Fin s → ℝ) (hR : ∀ i l, 1 ≤ R i l)
    (hfib : ∀ᶠ i in atTop, ∀ l,
      LocalDimLE (Y l ∩ (shift (y i l)).left ⁻¹' (W l).carrier) (image (y i l)) (μ l))
    (hbound : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ l, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (hgrow : ∀ l, Tendsto (fun i => R i l) atTop atTop)
    (hnd : ∀ (l : Fin s) (g : G.Point k →+ G.Point k), Represented g → g.comp (e l) ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖(R i l)⁻¹ • h (g (y i l))‖)
    (d : ℕ) (hd : ((d + ∑ l, μ l : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hΦ : ∀ l, Tendsto (fun i => ((n : ℝ) ^ 2 * (R i l)⁻¹) • h (y i l) -
      ∑ a, ∑ l', (z a * (R i l')⁻¹) • h (e l (E a (e l' (y i l'))))) atTop (𝓝 0)) :
    False := by
  obtain ⟨ak, t, ht, κ, u, π, Y', r, F, hF, w, hκ, hu, hπ, hπe, hYc', hYi', hy',
    hexcl, hfactor⟩ := exists_high_projection_excluded G e he hne hn hsum hsquare hdisj
      W hW Y hYc hYi μ y hy hfib d hd E hE z hz
  let y' (i : ℕ) (j : Fin t) := π j (y (u i) (κ j))
  let R' (i : ℕ) := R (u i) ∘ κ
  have hbound' (j : Fin t) : ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R' i j)⁻¹ • h (y' i j)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbound
    exact exists_bound_normalized_high_map h hh (fun i => y (u i) (κ j)) (fun i => R' i j)
      ⟨C, (hu.tendsto_atTop.eventually hC).mono fun _ hi => hi (κ j)⟩ (hπ j)
  have hlower' (j : Fin t) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖(R' i j)⁻¹ • h (y' i j)‖ := by
    obtain ⟨c, hc, hev⟩ := hnd (κ j) (π j) (hπ j) (hπe j)
    exact ⟨c, hc, hu.tendsto_atTop.eventually hev⟩
  have hsmall (l : Fin t) :
      Tendsto (fun i => normalizedHighImage h F w (y' i) (R' i) l) atTop (𝓝 0) := by
    have hterm (a : Fin r) (j : Fin t) := ((tendsto_highResidual_comp h hh n e E z y R (κ j)
      (hΦ (κ j)) ((hF a l j).comp (hπ j))).comp hu.tendsto_atTop).const_smul (w a)
    have hsum' := tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_finsetSum Finset.univ fun j _ => hterm a j
    have hn' : (n : ℝ) ^ 2 ≠ 0 := by positivity
    have hscaled : Tendsto (fun i => ((n : ℝ) ^ 2) • normalizedHighImage h F w (y' i) (R' i) l)
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, smul_zero, Finset.sum_const_zero, ← hfactor, y', R'] using hsum'
    have hdiv := hscaled.const_smul (((n : ℝ) ^ 2)⁻¹)
    rw [smul_zero] at hdiv
    exact hdiv.congr (fun i => inv_smul_smul₀ hn' (normalizedHighImage h F w (y' i) (R' i) l))
  have hlim := tendsto_sum_norm_normalizedHighImage h hh y' R' hbound' F hF w hsmall
  obtain ⟨c, hc, hlb⟩ := eventually_le_sum_norm_normalizedHighImage h hh Y' hYc' hYi' y' hy'
    R' (fun i j => hR (u i) (κ j)) hbound' (fun _ _ hj => (hsep _ _ (hκ hj)).comp hu.tendsto_atTop)
    (fun j => (hgrow (κ j)).comp hu.tendsto_atTop) hlower' F hF w hexcl
  -- Choose a single rational approximation first. Its height threshold can be arbitrary.
  have hdense : DenseRange (fun q : Fin r → ℚ => fun a => (q a : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq₁, hq₂⟩ := hdense.mem_nhds (hlb.and (hlim.eventually (gt_mem_nhds hc)).curry)
  obtain ⟨i, hle, hlt⟩ := ((hq₁ fun a => ⟨q a, rfl⟩).and hq₂).exists
  exact (not_lt_of_ge hle) hlt


/-- **The all-high sequence theorem for prefix data**, §2 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `02-sequences.tex`): `def:sequence-data` (lines 120–155),
`thm:sequence` (lines 162–178) and the enlargement in the proof of
`prop:sequence-implies-nondensity` (lines 300–335), with §4, `thm:all-high`
(`04-high.tex`, lines 193–433). Take every ambient `A_ℓ` to be `G`, the distinguished
subgroup `W l`, the parent `Y l`, the prefix point `∑ j ∈ Finset.Iic l, S.e j (x i)` and the
scale `S.R i l ^ 2`. The hypotheses give `eq:sequence-fibers` and, for endomorphisms,
`eq:sequence-nondegenerate`; other targets reduce to these by composing with a homomorphism
back, by Poincaré reducibility. The limit of the rational projectors is an idempotent real
endomorphism of complex Lie rank at most `d`, by continuity of minors. Inserting its image
into the distinguished factors gives a subspace of codimension greater than `∑ l, μ l`.
The complementary projector of the enlarged normalized points tends to zero, since the
copied slower coordinates vanish in the limit. This is `eq:forbidden-sequence`, which
`thm:all-high` excludes. This needs further decomposition. -/
theorem no_forbidden_prefix_sequence_allHigh (G : AbVar k) (x : ℕ → G.Point k)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G.Point k →+ V) (hh : IsHeightNorm h) (S : HighScales x h)
    (hprefix : ∀ (l : Fin S.s) (g : Fin S.s → G.Point k →+ G.Point k),
      (∀ j, j ≤ l → Represented (g j)) → (g l).comp (S.e l) ≠ 0 →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
          c ≤ ‖∑ j ∈ Finset.Iic l, (S.R i l : ℝ)⁻¹ • h (g j (S.e j (x i)))‖)
    (hslow : ∀ g : Fin S.s → Fin S.s → G.Point k →+ G.Point k,
      (∀ l j, j < l → Represented (g l j)) →
        Tendsto (fun i => ∑ l, ∑ j ∈ Finset.Iio l, (S.R i l : ℝ)⁻¹ • h (g l j (S.e j (x i))))
          atTop (𝓝 0))
    (W : Fin S.s → Subvariety G) (hW : ∀ l y, y ∈ (W l).points ↔ ∃ t, S.e l t = y)
    (Y : Fin S.s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (hxY : ∀ i l, image (∑ j ∈ Finset.Iic l, S.e j (x i)) ∈ Y l) (μ : Fin S.s → ℕ)
    (hfib : ∀ᶠ i in atTop, ∀ l,
      LocalDimLE (Y l ∩ (shift (∑ j ∈ Finset.Iic l, S.e j (x i))).left ⁻¹' (W l).carrier)
        (image (∑ j ∈ Finset.Iic l, S.e j (x i))) (μ l))
    (d : ℕ) (hd : ((d + ∑ l, μ l : ℕ) : WithBot ℕ∞) < G.dim)
    {m : ℕ} (E : Fin m → (G.Point k →+ G.Point k)) (hE : ∀ a, Represented (E a))
    (z : Fin m → ℝ) (hz : z ∈ closure (projectorCoefficients E d))
    (hl : Tendsto (fun n => S.normalized n (AddMonoidHom.id _) -
      ∑ a, z a • S.normalized n (E a)) atTop (𝓝 0)) : False := by
  have hsq (i : ℕ) (l : Fin S.s) : S.e l (S.e l (x i)) = S.m • S.e l (x i) := by
    simpa [AddMonoidHom.smul_apply] using DFunLike.congr_fun (S.square l) (x i)
  have hoff (i : ℕ) (l j : Fin S.s) (hj : j ≠ l) : S.e l (S.e j (x i)) = 0 := by
    simpa using DFunLike.congr_fun (S.disjoint l j (Ne.symm hj)) (x i)
  have hey (i : ℕ) (l : Fin S.s) :
      S.e l (∑ j ∈ Finset.Iic l, S.e j (x i)) = S.m • S.e l (x i) := by
    rw [map_sum, Finset.sum_eq_single l (fun j _ hj => hoff i l j hj)
      (fun hl => absurd (Finset.mem_Iic.mpr le_rfl) hl), hsq]
  have hslow1 (l : Fin S.s) : Tendsto (fun i =>
      ∑ j ∈ Finset.Iio l, (S.R i l : ℝ)⁻¹ • h (S.e j (x i))) atTop (𝓝 0) := by
    refine (hslow (fun l' _ => if l' = l then AddMonoidHom.id _ else 0)
      fun l' j _ => ?_).congr fun i => ?_
    · split_ifs
      exacts [Represented.id, Represented.zero]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro l' _ hl'
        simp [hl']
      · simp
  refine no_forbidden_sequence_allHigh G h hh S.e S.represented S.ne S.pos S.sum S.square
    S.disjoint W hW Y hYc hYi μ (fun i l => ∑ j ∈ Finset.Iic l, S.e j (x i)) hxY
    (fun i l => (S.R i l : ℝ)) (fun i l => Nat.one_le_cast.mpr (S.one i l)) hfib ?_ S.separated
    (fun l => tendsto_natCast_atTop_atTop.comp (S.grows l)) ?_ d hd E hE z hz ?_
  · obtain ⟨C, hC⟩ := S.bounded (AddMonoidHom.id _) Represented.id
    refine ⟨C + 1, Filter.eventually_all.mpr fun l => ?_⟩
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (hslow1 l)).eventually
      (gt_mem_nhds one_pos)] with i hi
    rw [← Finset.add_sum_Iio_eq_sum_Iic, map_add, smul_add, map_sum, Finset.smul_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ hi.le)
    simpa using hC i l
  · intro l g hg hne
    obtain ⟨c, hc, hev⟩ := hprefix l (fun _ => g) (fun _ _ => hg) hne
    refine ⟨c, hc, hev.mono fun i hi => ?_⟩
    rwa [map_sum, map_sum, Finset.smul_sum]
  · intro l
    obtain ⟨C, hC⟩ := hh.exists_norm_sum_smul_map_le hh (S.represented l)
    have hw : Tendsto (fun i => ∑ l', (S.R i l' : ℝ)⁻¹ • h (S.e l (S.e l' (x i))) -
        ∑ a, ∑ l', (z a * (S.R i l' : ℝ)⁻¹) • h (S.e l (E a (S.e l' (x i))))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun i => C * ‖S.normalized i (AddMonoidHom.id _) -
        ∑ a, z a • S.normalized i (E a)‖) (fun i => ?_) (by simpa using hl.norm.const_mul C)
      let c : Fin S.s ⊕ (Fin m × Fin S.s) → ℝ :=
        Sum.elim (fun l' => (S.R i l' : ℝ)⁻¹) fun q => -(z q.1 * (S.R i q.2 : ℝ)⁻¹)
      let p : Fin S.s ⊕ (Fin m × Fin S.s) → G.Point k :=
        Sum.elim (fun l' => S.e l' (x i)) fun q => E q.1 (S.e q.2 (x i))
      have h1 : ∑ j, c j • h (S.e l (p j)) =
          ∑ l', (S.R i l' : ℝ)⁻¹ • h (S.e l (S.e l' (x i))) -
            ∑ a, ∑ l', (z a * (S.R i l' : ℝ)⁻¹) • h (S.e l (E a (S.e l' (x i)))) := by
        simp only [c, p, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Fintype.sum_prod_type, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      have h2 : ∑ j, c j • h (p j) =
          S.normalized i (AddMonoidHom.id _) - ∑ a, z a • S.normalized i (E a) := by
        simp only [c, p, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Fintype.sum_prod_type, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg,
          HighScales.normalized, AddMonoidHom.id_apply, Finset.smul_sum, smul_smul]
      have := hC Finset.univ c p
      rwa [h1, h2] at this
    have key (i : ℕ) : ((S.m : ℝ) ^ 2) • ∑ j ∈ Finset.Iio l, (S.R i l : ℝ)⁻¹ • h (S.e j (x i)) +
        (S.m : ℝ) • (∑ l', (S.R i l' : ℝ)⁻¹ • h (S.e l (S.e l' (x i))) -
          ∑ a, ∑ l', (z a * (S.R i l' : ℝ)⁻¹) • h (S.e l (E a (S.e l' (x i))))) =
        ((S.m : ℝ) ^ 2 * (S.R i l : ℝ)⁻¹) • h (∑ j ∈ Finset.Iic l, S.e j (x i)) -
          ∑ a, ∑ l', (z a * (S.R i l' : ℝ)⁻¹) •
            h (S.e l (E a (S.e l' (∑ j ∈ Finset.Iic l', S.e j (x i))))) := by
      have hdiag : ∑ l', (S.R i l' : ℝ)⁻¹ • h (S.e l (S.e l' (x i))) =
          (S.m : ℝ) • ((S.R i l : ℝ)⁻¹ • h (S.e l (x i))) := by
        rw [Finset.sum_eq_single l (fun j _ hj => by rw [hoff i l j hj, map_zero, smul_zero])
          (by simp), hsq, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_comm]
      have hsplit : h (∑ j ∈ Finset.Iic l, S.e j (x i)) =
          h (S.e l (x i)) + ∑ j ∈ Finset.Iio l, h (S.e j (x i)) := by
        rw [← Finset.add_sum_Iio_eq_sum_Iic, map_add, map_sum]
      have hcopy : ∑ a, ∑ l', (z a * (S.R i l' : ℝ)⁻¹) •
            h (S.e l (E a (S.e l' (∑ j ∈ Finset.Iic l', S.e j (x i))))) =
          (S.m : ℝ) • ∑ a, ∑ l', (z a * (S.R i l' : ℝ)⁻¹) • h (S.e l (E a (S.e l' (x i)))) := by
        simp only [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [hey, map_nsmul, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_comm]
      rw [hdiag, hsplit, hcopy, ← Finset.smul_sum]
      module
    have := ((hslow1 l).const_smul ((S.m : ℝ) ^ 2)).add (hw.const_smul (S.m : ℝ))
    rw [smul_zero, smul_zero, add_zero] at this
    refine this.congr fun i => ?_
    exact key i

end AllHigh

end SectionConjecture.Phase2
