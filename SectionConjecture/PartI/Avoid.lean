import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Group-theoretic cores of draft Lemma 8.1 (`lem:avoid`)

The proof of draft Lemma 8.1 (`manuscript/cutjoint.tex`) uses three purely
group-theoretic facts. We isolate and prove them here.

1. *Sah's argument.* "This image contains a central scalar `a ≠ 1` … For a cocycle `z`,
   `(a−1)z(g)=(g−1)z(a)`, so rational first cohomology on this image is zero."
   See `sah_identity`, `exists_coboundary_of_central_scalar` and
   `subsingleton_H1_of_central_scalar`.
2. *Avoiding finitely many kernels.* "The kernels of the finitely many nonzero homomorphisms
   on `H` have Haar measure zero, since their images are infinite. Choose an element outside
   all of them." We replace the Haar-measure argument by B. H. Neumann's lemma: a group is not
   a finite union of cosets of subgroups of infinite index. See
   `exists_forall_notMem_of_not_finiteIndex` and `exists_forall_ne_one_of_infinite_range`.
3. *Nonzero implies infinite image.* A nonzero homomorphism into a torsion-free additive
   group (for instance a `ℚ_ℓ`-vector space) has infinite image. See
   `infinite_range_of_ne_one` and `infinite_range_of_ne_one_of_module`.

The combination of 2 and 3 used in the draft is
`exists_forall_ne_zero_of_ne_one`.
-/

open scoped Pointwise

universe u

namespace SectionConjecture.PartI

/-! ### 1. A central scalar kills `H¹` (Sah's argument) -/

section Sah

variable {k G V : Type*} [Group G] [AddCommGroup V]

/-- **Sah's identity** (draft Lemma 8.1, `lem:avoid`, the sentence
"For a cocycle `z`, `(a−1)z(g)=(g−1)z(a)`").

If `z` is a 1-cocycle for a representation `ρ` and `a` is central with `ρ a = c • id`, then
`(c - 1) • z g = ρ g (z a) - z a` for every `g`. -/
theorem sah_identity [CommRing k] [Module k V] (ρ : Representation k G V) (z : G → V)
    (hz : ∀ g h, z (g * h) = z g + ρ g (z h)) {a : G} (ha : ∀ g, g * a = a * g) {c : k}
    (hρa : ρ a = c • LinearMap.id) (g : G) :
    (c - 1) • z g = ρ g (z a) - z a := by
  have h1 := hz g a
  have h2 := hz a g
  rw [ha g, h2, hρa] at h1
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at h1
  -- `h1 : z a + c • z g = z g + ρ g (z a)`
  rw [sub_smul, one_smul, sub_eq_sub_iff_add_eq_add, add_comm, h1, add_comm]

/-- **A central scalar kills `H¹`** (draft Lemma 8.1, `lem:avoid`: "This image contains a
central scalar `a ≠ 1` … so rational first cohomology on this image is zero").

Over a field, if a central element `a` acts by a scalar `c ≠ 1`, then every 1-cocycle is a
coboundary: `z g = ρ g v - v` with `v = (c - 1)⁻¹ • z a`. No topology or continuity is needed;
the coboundary is given explicitly. -/
theorem exists_coboundary_of_central_scalar [Field k] [Module k V] (ρ : Representation k G V)
    (z : G → V) (hz : ∀ g h, z (g * h) = z g + ρ g (z h)) {a : G} (ha : ∀ g, g * a = a * g)
    {c : k} (hρa : ρ a = c • LinearMap.id) (hc : c ≠ 1) :
    ∃ v : V, ∀ g, z g = ρ g v - v := by
  have hc' : c - 1 ≠ 0 := sub_ne_zero.mpr hc
  refine ⟨(c - 1)⁻¹ • z a, fun g => ?_⟩
  rw [map_smul, ← smul_sub, ← sah_identity ρ z hz ha hρa g, smul_smul, inv_mul_cancel₀ hc',
    one_smul]

/-- The same statement for Mathlib's `groupCohomology.H1`: if a central element of `G` acts on
`A : Rep k G` by a scalar `c ≠ 1`, then `H¹(G, A) = 0`
(draft Lemma 8.1, `lem:avoid`: "rational first cohomology on this image is zero"). -/
theorem subsingleton_H1_of_central_scalar {k G : Type u} [Field k] [Group G] (A : Rep k G)
    {a : G} (ha : ∀ g, g * a = a * g) {c : k} (hρa : A.ρ a = c • LinearMap.id) (hc : c ≠ 1) :
    Subsingleton (groupCohomology.H1 A) := by
  suffices h0 : ∀ x : groupCohomology.H1 A, x = 0 from ⟨fun x y => by rw [h0 x, h0 y]⟩
  intro x
  induction x using groupCohomology.H1_induction_on with
  | h z =>
    rw [groupCohomology.H1π_eq_zero_iff]
    obtain ⟨v, hv⟩ := exists_coboundary_of_central_scalar A.ρ z
      (fun g h => by rw [(groupCohomology.mem_cocycles₁_iff z).1 z.2 g h, add_comm]) ha hρa hc
    exact ⟨v, funext fun g => by simp [hv]⟩

end Sah

/-! ### 2. Avoiding finitely many kernels (B. H. Neumann's lemma) -/

section Avoid

variable {H : Type*} [Group H] {ι : Type*} [Finite ι]

/-- **Avoiding finitely many subgroups of infinite index** (B. H. Neumann's lemma,
`Subgroup.exists_finiteIndex_of_leftCoset_cover`).

A group is not the union of finitely many subgroups of infinite index. -/
theorem exists_forall_notMem_of_not_finiteIndex (K : ι → Subgroup H)
    (hK : ∀ i, ¬ (K i).FiniteIndex) : ∃ h : H, ∀ i, h ∉ K i := by
  classical
  have := Fintype.ofFinite ι
  by_contra hcon
  push Not at hcon
  have hcov : ⋃ i ∈ (Finset.univ : Finset ι), (1 : H) • (K i : Set H) = Set.univ := by
    refine Set.eq_univ_of_forall fun h => ?_
    obtain ⟨i, hi⟩ := hcon h
    exact Set.mem_biUnion (Finset.mem_univ i) (by simpa using hi)
  obtain ⟨i, -, hi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcov
  exact hK i hi

/-- **Avoiding finitely many kernels** (draft Lemma 8.1, `lem:avoid`: "The kernels of the
finitely many nonzero homomorphisms on `H` have Haar measure zero, since their images are
infinite. Choose an element outside all of them.").

If finitely many homomorphisms `φ i : H →* M i` all have infinite range, some `h : H` lies
outside all their kernels.

This replaces the draft's Haar-measure step by B. H. Neumann's lemma: the kernel of `φ i` has
index `#(range (φ i)) = ∞`, and a group is not a finite union of subgroups of infinite index.
No topology, continuity or measure is needed, and the conclusion is exactly the element the
draft chooses. (For comparison, the draft's measure-zero claim also follows from infinite
index: in a profinite group a closed subgroup of positive Haar measure has finitely many
disjoint cosets, hence finite index.) -/
theorem exists_forall_ne_one_of_infinite_range {M : ι → Type*} [∀ i, Group (M i)]
    (φ : ∀ i, H →* M i) (hφ : ∀ i, (Set.range (φ i)).Infinite) :
    ∃ h : H, ∀ i, φ i h ≠ 1 := by
  obtain ⟨h, hh⟩ := exists_forall_notMem_of_not_finiteIndex (fun i => (φ i).ker) fun i hi => by
    have : Infinite (φ i).range := by
      rw [← SetLike.coe_sort_coe, MonoidHom.coe_range]
      exact (hφ i).to_subtype
    exact hi.index_ne_zero (by rw [Subgroup.index_ker, Nat.card_eq_zero_of_infinite])
  exact ⟨h, fun i => hh i⟩

end Avoid

/-! ### 3. Nonzero homomorphisms to torsion-free groups have infinite image -/

section Infinite

variable {H : Type*} [Group H]

/-- **Nonzero implies infinite image** (draft Lemma 8.1, `lem:avoid`: "since their images are
infinite").

A nontrivial homomorphism from a group into a torsion-free additive group `V` (written
multiplicatively as `Multiplicative V`) has infinite range: a finite range would be a finite
subgroup of `V`, hence torsion, hence trivial. -/
theorem infinite_range_of_ne_one {V : Type*} [AddGroup V] [IsAddTorsionFree V]
    (φ : H →* Multiplicative V) (hφ : φ ≠ 1) : (Set.range φ).Infinite := by
  refine fun hfin => hφ (MonoidHom.ext fun h => ?_)
  have : Finite φ.range := by
    rw [← SetLike.coe_sort_coe, MonoidHom.coe_range]
    exact hfin.to_subtype
  have hord : IsOfFinOrder (⟨φ h, h, rfl⟩ : φ.range) := isOfFinOrder_of_finite _
  exact (φ.range.subtype.isOfFinOrder hord).eq_one'

/-- **Nonzero implies infinite image, for vector spaces** (draft Lemma 8.1, `lem:avoid`:
"since their images are infinite"). The special case of `infinite_range_of_ne_one` for a vector
space over a division ring of characteristic zero, such as a `ℚ_ℓ`-vector space (`K = ℚ_[ℓ]`)
or any `ℚ`-vector space (`K = ℚ`). -/
theorem infinite_range_of_ne_one_of_module (K : Type*) [DivisionRing K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] (φ : H →* Multiplicative V) (hφ : φ ≠ 1) :
    (Set.range φ).Infinite :=
  haveI := IsAddTorsionFree.of_isTorsionFree K V
  infinite_range_of_ne_one φ hφ

/-- **The draft's use of item 2** (draft Lemma 8.1, `lem:avoid`: "The kernels of the finitely
many nonzero homomorphisms on `H` … Choose an element outside all of them").

Given finitely many nonzero homomorphisms `φ i` from a group `H` to torsion-free additive
groups `V i` (for instance `ℚ_ℓ`-vector spaces, possibly for different `ℓ`; the instance is
`IsAddTorsionFree.of_isTorsionFree ℚ_[ℓ] (V i)`), there is `h : H` with `φ i h ≠ 0` for all `i`. This combines `infinite_range_of_ne_one` with
`exists_forall_ne_one_of_infinite_range`, replacing the draft's Haar-measure argument. -/
theorem exists_forall_ne_zero_of_ne_one {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddGroup (V i)] [∀ i, IsAddTorsionFree (V i)] (φ : ∀ i, H →* Multiplicative (V i))
    (hφ : ∀ i, φ i ≠ 1) : ∃ h : H, ∀ i, (φ i h).toAdd ≠ 0 :=
  exists_forall_ne_one_of_infinite_range φ fun i => infinite_range_of_ne_one (φ i) (hφ i)

end Infinite

end SectionConjecture.PartI
