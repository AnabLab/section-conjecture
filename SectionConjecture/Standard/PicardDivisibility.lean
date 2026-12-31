import OAI.AlgebraicGeometry.FunctionFieldBSD.Assembly.TateSurface
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Kummer
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Coord
import OAI.NumberTheory.Transcendence.Deep.PBC.Constant
import OAI.NumberTheory.Transcendence.Geo.Affine.Excision
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES

/-!
# Roots of line bundles over a strictly henselian base

For the construction on a circuit in §4, `lem:stable-edge-root`, of
*The p-adic section conjecture* (6 October 2026). The Kummer class in
degree two detects divisibility in the Picard group. Proper base change
detects this class on the closed fibre. Excision then reduces its vanishing
to the component degrees when the components are smooth projective curves
meeting in finite sets.
-/

namespace SectionConjecture.Standard.PicardDivisibility

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD

variable {R κ : Type} [CommRing R] [StrictHenselian R] [Field κ]
  {X X₀ : Scheme.{0}}

/-- For a proper scheme over a strictly henselian local ring, divisibility by a
unit integer can be tested on the geometric closed fibre. -/
theorem exists_nsmul_of_closedFiber [IsSepClosed κ] (ρ : R →+* κ) [IsLocalHom ρ]
    (f : X ⟶ Spec (.of R)) [IsProper f] {i : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of κ)}
    (h : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom ρ))) {n : ℕ} [NeZero n]
    (hn : IsUnit (n : R)) (L : X.Pic) (hL : ∃ b, n • b = i.picMap L) :
    ∃ b, n • b = L := by
  have : EtProperBaseChange.{0} := .functionBSD
  have hq := EtProperBaseChange.qiso (A := ZMod n) h (isStrictCenter_closedPoint R)
    (isStrictCenter_closedPoint κ) (IsLocalRing.comap_closedPoint ρ) isOfFinAddOrder_of_finite 2
  obtain ⟨z⟩ := KummerRoot.nonempty_of_strict hn
  let w := z.sp.pull f
  have hw := Mu.Good.of_root w
  have he : Mu.pull n 2 i (Mu.c1 hw L) = 0 := by
    rw [Mu.pull_c1, Mu.c1_zero_iff]
    exact hL
  apply (Mu.c1_zero_iff hw L).mp
  obtain ⟨a, ha⟩ := (Mu.exp w 2).surjective (Mu.c1 hw L)
  rw [← ha, Mu.pull_exp, map_eq_zero_iff _ (Mu.exp (w.pull i) 2).injective] at he
  have ha0 : a = 0 := hq.injective (he.trans (map_zero _).symm)
  rw [← ha, ha0, map_zero]

/-- The degree modulo ℓ detects divisibility of a line bundle by ℓ on a
smooth connected projective curve over an algebraically closed field. -/
theorem exists_nsmul_iff_dvd_degree [IsAlgClosed κ] (s : X ⟶ Spec (.of κ))
    [Smooth s] [IsProjective s] [ConnectedSpace X] (hd : Order.krullDim X = 1)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : κ) ≠ 0) (L : X.Pic) :
    (∃ b, ℓ • b = L) ↔ (ℓ : ℤ) ∣ L.degree s := by
  have : Mu.Curves := .functionBSD
  obtain ⟨-, e, he⟩ := Mu.Curves.prime s hd hℓ
  rw [← Mu.c1_zero_iff (.of_field s hℓ), ← map_eq_zero_iff e e.injective, he,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

open Et

private theorem finite_cohom [IsSepClosed κ] (f : X ⟶ Spec (.of κ))
    [IsProper f] [Finite X] (n : ℕ) {j : ℤ} (hj : j ≠ 0) :
    Subsingleton (cohom (ZMod n) X j) := by
  have : LocallyQuasiFinite f := .of_finite_preimage_singleton _ (fun _ ↦ Set.toFinite _)
  have : IsFinite f := .of_locallyQuasiFinite _
  have := IsTuft.of_integral f (isStrictCenter_field default)
  exact cohom_tuft _ hj

/-- In degree two, restriction to two closed pieces is jointly injective when their
intersection is finite. The preceding term in the excision sequence vanishes. -/
private theorem zero_of_closed_cover [IsSepClosed κ] (s : X ⟶ Spec (.of κ))
    [IsProper s] {Y Z : Scheme.{0}} (i : Z ⟶ X) (f : Y ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion f]
    (h : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range f)
    (hf : (Set.range i ∩ Set.range f).Finite) {n : ℕ} [NeZero n]
    (a : cohom (ZMod n) X 2) (hi : pullH _ i 2 a = 0) (hj : pullH _ f 2 a = 0) :
    a = 0 := by
  have : EtExcision.{0} := .functionBSD
  have m := EtExcision.isCart (A := ZMod n) (IsPullback.of_hasPullback i f)
    (.inl (IsProperExcision.of_closed_cover i f h)) isAddTorsion_of_finite
  have hr : (Set.range (pullback.fst i f ≫ i)).Finite := by
    rw [Scheme.Pullback.range_fst_comp]
    exact hf
  have := (Set.finite_range_iff (pullback.fst i f ≫ i).isClosedEmbedding.injective).mp hr
  obtain ⟨t, e⟩ := (m.left_exact (show (1 : ℤ) + 1 = 2 from rfl) a).mp ⟨hi, hj⟩
  have ht : t = 0 := (finite_cohom (pullback.fst i f ≫ i ≫ s) n one_ne_zero).elim _ _
  rw [ht, map_zero] at e
  exact e.symm

/-- A degree-two class on a proper scheme vanishes if it does on each member of
a finite closed cover with pairwise finite intersections. We use pullbacks to the
partial unions so no reducedness assumption is needed on the scheme or the overlaps. -/
theorem zero_of_components [IsSepClosed κ] (s : X ⟶ Spec (.of κ)) [IsProper s]
    {ι : Type} [Finite ι] {C : ι → Scheme.{0}} (c : ∀ i, C i ⟶ X)
    [∀ i, IsClosedImmersion (c i)] (hc : ∀ x, ∃ i, x ∈ Set.range (c i))
    (hf : ∀ i j, i ≠ j → (Set.range (c i) ∩ Set.range (c j)).Finite)
    {n : ℕ} [NeZero n] (a : cohom (ZMod n) X 2)
    (ha : ∀ i, pullH _ (c i) 2 a = 0) : a = 0 := by
  classical
  let := Fintype.ofFinite ι
  suffices h : ∀ t : Finset ι, ∀ {Y : Scheme.{0}} (g : Y ⟶ X) [IsClosedImmersion g],
      (∀ y, ∃ i ∈ t, g y ∈ Set.range (c i)) → pullH _ g 2 a = 0 by
    simpa only [pullH_id, LinearMap.id_apply] using h Finset.univ (𝟙 X) fun x ↦ by
      obtain ⟨i, hi⟩ := hc x
      exact ⟨i, Finset.mem_univ _, hi⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro Y g _ h
    have : IsEmpty Y := ⟨fun y ↦ by obtain ⟨i, hi, -⟩ := h y; exact Finset.notMem_empty i hi⟩
    exact (finite_cohom (g ≫ s) n (by decide : (2 : ℤ) ≠ 0)).elim _ _
  | @insert i t hit ih =>
    intro Y g _ h
    let P : SchPair := ⟨Y, ⋃ j ∈ t, g ⁻¹' Set.range (c j), isClosed_biUnion_finset
      fun j _ ↦ (c j).isClosedEmbedding.isClosed_range.preimage g.continuous⟩
    have hb (y : Y) : y ∈ Set.range P.inc ↔ ∃ j ∈ t, g y ∈ Set.range (c j) := by
      rw [P.range_inc]
      simp only [P, Set.mem_iUnion, Set.mem_preimage, exists_prop]
    apply zero_of_closed_cover (g ≫ s) (pullback.fst g (c i)) P.inc
    · intro y
      rw [Scheme.Pullback.range_fst, hb]
      obtain ⟨j, hj, e⟩ := h y
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact .inl e
      · exact .inr ⟨j, hj, e⟩
    · have hfin := t.finite_toSet.biUnion (fun j hj ↦ hf i j (by rintro rfl; exact hit hj))
      apply (hfin.preimage g.isClosedEmbedding.injective.injOn).subset
      rw [Scheme.Pullback.range_fst]
      rintro y ⟨hy, hy'⟩
      obtain ⟨j, hj, e⟩ := (hb y).mp hy'
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hy, e⟩⟩
    · rw [← LinearMap.comp_apply, ← pullH_comp, pullback.condition, pullH_comp,
        LinearMap.comp_apply, ha, map_zero]
    · rw [← LinearMap.comp_apply, ← pullH_comp]
      exact ih (P.inc ≫ g) fun y ↦ (hb _).mp (Set.mem_range_self y)

/-- On a proper scheme over an algebraically closed field, a prime-to-characteristic
root exists when the degrees on a closed cover by smooth projective curves are
divisible by ℓ and distinct curves meet in finite sets. -/
theorem exists_nsmul_of_dvd_component_degrees [IsAlgClosed κ]
    (s : X ⟶ Spec (.of κ)) [IsProper s]
    {ι : Type} [Finite ι] {C : ι → Scheme.{0}} (c : ∀ i, C i ⟶ X)
    [∀ i, IsClosedImmersion (c i)] (hc : ∀ x, ∃ i, x ∈ Set.range (c i))
    (hf : ∀ i j, i ≠ j → (Set.range (c i) ∩ Set.range (c j)).Finite)
    [∀ i, Smooth (c i ≫ s)] [∀ i, IsProjective (c i ≫ s)]
    [∀ i, ConnectedSpace (C i)] (hd : ∀ i, Order.krullDim (C i) = 1)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : κ) ≠ 0) (L : X.Pic)
    (hL : ∀ i, (ℓ : ℤ) ∣ ((c i).picMap L).degree (c i ≫ s)) :
    ∃ b, ℓ • b = L := by
  obtain ⟨z⟩ := KummerRoot.nonempty_of_strict (isUnit_iff_ne_zero.mpr hℓ)
  let w := z.sp.pull s
  have hw := Mu.Good.of_root w
  apply (Mu.c1_zero_iff hw L).mp
  obtain ⟨a, ha⟩ := (Mu.exp w 2).surjective (Mu.c1 hw L)
  suffices a = 0 by rw [← ha, this, map_zero]
  apply zero_of_components s c hc hf
  intro i
  apply (Mu.exp (w.pull (c i)) 2).injective
  rw [map_zero, ← Mu.pull_exp, ha, Mu.pull_c1, Mu.c1_zero_iff]
  exact (exists_nsmul_iff_dvd_degree _ (hd i) hℓ _).mpr (hL i)

end SectionConjecture.Standard.PicardDivisibility
