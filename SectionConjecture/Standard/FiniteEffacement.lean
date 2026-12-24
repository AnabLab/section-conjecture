import SectionConjecture.Standard.RealTate
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.RepresentationTheory.Homological.ContCohomology.ClosedSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.AllDegrees
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.FiniteIndex
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Finite effacement with prescribed involutions

For dimension shifting in the proof of §5's cohomological dimension bound,
use a finite coinduced module. A free involution on the coset space exchanges
pairs of coordinates, so both Tate groups vanish on that module.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

private theorem exists_involution_representatives {Q : Type} [Finite Q] (t : Q → Q)
    (ht : Function.Involutive t) (hfree : ∀ q, t q ≠ q) :
    ∃ s : Q → Prop, ∀ q, s (t q) ↔ ¬s q := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  refine ⟨fun q ↦ e q < e (t q), fun q ↦ ?_⟩
  change e (t q) < e (t (t q)) ↔ ¬e q < e (t q)
  rw [ht q, not_lt]
  exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (fun he ↦ hfree q (e.injective he))⟩

private theorem norm_and_difference_of_free_involution {Q M B : Type} [Finite Q]
    [AddCommGroup M] [AddCommGroup B] (e : B ≃+ (Q → M)) (C : B → B) (t : Q → Q)
    (ht : Function.Involutive t) (hfree : ∀ q, t q ≠ q)
    (he : ∀ y q, e (C y) q = e y (t q)) :
    (∀ y : B, C y = y → ∃ z, C z + z = y) ∧
    (∀ y : B, C y + y = 0 → ∃ z, C z - z = y) := by
  classical
  obtain ⟨s, hs⟩ := exists_involution_representatives t ht hfree
  constructor
  · intro y hy
    refine ⟨e.symm (fun q ↦ if s q then e y q else 0), e.injective (funext fun q ↦ ?_)⟩
    have hyq := congrFun (congrArg e hy) q
    rw [he] at hyq
    simp only [_root_.map_add, Pi.add_apply, he, AddEquiv.apply_symm_apply]
    by_cases h : s q
    · have h' : ¬s (t q) := fun hy ↦ (hs q).mp hy h
      simp [h, h']
    · have h' := (hs q).mpr h
      simp [h, h', hyq]
  · intro y hy
    refine ⟨e.symm (fun q ↦ if s q then -(e y q) else 0), e.injective (funext fun q ↦ ?_)⟩
    have hyq : e y (t q) + e y q = 0 := by
      simpa only [_root_.map_add, Pi.add_apply, he, _root_.map_zero, Pi.zero_apply] using
        congrFun (congrArg e hy) q
    have hyq' : e y (t q) = -(e y q) := eq_neg_of_add_eq_zero_left hyq
    simp only [map_sub, Pi.sub_apply, he, AddEquiv.apply_symm_apply]
    by_cases h : s q
    · have h' : ¬s (t q) := fun hy ↦ (hs q).mp hy h
      simp [h, h']
    · have h' := (hs q).mpr h
      simp [h, h', hyq']

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M]

/-- A positive-degree class of a finite discrete module dies after finite coinduction from a
sufficiently small open normal subgroup. The subgroup can be chosen so that the norms and
differences of the specified involutions have the exact images used in Tate cohomology. -/
theorem exists_coindShortExact_effaces {ι : Type} [Finite ι] (S : Set ℕ)
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (c : ι → G)
    (hc : ∀ i, c i ^ 2 = 1) (hc' : 2 ∈ S → ∀ i, c i ≠ 1)
    (n : ℕ) (x : continuousCohomology (n + 1) (ofDiscreteModule ℤ G M)) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ U.Normal ∧ Finite (DiscreteCoind G U M) ∧
      (∀ q : ℕ, q.Prime → q ∣ Nat.card (DiscreteCoind G U M) → q ∈ S) ∧
      (let E := coindShortExact G U M
       (coeffMap (ofDiscreteModuleMap E.incl.toIntLinearMap E.incl_equivariant)
         (n + 1)).hom x = 0) ∧
      (∀ i (y : DiscreteCoind G U M), c i • y = y → ∃ z, c i • z + z = y) ∧
      (∀ i (y : DiscreteCoind G U M), c i • y + y = 0 → ∃ z, c i • z - z = y) := by
  classical
  let A := ofDiscreteModule ℤ G M
  obtain ⟨V, hV⟩ := exists_openSubgroup_res_eq_zero (ofDiscreteModule_isSmoothDiscrete ℤ G M) x
  let E : Set G := if 2 ∈ S then Set.range c else ∅
  have hE : E.Finite := by
    by_cases h : 2 ∈ S
    · simpa only [E, h, ite_true] using Set.finite_range c
    · simp [E, h]
  have h1E : (1 : G) ∉ E := by
    by_cases h : 2 ∈ S
    · simpa only [E, h, ite_true, Set.mem_range, not_exists] using hc' h
    · simp [E, h]
  obtain ⟨U₀, hU₀⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (V.isOpen.sdiff hE.isClosed) ⟨V.one_mem, h1E⟩
  obtain ⟨U₁, hU₁⟩ := TauCeti.exists_openNormalSubgroup_smul_eq_self_range (G := G) (id : M → M)
  let U := (U₀ ⊓ U₁ : OpenNormalSubgroup G).toSubgroup
  have hU : IsOpen (U : Set G) := (U₀ ⊓ U₁).toOpenSubgroup.isOpen
  have hUV : U ≤ V.toSubgroup := fun _ h ↦ (hU₀ h.1).1
  let : U.Normal := by
    dsimp [U]
    infer_instance
  have htriv (u : U) (m : M) : u • m = m := hU₁ u.val u.prop.2 m
  have hUavoid (h₂ : 2 ∈ S) (i : ι) : c i ∉ U := by
    intro hi
    exact (hU₀ hi.1).2 (by simp [E, h₂])
  let : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hU
  let : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let B := DiscreteCoind G U M
  have hcard : Nat.card B = Nat.card M ^ U.index := DiscreteCoind.natCard_of_isOpen hU htriv
  have hBS (q : ℕ) (hq : q.Prime) (hd : q ∣ Nat.card B) : q ∈ S := by
    rw [hcard] at hd
    exact hS q hq (hq.dvd_of_dvd_pow hd)
  have hr : (res U A (n + 1)).hom x = 0 := by
    have h := ConcreteCategory.congr_hom (res_comp_resLE hUV A (n + 1)) x
    simp only [ConcreteCategory.comp_apply] at h
    rw [← h, hV, _root_.map_zero]
  have hzero :
      let E := coindShortExact G U M
      (coeffMap (ofDiscreteModuleMap E.incl.toIntLinearMap E.incl_equivariant)
        (n + 1)).hom x = 0 := by
    have h := ConcreteCategory.congr_hom (res_comp_shapiroIso_inv U
      (U.isClosed_of_isOpen hU) M (n + 1)) x
    change (shapiroIso U (U.isClosed_of_isOpen hU) M (n + 1)).inv.hom
      ((res U A (n + 1)).hom x) = _ at h
    rw [hr] at h
    exact h.symm.trans (_root_.map_zero (shapiroIso U (U.isClosed_of_isOpen hU) M (n + 1)).inv.hom)
  have hnorm (i : ι) :
      (∀ y : B, c i • y = y → ∃ z, c i • z + z = y) ∧
      (∀ y : B, c i • y + y = 0 → ∃ z, c i • z - z = y) := by
    by_cases h₂ : 2 ∈ S
    · let e := DiscreteCoind.quotientPiAddEquiv G U M hU htriv
      have hinv : (c i)⁻¹ = c i := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hc i)
      have ht : Function.Involutive (fun q : G ⧸ U ↦ c i • q) := by
        intro q
        change c i • (c i • q) = q
        rw [← mul_smul, ← pow_two, hc i, one_smul]
      have hfree (q : G ⧸ U) : c i • q ≠ q := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        intro hq
        have hprod : QuotientGroup.mk' U (c i) * QuotientGroup.mk' U g =
            1 * QuotientGroup.mk' U g := by
          rw [one_mul, ← map_mul]
          exact hq
        exact hUavoid h₂ i ((QuotientGroup.eq_one_iff (c i)).mp (mul_right_cancel hprod))
      exact norm_and_difference_of_free_involution e (c i • ·) (c i • ·) ht hfree
        (fun y q ↦ by rw [DiscreteCoind.quotientPiAddEquiv_smul_apply, hinv])
    · have hodd : Odd (Nat.card M) := Nat.not_even_iff_odd.mp
        (fun h ↦ h₂ (hS 2 Nat.prime_two (even_iff_two_dvd.mp h)))
      have ht : TateVanishing c (DiscreteCoind G U M) :=
        tateVanishing_of_odd c (hcard ▸ hodd.pow)
      exact ⟨ht.1 i, ht.2 i⟩
  exact ⟨U, hU, inferInstance, inferInstance, hBS, hzero,
    fun i ↦ (hnorm i).1, fun i ↦ (hnorm i).2⟩

end SectionConjecture.Standard
