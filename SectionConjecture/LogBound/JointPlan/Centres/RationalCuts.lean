import SectionConjecture.LogBound.JointPlan.Centres.CutIndices

/-!
# The two indices from strictness over the rationals

For #2720 and #3672, doubt 5. First work in the original lattices.
At a cut, the image on the quotient side is saturated inside the fixed
quotient lattice. On the read side, the target lattice is prescribed.
Strictness identifies it with the analogous saturation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice

variable {M V : Type} [AddCommGroup M] [AddCommGroup V] [Module ℚ V]

/-- The lattice points in the rational span of the image. -/
def rationalCut (b : M →ₗ[ℤ] V) (F : Submodule ℤ M) : Submodule ℤ M :=
  ((Submodule.span ℚ (b '' (F : Set M))).restrictScalars ℤ).comap b

theorem le_rationalCut (b : M →ₗ[ℤ] V) (F : Submodule ℤ M) : F ≤ rationalCut b F :=
  fun _ hx => Submodule.subset_span (Set.mem_image_of_mem b hx)

theorem pure_rationalCut (b : M →ₗ[ℤ] V) (F : Submodule ℤ M) :
    Module.IsTorsionFree ℤ (M ⧸ rationalCut b F) := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro r x
  refine Submodule.Quotient.induction_on _ x fun y h => ?_
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  let T := Submodule.span ℚ (b '' (F : Set M))
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change b y ∈ T
  apply (T.smul_mem_iff (show (r : ℚ) ≠ 0 by exact_mod_cast hr)).mp
  rw [Int.cast_smul_eq_zsmul, ← map_smul]
  change r • y ∈ rationalCut b F
  exact (Submodule.Quotient.mk_eq_zero _).mp h

open scoped nonZeroDivisors in
theorem multiple_in_cut (b : M →ₗ[ℤ] V) (hb : Function.Injective b)
    (F : Submodule ℤ M) {y : M} (hy : y ∈ rationalCut b F) :
    ∃ n : ℕ, 0 < n ∧ (n : ℤ) • y ∈ F := by
  change b y ∈ Submodule.span ℚ (b '' (F : Set M)) at hy
  obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span ℤ⁰ ℚ _ _ hy
  have hm : (t : ℤ) • b y ∈ F.map b :=
    (Submodule.span_le.mpr (by rw [Submodule.map_coe]) :
      Submodule.span ℤ (b '' (F : Set M)) ≤ F.map b) ht
  obtain ⟨z, hz, he⟩ := hm
  have hy' : (t : ℤ) • y ∈ F := (hb (he.trans (map_smul b (t : ℤ) y).symm)) ▸ hz
  refine ⟨(t : ℤ).natAbs, Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero t.property), ?_⟩
  rw [Int.natCast_natAbs]
  rcases abs_choice (t : ℤ) with h | h
  · rwa [h]
  · rw [h, neg_smul]
    exact F.neg_mem hy'


private theorem index_bound [Module.Finite ℤ M] (b : M →ₗ[ℤ] V)
    (hb : Function.Injective b) (F : ℝ → Submodule ℤ M) (hF : (Set.range F).Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ t,
      (rationalCut b (F t)).map ((n : ℤ) • LinearMap.id) ≤ F t := by
  apply clear_cuts (fun t => rationalCut b (F t)) F
  · exact (hF.image fun L => (rationalCut b L, L)).subset
      fun _ ⟨t, ht⟩ => ⟨F t, ⟨t, rfl⟩, ht⟩
  · exact fun t _ h => multiple_in_cut b hb _ h

/-- Strictness on the prescribed read side is the only rational image
identity needed here. On the other side take the lattice points of the
quotient filtration. Neither integer depends on the threshold. -/
theorem model_bounds {Q Z Q' Z' : Type}
    [AddCommGroup Q] [AddCommGroup Z] [Module.Finite ℤ Q] [Module.Finite ℤ Z]
    [AddCommGroup Q'] [AddCommGroup Z'] [Module ℚ Q'] [Module ℚ Z']
    (p : M →ₗ[ℤ] Q) (f : p.ker →ₗ[ℤ] Z)
    (j : Q →ₗ[ℤ] Q') (hj : Function.Injective j)
    (k : Z →ₗ[ℤ] Z') (hk : Function.Injective k)
    (W : ℝ → Submodule ℤ M) (hW : (Set.range W).Finite)
    (C : ℝ → Submodule ℤ Z)
    (strict : ∀ t, C t = rationalCut k (((W t).comap p.ker.subtype).map f)) :
    let D := fun t => rationalCut j ((W t).map p)
    (∀ t, Module.IsTorsionFree ℤ (Z ⧸ C t)) ∧
    (∀ t, Module.IsTorsionFree ℤ (Q ⧸ D t)) ∧
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      (∀ t, (C t).map ((m : ℤ) • LinearMap.id) ≤ ((W t).comap p.ker.subtype).map f ∧
        ((W t).comap p.ker.subtype).map f ≤ C t) ∧
      (∀ t, (D t).map ((n : ℤ) • LinearMap.id) ≤ (W t).map p ∧ (W t).map p ≤ D t) := by
  let A := fun t => ((W t).comap p.ker.subtype).map f
  let B := fun t => (W t).map p
  have hA : (Set.range A).Finite :=
    (hW.image fun L => (L.comap p.ker.subtype).map f).subset
      fun _ ⟨t, ht⟩ => ⟨W t, ⟨t, rfl⟩, ht⟩
  have hB : (Set.range B).Finite :=
    (hW.image fun L => L.map p).subset fun _ ⟨t, ht⟩ => ⟨W t, ⟨t, rfl⟩, ht⟩
  obtain ⟨m, hm, ha⟩ := index_bound k hk A hA
  obtain ⟨n, hn, hb⟩ := index_bound j hj B hB
  refine ⟨fun t => ?_, fun t => pure_rationalCut _ _, m, n, hm, hn, fun t => ?_,
    fun t => ⟨hb t, le_rationalCut _ _⟩⟩
  · rw [strict]
    exact pure_rationalCut _ _
  · rw [strict]
    exact ⟨ha t, le_rationalCut _ _⟩

end SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice
