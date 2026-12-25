import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.WellFoundedSet
import SectionConjecture.PartI.LevelPoitouTate

/-!
# Lifting up to a uniform power

For the uniform bound in §5, `splitglobal.tex` lines 362–369, work with cocycles before
taking cohomology. The images in level one stabilize because the first group is finite.
After subtracting an element lifted from the desired level, we can therefore divide by
one step and induct. No surjectivity of the transition maps is needed.
-/

namespace SectionConjecture.LevelEdgeLim

/-- A tower killed by the respective powers of `p`, with finite first group and with
the kernel of reduction modulo `p` coming from the preceding level, admits lifts up to
a uniform power of `p`. The maps from the preceding level must commute with reduction. -/
theorem exists_pow_smul_lift (p : ℕ) {C : ℕ → Type} [∀ m, AddCommGroup (C m)] [Finite (C 1)]
    (r : ∀ {m n}, m ≤ n → C n →+ C m) (i : ∀ m, C m →+ C (m + 1))
    (comp : ∀ {l m n} (h : l ≤ m) (k : m ≤ n) (x : C n),
      r h (r k x) = r (h.trans k) x)
    (comm : ∀ {m n} (h : m ≤ n) (x : C n), r (Nat.succ_le_succ h) (i n x) = i m (r h x))
    (ker : ∀ m (x : C (m + 1)), r (Nat.succ_le_succ (Nat.zero_le m)) x = 0 →
      ∃ y, i m y = x)
    (killed : ∀ m (x : C m), p ^ m • x = 0) :
    ∃ e : ℕ, ∀ ⦃m n⦄ (h : m ≤ n) (x : C m), ∃ y, r h y = p ^ e • x := by
  let B (m : ℕ) : Set (C 1) := Set.range (r (Nat.succ_le_succ (Nat.zero_le m)))
  have hB : Antitone B := by
    rintro m n h _ ⟨x, rfl⟩
    exact ⟨r (Nat.succ_le_succ h) x, comp _ _ _⟩
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ :=
    (Set.range B).toFinite.isPWO.exists_minimal (Set.range_nonempty B)
  have small (m n : ℕ) (h : m ≤ n) (x : C m) (hm : m ≤ d) :
      ∃ y, r h y = p ^ d • x := by
    refine ⟨0, ?_⟩
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hm
    rw [map_zero, ha, add_comm m, pow_add, mul_smul, killed, smul_zero]
  refine ⟨d, ?_⟩
  intro m
  induction m with
  | zero => exact fun {n} h x ↦ small 0 n h x (Nat.zero_le _)
  | succ m ih =>
    rintro (_ | n) h x
    · exact (Nat.not_succ_le_zero _ h).elim
    by_cases hm : m + 1 ≤ d
    · exact small _ _ h x hm
    have hmn := Nat.le_of_succ_le_succ h
    have hdm : d ≤ m := Nat.le_of_lt_succ (Nat.lt_of_not_ge hm)
    have hsub : B m ⊆ B n :=
      (hB hdm).trans (hd (Set.mem_range_self n) (hB (hdm.trans hmn)))
    obtain ⟨y, hy⟩ := hsub (show r (Nat.succ_le_succ (Nat.zero_le m)) x ∈ B m from ⟨x, rfl⟩)
    obtain ⟨z, hz⟩ := ker m (x - r h y) (by rw [map_sub, comp, hy, sub_self])
    obtain ⟨w, hw⟩ := ih hmn z
    refine ⟨i n w + p ^ d • y, ?_⟩
    rw [map_add, comm hmn, hw, map_nsmul, hz, map_nsmul, smul_sub, sub_add_cancel]

open TauCeti TauCeti.ContCohomology

/-- Finiteness of first cohomology and of the coefficient module makes the cocycles finite
(draft §5, `splitglobal.tex` lines 362–369). -/
theorem finite_Z1 {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [ContinuousSMul G A] [Finite A]
    [Finite (continuousCohomology 1 (ofDiscreteModule ℤ G A))] : Finite (Z1 G A) := by
  have : Finite (H1 G A) := Finite.of_equiv _
    (explicitH1AddEquivContinuousCohomology G A).symm.toEquiv
  have : Finite (B1 G A) := Finite.of_surjective _ (d0 G A).rangeRestrict_surjective
  have : Finite ((B1 G A).addSubgroupOf (Z1 G A)) := Finite.of_equiv _
    (AddSubgroup.addSubgroupOfEquivOfLe (B1_le_Z1 G A)).symm.toEquiv
  exact Finite.of_addSubgroup_quotient (H := (B1 G A).addSubgroupOf (Z1 G A))

/-- In a sequence of discrete modules exact in the middle, a cocycle killed by the projection
comes from the left term (draft §5, `splitglobal.tex` lines 362–369). -/
theorem cocycle_div {G A B C : Type} [Monoid G] [TopologicalSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [AddCommGroup C] [DistribMulAction G C]
    (i : A →+[G] B) (r : B →+[G] C) (hi : Function.Injective i) (hex : Function.Exact i r)
    (y : Z1 G B) (hy : ∀ g, r (y.val g) = 0) : ∃ x : Z1 G A, ∀ g, i (x.val g) = y.val g := by
  choose a ha using fun g : G => (hex (y.val g)).mp (hy g)
  obtain ⟨hcont, hcocycle⟩ := mem_Z1_iff.mp y.property
  have hmem : a ∈ Z1 G A := by
    refine mem_Z1_iff.mpr ⟨continuous_of_injective_comp hi ?_, fun g h => hi ?_⟩
    · simpa only [ha] using hcont
    · simpa only [map_add, map_smul, ha] using hcocycle g h
  exact ⟨⟨a, hmem⟩, ha⟩

/-!
## Lifting first cohomology through a tower of finite coefficients

Use stabilization in the finite set of actual continuous one-cocycles modulo `p`.
If the difference of two cocycles reduces to zero, its values belong to the image
of the preceding level. Injectivity makes the pointwise lift a cocycle.
-/

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def postcomp {A B : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] [AddCommGroup B] [TopologicalSpace B]
    [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B]
    (f : A →+[G] B) : Z1 G A →+ Z1 G B :=
  cocyclesMap1 G A G B (ContinuousMonoidHom.id G) f continuous_of_discreteTopology
    (fun g x ↦ f.map_smul g x)

/-- A finite-level lifting criterion for §5, `splitglobal.tex` lines 362–369.
The only finiteness hypotheses concern the first level. In particular the maps on the
coefficient groups need not be onto. -/
theorem exists_pow_smul_lift_H1 (p : ℕ) {A : ℕ → Type}
    [∀ m, AddCommGroup (A m)] [∀ m, TopologicalSpace (A m)] [∀ m, DiscreteTopology (A m)]
    [∀ m, DistribMulAction G (A m)] [∀ m, ContinuousSMul G (A m)]
    [Finite (A 1)] [Finite (continuousCohomology 1 (ofDiscreteModule ℤ G (A 1)))]
    (r : ∀ {m n}, m ≤ n → A n →+[G] A m) (i : ∀ m, A m →+[G] A (m + 1))
    (comp : ∀ {l m n} (h : l ≤ m) (k : m ≤ n) (x : A n),
      r h (r k x) = r (h.trans k) x)
    (comm : ∀ {m n} (h : m ≤ n) (x : A n), r (Nat.succ_le_succ h) (i n x) = i m (r h x))
    (exact₁ : ∀ m, Function.Injective (i m) ∧
      Function.Exact (i m) (r (Nat.succ_le_succ (Nat.zero_le m))))
    (killed : ∀ m (x : A m), p ^ m • x = 0) :
    ∃ e : ℕ, ∀ ⦃m n⦄ (h : m ≤ n) (x : continuousCohomology 1 (ofDiscreteModule ℤ G (A m))),
      ∃ y, TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (r h).toAddMonoidHom.toIntLinearMap
          fun g v ↦ (r h).map_smul g v) 1 y = p ^ e • x := by
  have : Finite (Z1 G (A 1)) := finite_Z1
  have lift : ∃ e : ℕ, ∀ ⦃m n⦄ (h : m ≤ n) (x : Z1 G (A m)),
      ∃ y, postcomp (r h) y = p ^ e • x := by
    refine exists_pow_smul_lift p (C := fun m ↦ Z1 G (A m))
      (fun h ↦ postcomp (r h)) (fun m ↦ postcomp (i m)) ?_ ?_ ?_ ?_
    · intro l m n h k x
      exact Subtype.ext (funext fun g ↦ comp h k (x.val g))
    · intro m n h x
      exact Subtype.ext (funext fun g ↦ comm h (x.val g))
    · intro m x hx
      obtain ⟨z, hz⟩ := cocycle_div (i m) (r (Nat.succ_le_succ (Nat.zero_le m)))
        (exact₁ m).1 (exact₁ m).2 x (fun g ↦ congrFun (congrArg Subtype.val hx) g)
      exact ⟨z, Subtype.ext (funext hz)⟩
    · intro m x
      exact Subtype.ext (funext fun g ↦ killed m (x.val g))
  obtain ⟨e, he⟩ := lift
  refine ⟨e, ?_⟩
  intro m n h x
  obtain ⟨u, rfl⟩ := (explicitH1AddEquivContinuousCohomology G (A m)).surjective x
  induction u using QuotientAddGroup.induction_on with
  | H c =>
    obtain ⟨d, hd⟩ := he h c
    refine ⟨explicitH1AddEquivContinuousCohomology G (A n) (d : H1 G (A n)), ?_⟩
    rw [explicitH1AddEquivContinuousCohomology_coeffMap, explicitCoeff1_mk]
    change explicitH1AddEquivContinuousCohomology G (A m)
      (postcomp (r h) d : H1 G (A m)) = _
    rw [hd, QuotientAddGroup.mk_nsmul, map_nsmul]

end

end SectionConjecture.LevelEdgeLim
