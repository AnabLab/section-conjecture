import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.UnitInterval

/-!
# Gluing a cycle of arcs

For the skeleton of §4, `lem:stable-edge-root`, of *The p-adic section
conjecture* (6 October 2026). Parametrize a cycle of closed intervals
by the circle, using half-open intervals for unique representatives.
-/

noncomputable section

namespace SectionConjecture.Standard.ArcCycle

open scoped unitInterval

variable {n : ℕ} [NeZero n]

/-- The point a fraction `t` of the way along edge `i`. -/
def point (a : ZMod n × I) : UnitAddCircle :=
  ZMod.toAddCircle a.1 + ↑((a.2 : ℝ) / n : ℝ)

/-- The end of one edge is the beginning of the next. -/
theorem point_one (i : ZMod n) : point (i, 1) = point (i + 1, 0) := by
  have h : ZMod.toAddCircle (1 : ZMod n) = ↑(1 / (n : ℝ) : ℝ) := by
    simpa using ZMod.toAddCircle_natCast (N := n) 1
  simp [point, map_add, h]

private theorem nsmul_point (a : ZMod n × I) : n • point a = ↑(a.2 : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [point, smul_add, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    map_zero, zero_add, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn]

/-- Distinct points of the half-open edges have distinct images. -/
theorem point_injective {a b : ZMod n × I} (ha : (a.2 : ℝ) < 1) (hb : (b.2 : ℝ) < 1)
    (h : point a = point b) : a = b := by
  have he := congrArg (fun z : UnitAddCircle ↦ n • z) h
  simp only [nsmul_point] at he
  have ht : a.2 = b.2 := Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
    ⟨a.2.property.1, by simpa using ha⟩ ⟨b.2.property.1, by simpa using hb⟩).mp he)
  rw [point, point, ht] at h
  exact Prod.ext (ZMod.toAddCircle_injective n (add_right_cancel h)) ht

/-- Every point has a representative in a half-open edge. -/
theorem exists_point (n : ℕ) [NeZero n] (z : UnitAddCircle) :
    ∃ a : ZMod n × I, point a = z ∧ (a.2 : ℝ) < 1 := by
  obtain ⟨r, hr, rfl⟩ := z.eq_coe_Ico
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  let i := ⌊r * (n : ℝ)⌋₊
  have h0 : 0 ≤ r * n - (i : ℝ) := sub_nonneg.mpr (Nat.floor_le
    (mul_nonneg hr.1 (Nat.cast_nonneg n)))
  have h1 : r * n - (i : ℝ) < 1 := Nat.self_sub_floor_lt_one _
  refine ⟨(i, ⟨_, h0, h1.le⟩), ?_, h1⟩
  simp only [point, ZMod.toAddCircle_natCast, ← AddCircle.coe_add, ← add_div,
    add_sub_cancel, mul_div_cancel_right₀ _ hn]

/-- Pointwise continuity can be checked on closed edges. -/
theorem quotient_point (n : ℕ) [NeZero n] :
    Topology.IsQuotientMap (point (n := n)) := by
  refine Topology.IsQuotientMap.of_surjective_continuous (fun z ↦ ?_) ?_
  · obtain ⟨a, ha, -⟩ := exists_point n z
    exact ⟨a, ha⟩
  · apply continuous_prod_of_discrete_left.mpr
    intro i
    change Continuous fun t : I ↦ ZMod.toAddCircle i + (↑((t : ℝ) / n : ℝ) : UnitAddCircle)
    exact continuous_const.add ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_subtype_val.div_const (n : ℝ)))

/-- A cycle of arcs with distinct points on the half-open edges descends
to an injective function on the circle. The parametrization is continuous
after applying any observable that is continuous on each edge. -/
theorem exists_parametrization {X : Type*} (f : ZMod n × I → X)
    (hglue : ∀ i, f (i, 1) = f (i + 1, 0))
    (hinj : ∀ a b : ZMod n × I, (a.2 : ℝ) < 1 → (b.2 : ℝ) < 1 → f a = f b → a = b) :
    ∃ g : UnitAddCircle → X, Function.Injective g ∧ (∀ a, g (point a) = f a) ∧
      ∀ p : X → ℝ, (∀ i, Continuous fun t ↦ p (f (i, t))) → Continuous fun z ↦ p (g z) := by
  choose r hr hlt using exists_point n
  let g := f ∘ r
  have hg (a : ZMod n × I) (ha : (a.2 : ℝ) < 1) : g (point a) = f a :=
    congrArg f (point_injective (hlt _) ha (hr _))
  have hgf (a : ZMod n × I) : g (point a) = f a := by
    rcases a with ⟨i, t⟩
    rcases t.property.2.eq_or_lt with h | h
    · have ht : t = 1 := Subtype.ext h
      rw [ht, point_one, hglue]
      exact hg _ zero_lt_one
    · exact hg _ h
  refine ⟨g, ?_, hgf, ?_⟩
  · intro x y h
    exact (hr x).symm.trans ((congrArg point (hinj _ _ (hlt x) (hlt y) h)).trans (hr y))
  · intro p hp
    apply (quotient_point n).continuous_iff.mpr
    apply continuous_prod_of_discrete_left.mpr
    intro i
    change Continuous fun t ↦ p (g (point (i, t)))
    simp_rw [hgf]
    exact hp i

end SectionConjecture.Standard.ArcCycle
