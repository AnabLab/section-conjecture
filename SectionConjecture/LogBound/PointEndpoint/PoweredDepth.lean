import SectionConjecture.LogBound.PointEndpoint.Prices
import SectionConjecture.LogBound.MovingGates.ArcChange

/-!
# The ordinary depth gain of a powered substitution

Time is the sole slow argument of the arc. Every other argument used
in the substitution pays one full ordinary gain. The statement is
independent of the root orders and of the number of Taylor factors.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointEndpoint

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open MovingGates MarkedCharts HahnSeries
open scoped Classical

variable {I J K T : Type} [Field K] [Fintype J]
    {e : J → ℕ+} {g h : J → ℝ} {S : Set J} {C : ℝ}

/-- All terms gain nonnegative depth. A term involving a coordinate
outside S gains at least C. The set S is empty on the common chart
and consists of the time slot on the arc. -/
def DepthGain (e : J → ℕ+) (w : J → ℝ) (S : Set J) (C : ℝ) (f : Puiseux J K) : Prop :=
  ∀ i ∈ f.support, 0 ≤ depth e w i ∧
    ((∀ j ∉ S, i j = 0) ∨ C ≤ depth e w i)

namespace DepthGain

variable {w : J → ℝ} {f p : Puiseux J K}

theorem constant (a : K) : DepthGain e w S C (HahnSeries.C a) := by
  intro i hi
  have he : i = 0 := eq_of_mem_support_single
    (show i ∈ (single (0 : J → ℤ) a).support from hi)
  rw [he, depth_zero_right]
  exact ⟨le_rfl, Or.inl fun _ _ => rfl⟩

theorem mul (hf : DepthGain e w S C f) (hp : DepthGain e w S C p) :
    DepthGain e w S C (f * p) := by
  intro i hi
  obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset hi
  obtain ⟨ha₀, ha'⟩ := hf a ha
  obtain ⟨hb₀, hb'⟩ := hp b hb
  rw [depth_add_right]
  refine ⟨add_nonneg ha₀ hb₀, ?_⟩
  rcases ha' with ha' | ha'
  · rcases hb' with hb' | hb'
    · exact .inl fun j hj => by
        change a j + b j = 0
        rw [ha' j hj, hb' j hj, add_zero]
    exact .inr (hb'.trans (le_add_of_nonneg_left ha₀))
  exact .inr (ha'.trans (le_add_of_nonneg_right hb₀))

theorem add (hf : DepthGain e w S C f) (hp : DepthGain e w S C p) :
    DepthGain e w S C (f + p) :=
  fun i hi => (support_add_subset _ _ hi).elim (hf i) (hp i)

theorem sub (hf : DepthGain e w S C f) (hp : DepthGain e w S C p) :
    DepthGain e w S C (f - p) :=
  fun i hi => (support_sub_subset _ _ hi).elim (hf i) (hp i)

theorem pow (hf : DepthGain e w S C f) (n : ℕ) : DepthGain e w S C (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact constant 1
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem prod {s : Finset I} {F : I → Puiseux J K}
    (hF : ∀ i ∈ s, DepthGain e w S C (F i)) :
    DepthGain e w S C (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact constant 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).mul
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

theorem sum {s : Finset I} {F : I → Puiseux J K}
    (hF : ∀ i ∈ s, DepthGain e w S C (F i)) :
    DepthGain e w S C (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; intro i hi; simp at hi
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).add
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

/-- Ordinary powers exactly cancel the mesh denominator. -/
theorem powered (j : J) (hj : 0 ≤ w j) (hp : j ∈ S ∨ C ≤ w j) :
    DepthGain e w S C (sew J K (MvPowerSeries.X j ^ (e j : ℕ))) := by
  rw [MvPowerSeries.X_pow_eq, sew_monomial]
  intro i hi
  have he := eq_of_mem_support_single hi
  subst i
  have off (k : J) (hk : k ≠ j) :
      Sew.extend J (Finsupp.single j (e j : ℕ)) k = 0 := by
    change ((Finsupp.single j (e j : ℕ) k : ℕ) : ℤ) = 0
    rw [Finsupp.single_eq_of_ne hk, Nat.cast_zero]
  have cost : depth e w (Sew.extend J (Finsupp.single j (e j : ℕ))) = w j := by
    rw [Puiseux.depth, Fintype.sum_eq_single j]
    · change w j / (e j : ℕ) * (((Finsupp.single j (e j : ℕ) j : ℕ) : ℤ) : ℝ) = _
      rw [Finsupp.single_eq_same, Int.cast_natCast, div_mul_cancel₀ _ (by positivity)]
    intro k hk
    rw [off k hk, Int.cast_zero, mul_zero]
  rw [cost]
  exact ⟨hj, hp.imp_left fun h k hk => off k (fun he => hk (he.symm ▸ h))⟩

theorem corrected {t b : J} (n : ℕ) (c : ℕ → qbar)
    (ht : t ∈ S) (ht₀ : 0 ≤ w t) (hb : C ≤ w b) (hC : 0 ≤ C) :
    DepthGain e w S C (Axes.corrected e t b n c) := by
  rw [Axes.corrected, map_add, map_sum]
  refine add (sum fun m _ => ?_) (powered b (hC.trans hb) (.inr hb))
  rw [map_mul, map_pow, sew_C]
  exact (constant _).mul ((powered t ht₀ (.inl ht)).pow m)

theorem discount (hf : DepthGain e (h - g) S C f) (i : J → ℤ)
    (hi : i ∈ f.support) (moved : ∃ j ∉ S, i j ≠ 0) :
    C + depth e g i ≤ depth e h i := by
  obtain ⟨j, hj, hn⟩ := moved
  have gain := (hf i hi).2.resolve_left (fun hs => hn (hs j hj))
  rwa [depth_sub_left, le_sub_iff_add_le] at gain

variable [Fintype I] [DecidableEq I] [DecidableEq J]

/-- All arguments have been substituted, leaving no kept exponent. -/
theorem run {s : Subst I J K} (hs : s.moved = Finset.univ)
    (hu : ∀ j, DepthGain e w S C (s.U j)) (x : Puiseux I K) :
    DepthGain e w S C (s.run x) := by
  intro i hi
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (HahnSeries.SummableFamily.support_hsum_subset hi)
  obtain ⟨-, -, b, hb, rfl⟩ := s.support_term ha
  rw [s.rename_eq_zero (fun j hj => absurd (show j ∈ s.moved by rw [hs]; exact Finset.mem_univ _) hj), zero_add]
  have hp : DepthGain e w S C (s.prodU a) :=
    prod (F := fun j => s.U j ^ (a j).toNat) (fun j _ => (hu j).pow _)
  exact hp b hb

end DepthGain

namespace Chart

variable [Fintype I] [DecidableEq I] [DecidableEq J] {φ : K →+* qbar} {N : ℕ}
    {s : Subst I J qbar} (D : Chart T φ s N)

/-- Descending the relative displacement to the coding field preserves
the support estimate of the substituted raw series. -/
theorem motion_depthGain {w : J → ℝ} (hu : ∀ j, DepthGain e w S C (s.U j)) (x : T) :
    DepthGain e w S C (D.motion x) := by
  have hr : DepthGain e w S C (D.read x) := DepthGain.run D.moved hu (D.f x)
  have hp : DepthGain e w S C (relative (D.read x)) :=
    (DepthGain.constant _).mul (hr.sub (DepthGain.constant _))
  intro i hi
  apply hp i
  rwa [← recover φ (D.inside x), support_up]

end Chart

end SectionConjecture.LogBound.PointEndpoint
