import SectionConjecture.Phase2.HeightDecomposition
import SectionConjecture.Phase2.ScaledProjectors
import SectionConjecture.PartI.CyclicDim
import SectionConjecture.AbelianVarieties.Subvariety.Component

/-!
# The bounded coordinate and the limit projector

The scale estimates of §2 of the abelian Zilber–Pink preprint persist after
subsequence extraction. Even with a bounded coordinate, the rescaled points
give a fixed limit projector. Record the image and the torsion-coset
avoidance condition for the low coordinate on the same sequence.
-/

open Filter SAV CategoryTheory
open scoped Topology

noncomputable section

namespace SectionConjecture.Phase2
open AV

namespace HeightDecomposition

variable {k : Type} [Field k] {G : AbVar k}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {x : ℕ → G.Point k} {h : G.Point k →+ V} (D : HeightDecomposition x h)

/-- A further extraction keeps the low index and all separated scales
in §2, `lemma:height-decomposition`. -/
def comp (a : ℕ → ℕ) (ha : StrictMono a) : HeightDecomposition (x ∘ a) h where
  s := D.s
  nonempty := D.nonempty
  e := D.e
  represented := D.represented
  ne := D.ne
  m := D.m
  pos := D.pos
  sum := D.sum
  square := D.square
  disjoint := D.disjoint
  low := D.low
  low_first := D.low_first
  r := D.r ∘ a
  one_le i l := D.one_le (a i) l
  low_scale l hl i := D.low_scale l hl (a i)
  grows l hl := (D.grows l hl).comp ha.tendsto_atTop
  separated j l hj := (D.separated j l hj).comp ha.tendsto_atTop
  bounded g hg := by
    obtain ⟨C, hC⟩ := D.bounded g hg
    exact ⟨C, fun i l => hC (a i) l⟩
  lower l hl g hg hne := by
    obtain ⟨c, hc, hlow⟩ := D.lower l hl g hg hne
    exact ⟨c, hc, ha.tendsto_atTop.eventually hlow⟩

omit [NormedSpace ℝ V] in
/-- The first coordinate is bounded and eventually avoids every fixed
proper torsion coset of its image. This is the low-factor requirement
of §2, `def:sequence-data`, in the abelian Zilber–Pink preprint. -/
theorem exists_low_image [IsAlgClosed k] (l : Fin D.s) (hl : D.low = some l)
    (havoid : ∀ C : TorsionCoset G, (∃ t, D.e l t ∉ C.B.points) →
      ∀ᶠ i in atTop, D.e l (x i) ∉ C.points) :
    ∃ B : Subvariety G, (∀ y : G.Point k, y ∈ B.points ↔ ∃ t, D.e l t = y) ∧
      (∃ c : ℝ, ∀ i, ‖h (D.e l (x i))‖ ≤ c) ∧
      ∀ C : TorsionCoset G, C.B.dim < B.dim → ∀ᶠ i in atTop, D.e l (x i) ∉ C.points := by
  obtain ⟨f, hf⟩ := D.represented l
  obtain ⟨B, hB⟩ := image_subgroup f hf
  have he (y : G.Point k) : y ∈ B.points ↔ ∃ t, D.e l t = y := by
    rw [Subvariety.mem_points, hB, image_membership hf]
  refine ⟨B, he, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := D.bounded (AddMonoidHom.id _) Represented.id
    refine ⟨c, fun i => ?_⟩
    simpa only [D.low_scale l hl i, div_one, AddMonoidHom.id_apply] using hc i l
  · intro C hC
    apply havoid C
    by_contra! hle
    apply hC.not_ge
    apply topologicalKrullDim_mono
    apply closed_subset_of_points B.closed C.B.closed
    intro y hy
    obtain ⟨t, rfl⟩ := (he y).mp hy
    exact hle t

variable {m : ℕ}

/-- The normalized height vector of §2, `eq:initial-limit-projector`,
with real scales rounded up to positive natural numbers. -/
def normalized (i : ℕ) (g : G.Point k →+ G.Point k) : V :=
  ∑ l, (⌈D.r i l⌉₊ : ℝ)⁻¹ • h (g (D.e l (x i)))

omit [NormedSpace ℝ V] in
private theorem rounded_scale_pos (i : ℕ) (l : Fin D.s) : 0 < ⌈D.r i l⌉₊ :=
  Nat.ceil_pos.mpr (zero_lt_one.trans_le (D.one_le i l))

/-- The upper bounds for the original scales also bound the rounded
normalized components, including the low factor. -/
theorem rounded_bounded (g : G.Point k →+ G.Point k) (hg : Represented g) :
    ∃ M : ℝ, ∀ i l, ‖(⌈D.r i l⌉₊ : ℝ)⁻¹ • h (g (D.e l (x i)))‖ ≤ M := by
  obtain ⟨M, hM⟩ := D.bounded g hg
  refine ⟨M, fun i l ↦ ?_⟩
  have hr : 0 < D.r i l := zero_lt_one.trans_le (D.one_le i l)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hr (Nat.le_ceil _)).trans (hM i l)

/-- Take a fixed limit projector for the rounded height decomposition.
The bounded low factor is permitted, as in §2, `eq:initial-limit-projector`. -/
theorem exists_limit_projector [IsAlgClosed k] {d : ℕ}
    (E : Fin m → G.Point k →+ G.Point k) (hE : ∀ a, Represented (E a))
    (A : ℝ)
    (hproj : ∀ B : Subvariety G, B.dim ≤ d → ∃ z, ProjectsOnto E z B ∧ ∀ a, |z a| ≤ A)
    (C : ℕ → TorsionCoset G) (hx : ∀ i, x i ∈ (C i).points) (hd : ∀ i, (C i).B.dim ≤ d) :
    ∃ z ∈ closure (projectorCoefficients E d), ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun n ↦ D.normalized (u n) (AddMonoidHom.id _) -
        ∑ a, z a • D.normalized (u n) (E a)) atTop (𝓝 0) := by
  simpa only [normalized, AddMonoidHom.id_apply] using
    exists_limit_projector_of_scales x h (fun i l ↦ ⌈D.r i l⌉₊) D.rounded_scale_pos
      D.e D.represented E A hproj C hx hd (fun a ↦ D.rounded_bounded (E a) (hE a))

end HeightDecomposition
end SectionConjecture.Phase2
