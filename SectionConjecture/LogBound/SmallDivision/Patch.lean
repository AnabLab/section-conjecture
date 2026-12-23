import SectionConjecture.LogBound.SmallDivision.Field
import SectionConjecture.LogBound.Division.Tower

/-!
# One ball avoids every denominator in Lemma 12.2

The sole radius restriction is imposed at the duplication formula,
before varying the depth. Checking a division point on this ball at
one embedding suffices for every embedding.
-/

open SAV Filter Topology
open scoped TensorProduct

namespace SectionConjecture.LogBound.SmallDivision

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G}

open Division Vertical MvPolynomial

namespace Disk

variable (B : Disk O L)

/-- A neighborhood in the ambient product used when choosing the
multiple, without assuming any topology on the ring of functions. -/
def coordinates : Set (O.R → L) :=
  {f | ∀ a ∈ B.s, ‖f a - O.atZero L a‖ ≤ B.r}

theorem coordinates_zero : B.coordinates ∈ 𝓝 (O.atZero L : O.R → L) := by
  apply (eventually_all_finset B.s).mpr
  intro a _
  have ht := (continuous_apply a : Continuous fun f : O.R → L => f a).tendsto
    (O.atZero L : O.R → L)
  exact (tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually (ge_mem_nhds B.pos)

theorem coordinates_point [IsUltrametricDist L] (x : B.Point) :
    B.coordinates ∈ 𝓝 (x.val : O.R → L) := by
  apply (eventually_all_finset B.s).mpr
  intro a ha
  have ht := (continuous_apply a : Continuous fun f : O.R → L => f a).tendsto (x.val : O.R → L)
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually (ge_mem_nhds B.pos)]
    with f hf
  apply le_trans _ (max_le hf (x.property a ha))
  simpa only [sub_add_sub_cancel] using IsUltrametricDist.norm_add_le_max
    (f a - x.val a) (x.val a - O.atZero L a)

end Disk

variable {σ : Type} {n : ℕ} {V : Family G n} {s : V.Normalized O} {u : σ → O.R}

/-- A single ball on which the fixed duplication law is defined. -/
structure Patch (T : Tower s u) (L : Type) [NormedField L] [Algebra k L] where
  ball : Disk O L
  unit : ∀ x : ball.Point, IsUnit (aeval (x.val ∘ u) T.law.den)

namespace Patch

theorem exists_for [CharZero L] (T : Tower s u) {p : ℕ} (hp : p.Prime)
    (hv : ‖(p : L)‖ < 1) (t : Finset O.R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Patch T L, t ⊆ W.ball.s ∧ W.ball.r < δ := by
  classical
  let d := aeval u T.law.den
  have h : O.origin d ≠ 0 := by
    unfold d
    rw [comp_aeval_apply]
    exact T.computes.zero
  have hd : 0 < ‖O.atZero L d‖ := by
    rw [OriginChart.atZero, AlgHom.comp_apply, norm_pos_iff, ne_eq,
      map_eq_zero_iff (Algebra.ofId k L) (Algebra.ofId k L).injective]
    exact h
  obtain ⟨B, ht, hb⟩ := Disk.exists_for O hp hv (insert d t) (lt_min hδ hd)
  refine ⟨⟨B, ?_⟩, Finset.Subset.trans (Finset.subset_insert _ _) ht,
    hb.trans_le (min_le_left _ _)⟩
  intro x
  apply isUnit_iff_ne_zero.mpr
  have he : x.val d = aeval (x.val ∘ u) T.law.den := by
    unfold d
    rw [comp_aeval_apply]
    rfl
  rw [← he]
  intro hz
  have hm := x.property d (ht (Finset.mem_insert_self _ _))
  rw [hz, zero_sub, norm_neg] at hm
  exact hm.not_gt (hb.trans_le (min_le_right _ _))

variable {T : Tower s u} [IsUltrametricDist L] (W : Patch T L)

theorem allowed (r : ℕ) (x : W.ball.Point) : T.Allowed r x.val := by
  intro j _
  exact ⟨_, (W.ball.point_mult (2 ^ j) x).symm, W.unit _⟩

theorem allowed_of_map {M : Type} [Field M] [Algebra k M] (e : M →ₐ[k] L)
    (r : ℕ) (q : O.R →ₐ[k] M)
    (h : (e.comp q : O.R → L) ∈ W.ball.coordinates) : T.Allowed r q :=
  (T.extension e r q).mp (W.allowed r ⟨e.comp q, h⟩)

end Patch

end
end SectionConjecture.LogBound.SmallDivision
