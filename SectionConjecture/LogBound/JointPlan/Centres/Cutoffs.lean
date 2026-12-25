import SectionConjecture.LogBound.Active.Arrows
import SectionConjecture.LogBound.JointPlan.Centres.Simultaneous
import SectionConjecture.LogBound.JointPlan.Markers

/-!
# Exact marker cutoffs

Lemma 17.1 (`lem:table`, trrank 268–291), marker part of the upper
tests. In the standard world the lifts of the remaining columns make
the marker cutoff of an integral presentation exact at every level.
In a world with limited markers an exact cutoff at every real level
gives lowering and reflection for the standard parts. Ties are allowed.
See `blueprint/Proof-RankTable.md` at b22956da, "A test for common
marker columns" and "Marker cutoffs at equality".
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open Nonstandard Matrix Active
open Filter Topology

/-- Lemma 17.1 (`lem:table`), marker part. An exact cutoff at every
real level, for a matrix with limited markers, gives lowering and
reflection for the standard parts. For lowering, cut strictly between
the two standard markers and apply the cutoff to a unit vector. For
reflection at `t`, cut strictly below `t` and above every standard
row marker below `t`. -/
theorem lowers_reflects_of_cutoff [M : World] [Arith M] {D E : Type} [Fintype D] [Fintype E]
    {f : Matrix E D (★ ℝ)} {w : D → ★ ℝ} {v : E → ★ ℝ}
    (hw : ∀ i, Limited (w i)) (hv : ∀ j, Limited (v j))
    (exact : ∀ (r : ℝ) (x : D → ★ ℝ),
      (∀ j, realEmbed r < v j → (f *ᵥ x) j = 0) ↔ ∀ i, realEmbed r < w i → x i = 0) :
    Lowers (fun i => st (w i)) (fun j => st (v j)) f ∧
      Reflects (fun i => st (w i)) (fun j => st (v j)) f := by
  classical
  constructor
  · intro j i hji
    by_contra hlt
    obtain ⟨r, hr₁, hr₂⟩ := exists_between (not_le.mp hlt)
    have hl := Limited.map_real realEmbed r
    have h₁ : w i < realEmbed r := (hw i).lt_of_st_lt hl (by rwa [st_map_real])
    have h₂ : realEmbed r < v j := hl.lt_of_st_lt (hv j) (by rwa [st_map_real])
    have hx : ∀ a, realEmbed r < w a → (Pi.single i 1 : D → ★ ℝ) a = 0 := by
      intro a ha
      refine Pi.single_eq_of_ne ?_ 1
      rintro rfl
      exact h₁.not_gt ha
    have h := (exact r _).mpr hx j h₂
    rw [mulVec_single_one, col_apply] at h
    exact hji h
  · intro t x hx i hi
    have hev : ∀ᶠ r in 𝓝[<] t, ∀ j, st (v j) < t → st (v j) < r :=
      eventually_all.mpr fun j => by
        by_cases h : st (v j) < t
        · filter_upwards [Ioo_mem_nhdsLT h] with r hr using fun _ => hr.1
        · exact Eventually.of_forall fun r h' => absurd h' h
    obtain ⟨r, hr, hrt⟩ := (hev.and self_mem_nhdsWithin).exists
    have hl := Limited.map_real realEmbed r
    refine (exact r x).mp (fun j hj => hx j ?_) i ?_
    · by_contra h
      have h' := hl.st_mono (hv j) hj.le
      rw [st_map_real] at h'
      exact (hr j (not_le.mp h)).not_ge h'
    · exact hl.lt_of_st_lt (hw i) (by rw [st_map_real]; exact lt_of_lt_of_le hrt hi)

/-- Lemma 17.1 (`lem:table`), marker part, in the standard world.
Split the columns of an integer matrix into kernel columns `K` and
remaining columns `N`. Suppose the cutoff is exact on the kernel
columns, each remaining unit column maps into the cutoff at its own
marker, and an image in the cutoff at `r` has its remaining
coefficients in the cutoff at `r`. Then the cutoff is exact on all
columns: subtract the remaining columns, which map into the cutoff,
and apply exactness on the kernel columns. -/
theorem cutoff_exact {T K N : Type} [Fintype T] [Fintype K] [Fintype N]
    [DecidableEq K] [DecidableEq N]
    (F : Matrix T (K ⊕ N) ℤ) (m : T → ℝ) (w : K ⊕ N → ℝ)
    (kernel : ∀ r z, F.map Int.cast *ᵥ Sum.elim z 0 ∈ cutoff m r ↔ z ∈ cutoff (w ∘ .inl) r)
    (lift : ∀ c, F.map Int.cast *ᵥ Pi.single (.inr c) 1 ∈ cutoff m (w (.inr c)))
    (image : ∀ r z y, F.map Int.cast *ᵥ Sum.elim z y ∈ cutoff m r → y ∈ cutoff (w ∘ .inr) r) :
    ∀ r x, F.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ cutoff m r ↔ x ∈ cutoff w r := by
  set A : Matrix T (K ⊕ N) ℂ := F.map Int.cast
  have free (r : ℝ) (y : N → ℂ) (hy : y ∈ cutoff (w ∘ .inr) r) :
      A *ᵥ Sum.elim 0 y ∈ cutoff m r := by
    intro j hj
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : r < w (.inr c)
    · rw [hy c hc, mul_zero]
    · have h := lift c j ((not_lt.mp hc).trans_lt hj)
      rw [mulVec_single_one, col_apply] at h
      rw [h, zero_mul]
  intro r x
  obtain ⟨z, y, rfl⟩ : ∃ z y, x = Sum.elim z y :=
    ⟨x ∘ Sum.inl, x ∘ Sum.inr, (Sum.elim_comp_inl_inr x).symm⟩
  have split : A *ᵥ Sum.elim z y = A *ᵥ Sum.elim z 0 + A *ᵥ Sum.elim 0 y := by
    rw [← mulVec_add, ← Sum.elim_add_add, add_zero, zero_add]
  have mem : Sum.elim z y ∈ cutoff w r ↔
      z ∈ cutoff (w ∘ .inl) r ∧ y ∈ cutoff (w ∘ .inr) r := by
    simp only [cutoff, Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply]
  constructor
  · intro h
    have hy := image r z y h
    have hz : A *ᵥ Sum.elim z 0 ∈ cutoff m r := by
      intro j hj
      rw [eq_sub_of_add_eq split.symm, Pi.sub_apply, h j hj, free r y hy j hj, sub_zero]
    exact mem.mpr ⟨(kernel r z).mp hz, hy⟩
  · intro h j hj
    obtain ⟨hz, hy⟩ := mem.mp h
    rw [split, Pi.add_apply, (kernel r z).mpr hz j hj, free r y hy j hj, add_zero]

end

end SectionConjecture.LogBound.JointPlan.Centres
