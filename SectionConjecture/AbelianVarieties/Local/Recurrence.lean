import SectionConjecture.AbelianVarieties.Local.Pair
import SectionConjecture.AbelianVarieties.Local.Proper

/-!
# A positive multiple in every affine neighbourhood of zero

This recurrence is the only use of local compactness in the logarithm
construction. It applies to every point, with no good-reduction
hypothesis on the prime.
-/

open Filter Topology SAV AlgebraicGeometry CategoryTheory PrimeSpectrum

namespace SectionConjecture.AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {R : Type} [CommRing R] [Algebra k R] {I : Type} {u : Ultrafilter I}

open scoped MonObj TensorProduct
open Algebra.TensorProduct

variable {G : AbVar k}

/-- A condition holding on a product of two cofinal ultrafilters holds
at some ordered pair of distinct indices. -/
lemma ordered {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) {P : ℕ × ℕ → Prop}
    (h : ∀ᶠ z in (u : Filter ℕ) ×ˢ (u : Filter ℕ), P z) :
    ∃ i j : ℕ, j < i ∧ P (i, j) := by
  obtain ⟨s, hs, t, ht, he⟩ := eventually_prod_iff.mp h
  obtain ⟨j, hj⟩ := ht.exists
  obtain ⟨i, hi, hij⟩ := (hs.and ((eventually_gt_atTop j).filter_mono hu)).exists
  exact ⟨i, j, hij, he hi hj⟩

theorem small_multiple [ProperSpace L] (O : OriginChart G) (y : G.Point L)
    (s : Finset O.R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (x : O.R →ₐ[k] L), 0 < m ∧ O.toChart.point x = m • y ∧
      ∀ t ∈ s, ‖x t - O.atZero L t‖ < δ := by
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨S, sr, sa, f, x, b, hb, hv⟩ := compact u (fun i => i • y)
  let F := subPlot (G := G) f
  have hF : specMap (pair b b) ≫ F = Additive.toMul (0 : G.Point L) := by
    rw [subPlot_at]
    exact congrArg Additive.toMul (sub_self (Additive.ofMul (specMap b ≫ f) : G.Point L))
  obtain ⟨c⟩ := readout O F (pair b b) hF
  let l := (u : Filter ℕ) ×ˢ (u : Filter ℕ)
  let w : ℕ × ℕ → (S ⊗[k] S) →ₐ[k] L := fun z => pair (x z.1) (x z.2)
  have hw (r) : Tendsto (fun z => w z r) l (𝓝 (pair b b r)) :=
    pair_tendsto (l := l) (a := b) (b := b)
      (x := fun z : ℕ × ℕ => x z.1) (y := fun z : ℕ × ℕ => x z.2)
      (fun t => (hb t).comp tendsto_fst) (fun t => (hb t).comp tendsto_snd) r
  have hn : ∀ᶠ z in l, w z c.den ≠ 0 :=
    (hw c.den).eventually (eventually_ne_nhds c.nonzero)
  have hs : ∀ᶠ z in l, ∀ t ∈ s, ‖c.get (w z) t - O.atZero L t‖ < δ := by
    apply (eventually_all_finset s).mpr
    intro t _
    have h := c.tendsto (x := w) hw t
    rw [c.at_center hF] at h
    simpa only [Metric.mem_ball, dist_eq_norm_sub] using h.eventually (Metric.ball_mem_nhds _ hδ)
  obtain ⟨i, j, hij, hne, hsmall, hi, hj⟩ := ordered hu (hn.and (hs.and (hv.prod_mk hv)))
  refine ⟨i - j, c.get (w (i, j)), Nat.sub_pos_of_lt hij, ?_, hsmall⟩
  have h := c.point _ hne
  dsimp only [w, F] at h
  rw [subPlot_at, hi, hj] at h
  have he : O.toChart.point (c.get (w (i, j))) = i • y - j • y := congrArg Additive.ofMul h
  rw [he, sub_eq_iff_eq_add, ← add_smul, Nat.sub_add_cancel hij.le]

end
end SectionConjecture.AV.Local
