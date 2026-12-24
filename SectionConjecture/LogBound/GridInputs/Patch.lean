import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.RecursionProof

/-!
# Replacing a square off a set in the ultrafilter

The low-row bound of [S, §9.5] is uniform only on a set in the
ultrafilter. Off that set we replace the square by one of its nodes.
This changes no limit object and no eventual estimate.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags

variable [Digit] {α : Type} {B : Batch α} {K : LogScale B.U}
  {t : Therm} {P : PairGauge} {N : ℕ} {s : ℕ → ℝ} {b : Bond} {W : Square B t} {G : Set α}

open Classical in
/-- The square `W` on `G`, and its node `(0,1)` everywhere off `G`. -/
def patch (W : Square B t) (G : Set α) : Square B t :=
  ⟨fun p k => if k ∈ G then W.raw p k else W.raw (0, 1) k⟩

theorem patch_eq (hG : ∀ᶠ k in B.U, k ∈ G) (p : ℤ × ℤ) :
    ∀ᶠ k in B.U, W.raw p k = (patch W G).raw p k :=
  hG.mono fun k hk => by simp [patch, hk]

omit [Digit] in
theorem in_inf {i j : ℤ × ℤ} (hi : Grid.In N i) (hj : Grid.In N j) :
    Grid.In N (i ⊓ j) := by
  simp only [Grid.In, Prod.fst_inf, Prod.snd_inf] at hi hj ⊢
  omega

omit [Digit] in
theorem in_sup {i j : ℤ × ℤ} (hi : Grid.In N i) (hj : Grid.In N j) :
    Grid.In N (i ⊔ j) := by
  simp only [Grid.In, Prod.fst_sup, Prod.snd_sup] at hi hj ⊢
  omega

omit [Digit] in
theorem in_swap {i : ℤ × ℤ} (hi : Grid.In N i) : Grid.In N i.swap := by
  simp only [Grid.In, Prod.fst_swap, Prod.snd_swap] at hi ⊢
  omega

theorem good_patch (hG : ∀ᶠ k in B.U, k ∈ G) {p : ℤ × ℤ} (h : (W.raw p).Good) :
    ((patch W G).raw p).Good :=
  ⟨((patch_eq hG p).and h.localized).mono fun _ h => by rw [← h.1]; exact h.2,
    ((patch_eq hG p).and h.maxwell).mono fun _ h => by rw [← h.1]; exact h.2⟩

theorem node_patch [FullBand.Core] [B.VanishingBatch] (hG : ∀ᶠ k in B.U, k ∈ G)
    {p : ℤ × ℤ} (h : (W.raw p).Good) :
    (patch W G).node p = W.node p :=
  (h.shows.of_eventuallyEq (patch_eq hG p)).eq

variable [FullBand.Core] [B.VanishingBatch]

theorem core_patch (g : Grid.Core P K N s W) (hG : ∀ᶠ k in B.U, k ∈ G) :
    Grid.Core P K N s (patch W G) := by
  have hn {p} (hp : Grid.In N p) := node_patch hG (g.good hp)
  refine ⟨g.width, g.size, fun p hp => good_patch hG (g.good hp), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · obtain ⟨b, hb⟩ := g.uniform
    exact ⟨b, fun p hp => ((hb p hp).and (patch_eq hG p)).mono fun _ h => by
      rw [← h.2]; exact h.1⟩
  · intro I _ _ f hf
    have he : ∀ᶠ k in B.U, ∀ j, W.raw (f j) k = (patch W G).raw (f j) k :=
      eventually_all.mpr fun j => patch_eq hG (f j)
    filter_upwards [g.rate f hf, he] with k hk he
    simpa only [BandFamily.cfamily, he] using hk
  · intro i j hij
    refine (g.energy hij).congr' ?_
    filter_upwards [patch_eq hG i, patch_eq hG j] with k hi hj
    rw [hi, hj]
  · intro i j hi hj
    rw [hn hi, hn hj, hn (in_inf hi hj), g.meet hi hj]
  · intro i j hi hj
    rw [hn hi, hn hj, hn (in_sup hi hj), g.join hi hj]
  · intro i j hi hj e
    rw [hn hi, hn hj]
    exact g.right hi hj e
  · intro i j hi hj e
    rw [hn hi, hn hj]
    exact g.up hi hj e
  · intro i hi
    rw [hn hi]
    exact g.pure hi
  · intro i hi
    rw [hn hi, hn (in_swap hi)]
    exact g.conj hi

/-- A low-row bound on a set in the ultrafilter and at the node `(0,1)`
gives a square with the bound at every index, by `patch`. -/
theorem exists_clear (g : Grid.Core P K N s W) (all : Grid.All K N s b W)
    {m z x y : ComplexBand B t Unit} (mark : Grid.Mark W m z x y) {C : ℝ}
    (hself : ∀ k, P.X (W.raw (0, 1) k) (W.raw (0, 1) k) ≤ C)
    (hrow : ∀ᶠ k in B.U, ∀ j : ℤ, -(N : ℤ) < j → j ≤ N →
      P.X (W.raw (j - 1, -(N : ℤ)) k) (W.raw (j, -(N : ℤ)) k) ≤ C) :
    ∃ W' : Square B t, Grid.Mark W' m z x y ∧ Grid.Core P K N s W' ∧
      Grid.All K N s b W' ∧ Grid.Clear P N W' C := by
  let G := {k | ∀ j : ℤ, -(N : ℤ) < j → j ≤ N →
      P.X (W.raw (j - 1, -(N : ℤ)) k) (W.raw (j, -(N : ℤ)) k) ≤ C}
  have hG : ∀ᶠ k in B.U, k ∈ G := hrow
  have hN := g.size
  have h01 : Grid.In N (0, 1) := by simp only [Grid.In]; omega
  have hn {p} (hp : Grid.In N p) := node_patch hG (g.good hp)
  refine ⟨patch W G, ?_, core_patch g hG, ?_, ?_⟩
  · have h00 : Grid.In N (0, 0) := by simp only [Grid.In]; omega
    have h11 : Grid.In N (1, 1) := by simp only [Grid.In]; omega
    have h10 : Grid.In N (1, 0) := by simp only [Grid.In]; omega
    exact ⟨(hn h00).trans mark.marker_eq, (hn h11).trans mark.red_eq,
      (hn h10).trans mark.plus_eq, (hn h01).trans mark.minus_eq⟩
  · refine ⟨fun p k hp => ?_, fun p k hp => ?_, fun f k hf => ?_⟩
    · by_cases hk : k ∈ G
      · simpa only [patch, hk, ↓reduceIte] using all.close p k hp
      · simpa only [patch, hk, ↓reduceIte] using all.close (0, 1) k h01
    · by_cases hk : k ∈ G
      · simpa only [patch, hk, ↓reduceIte] using all.maxwell p k hp
      · simpa only [patch, hk, ↓reduceIte] using all.maxwell (0, 1) k h01
    · by_cases hk : k ∈ G
      · simpa only [patch, hk, ↓reduceIte] using all.rate f k hf
      · simpa only [patch, hk, ↓reduceIte] using
          all.rate (fun _ => ((0, 1) : ℤ × ℤ)) k fun _ => h01
  · intro j hj hj' k
    by_cases hk : k ∈ G
    · simpa only [patch, hk, ↓reduceIte] using hk j hj hj'
    · simpa only [patch, hk, ↓reduceIte] using hself k

end
end SectionConjecture.LogBound.GridInputs
