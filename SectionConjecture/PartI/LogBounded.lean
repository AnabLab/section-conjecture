import SectionConjecture.AbelianVarieties.Local.Existence

/-!
# Local logarithms are bounded

The second test of Criterion 6.1 (`crit:sc`, `eq:mv`) is applied to bounded additive maps on
the product of the local groups. The logarithm coordinates at the places above `ℓ` are such
maps: in Theorem 7.5 (`thm:cutoff`) "at a completely split testing prime the logarithms in
coordinates are bounded on the compact local groups" (`blueprint/PartI.md`).

The proof avoids continuity of the logarithm. Small coordinate balls at zero are closed
under addition by the quadratic law, so recurrence gives a subgroup of finite index `m`
inside one of them, as in draft Lemma 8.1 (`lem:avoid`). On that ball the normalized
factorial sequence stays bounded by its radius, so `log (m • P)` is bounded for every `P`.
-/

open Filter Topology SAV AlgebraicGeometry CategoryTheory PrimeSpectrum

namespace SectionConjecture.AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L] {G : AbVar k}

open scoped MonObj TensorProduct
open Algebra.TensorProduct

/-- In any sequence two terms have small differences in both orders. This is the
argument of the private `small_differences` in `Local/Recurrence.lean`, repeated here
since that lemma is not exported. Draft Lemma 8.1 (`lem:avoid`). -/
private lemma small_differences' [ProperSpace L] (O : OriginChart G) (y : ℕ → G.Point L)
    (s : Finset O.R) {δ : ℝ} (hδ : 0 < δ) :
    let small (z : G.Point L) := ∃ x : O.R →ₐ[k] L, O.toChart.point x = z ∧
      ∀ t ∈ s, ‖x t - O.atZero L t‖ < δ
    ∃ i j : ℕ, j < i ∧ small (y i - y j) ∧ small (y j - y i) := by
  intro small
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨S, sr, sa, f, x, b, hb, hv⟩ := compact u y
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
  have h : ∀ᶠ z in l, small (y z.1 - y z.2) := by
    filter_upwards [hn, hs, hv.prod_mk hv] with z hne hsmall hpair
    refine ⟨c.get (w z), ?_, hsmall⟩
    have he := c.point _ hne
    dsimp only [w, F] at he
    rw [subPlot_at, hpair.1, hpair.2] at he
    exact congrArg Additive.ofMul he
  exact ordered hu (h.and (tendsto_prod_swap.eventually h))


open IsUltrametricDist

variable [IsUltrametricDist L] [ProperSpace L] {O : OriginChart G} {s : Finset O.R}

/-- **A uniform multiple lands in a small ball.** The ball of radius `t` is closed under
addition by the quadratic law, so its points with negatives in it form a subgroup. That
subgroup has finite index by recurrence, and its index works for every point. The finite
quotient of draft Lemma 8.1 (`lem:avoid`), used for the bounds of Theorem 7.5. -/
theorem Law.exists_nsmul_near (F : Law O L s) {t : ℝ} (ht : 0 < t) (hr : t ≤ F.radius)
    (hc : F.K * t ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ P : G.Point L,
      ∃ v : O.R →ₐ[k] L, O.toChart.point v = m • P ∧ Near s (O.atZero L) v t := by
  have hk : F.K * t ^ 2 ≤ t := by
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_left ht.le hc
  let B : AddSubmonoid (G.Point L) :=
    { carrier := {z | ∃ v : O.R →ₐ[k] L, O.toChart.point v = z ∧ Near s (O.atZero L) v t}
      zero_mem' := ⟨O.atZero L, O.point_atZero, Near.refl _ _ ht.le⟩
      add_mem' := by
        rintro _ _ ⟨v, rfl, hv⟩ ⟨w, rfl, hw⟩
        obtain ⟨z, hz, he⟩ := F.add t ht.le hr v w hv hw
        refine ⟨z, hz, fun a ha => ?_⟩
        have hsum := (norm_add_le_max _ _).trans (max_le (hv a ha) (hw a ha))
        simpa only [sub_add_cancel] using
          (norm_add_le_max _ _).trans (max_le ((he a ha).trans hk) hsum) }
  let H : AddSubgroup (G.Point L) :=
    { carrier := {a | a ∈ B ∧ -a ∈ B}
      zero_mem' := ⟨B.zero_mem, by rw [neg_zero]; exact B.zero_mem⟩
      add_mem' := fun ha hb =>
        ⟨B.add_mem ha.1 hb.1, by rw [neg_add]; exact B.add_mem ha.2 hb.2⟩
      neg_mem' := fun ha => ⟨ha.2, by rw [neg_neg]; exact ha.1⟩ }
  have : Finite (G.Point L ⧸ H) := by
    apply not_infinite_iff_finite.mp
    intro hinf
    let f := Infinite.natEmbedding (G.Point L ⧸ H)
    choose y hy using fun i => QuotientAddGroup.mk_surjective (f i)
    obtain ⟨i, j, hij, ⟨v, hv, hv'⟩, ⟨w, hw, hw'⟩⟩ := small_differences' O y s ht
    refine hij.ne' (f.injective ?_)
    rw [← hy i, ← hy j, QuotientAddGroup.eq_iff_sub_mem]
    refine ⟨⟨v, hv, fun a ha => (hv' a ha).le⟩, ?_⟩
    rw [neg_sub]
    exact ⟨w, hw, fun a ha => (hw' a ha).le⟩
  refine ⟨H.index, by rw [H.index_eq_card]; exact Nat.card_pos, fun P => ?_⟩
  exact (H.nsmul_index_mem P).1

variable [CharZero L] {p : ℕ}

omit [ProperSpace L] in
/-- On the small ball of a scaled law the logarithm is bounded by the radius. The normalized
factorial sequence `(x_{n!} − x_0)/n!` stays in the closed ball of that radius. -/
theorem ScaledLaw.norm_le_of_near (F : ScaledLaw O L s) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ F.radius) (hd : F.D * r ≤ 1) {x : O.R →ₐ[k] L}
    (hx : Near s (O.atZero L) x r) {z : O.R → L} (hz : O.HasLog (O.toChart.point x) z)
    {a : O.R} (ha : a ∈ s) : ‖z a‖ ≤ r := by
  choose v hv using F.toLaw.scaled F.hp F.hv F.positive.le F.bound hr0 hr hd hx
  obtain ⟨w, hw, hwz⟩ := hz
  have hlim : Tendsto (fun n : ℕ => (v n.factorial a - O.atZero L a) / (n.factorial : L))
      atTop (𝓝 (z a)) := by
    refine (hwz a).2.congr' ?_
    filter_upwards [hw] with n hn
    rw [O.toChart.point_injective (hn.trans (hv n.factorial).1.symm)]
  refine le_of_tendsto' (hlim.norm) fun n => ?_
  have hn : (n.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hn), mul_comm]
  exact (hv n.factorial).2.1 a ha

/-- **Local logarithms are bounded** (Theorem 7.5, `thm:cutoff`, and Criterion 6.1,
`crit:sc`, `eq:mv`: the logarithm coordinates at the places above `ℓ` are bounded on the
local points). Each coordinate of the logarithm is bounded independently of the point. -/
theorem exists_bound_hasLog (O : OriginChart G) (hp : p.Prime) (hv : ‖(p : L)‖ < 1)
    (a : O.R) : ∃ B : ℝ, ∀ (P : G.Point L) (z : O.R → L), O.HasLog P z → ‖z a‖ ≤ B := by
  classical
  obtain ⟨s₀, hs₀⟩ := Algebra.FiniteType.out (R := k) (A := O.R)
  have hs : Algebra.adjoin k (↑(insert a s₀) : Set O.R) = ⊤ :=
    eq_top_iff.mpr (hs₀ ▸ Algebra.adjoin_mono (R := k)
      (show (s₀ : Set O.R) ⊆ (↑(insert a s₀) : Set O.R) from
        fun _ h => Finset.mem_insert_of_mem h))
  obtain ⟨F⟩ := scaledLaw O hp hv hs
  obtain ⟨r, hr, hr', hd⟩ := F.small_radius
  have hc : F.K * r ≤ 1 := by
    have hK : F.K ≤ F.D := F.bound.trans (mul_le_of_le_one_right F.positive.le F.hv.le)
    exact (mul_le_mul_of_nonneg_right hK hr.le).trans hd
  obtain ⟨m, hm, hmP⟩ := F.toLaw.exists_nsmul_near hr hr' hc
  have hmL : 0 < ‖(m : L)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hm.ne')
  refine ⟨r / ‖(m : L)‖, fun P z hz => ?_⟩
  obtain ⟨x, hx, hnear⟩ := hmP P
  have hmz : O.HasLog (O.toChart.point x) (m • z) := hx ▸ hz.nsmul m
  have h := F.norm_le_of_near hr.le hr' hd hnear hmz (Finset.mem_insert_self a s₀)
  rw [Pi.smul_apply, nsmul_eq_mul, norm_mul] at h
  rw [le_div_iff₀ hmL, mul_comm]
  exact h

/-- A local logarithm is bounded on any finite set of coordinates (Criterion 6.1,
`crit:sc`, `eq:mv`). -/
theorem OriginChart.Logarithm.exists_bound (u : O.Logarithm L) (hp : p.Prime)
    (hv : ‖(p : L)‖ < 1) (T : Finset O.R) :
    ∃ B : ℝ, ∀ (P : G.Point L), ∀ a ∈ T, ‖u.log P a‖ ≤ B := by
  choose B hB using fun a : O.R => exists_bound_hasLog O hp hv a
  refine ⟨∑ a ∈ T, |B a|, fun P a ha => ?_⟩
  exact ((hB a P _ (u.spec P)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun a => |B a|) (fun _ _ => abs_nonneg _) ha)

end
end SectionConjecture.AV.Local
