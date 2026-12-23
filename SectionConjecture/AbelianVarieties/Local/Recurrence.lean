import SectionConjecture.AbelianVarieties.Local.Law
import SectionConjecture.AbelianVarieties.Local.Pair
import SectionConjecture.AbelianVarieties.Local.Proper
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Recurrence and finite quotients of local points

Recurrence gives a positive multiple in every affine neighbourhood of
zero for the logarithm construction. Over a nonarchimedean local field
it also gives finite quotients separating points for the local Kummer
map. Neither argument requires good reduction.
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

/-- In any sequence two terms have small differences in both orders.
This gives finite index in the argument of draft Lemma 8.1 (`lem:avoid`). -/
private lemma small_differences [ProperSpace L] (O : OriginChart G) (y : ℕ → G.Point L)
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

/-- Some positive multiple lies in any prescribed coordinate neighbourhood of zero. -/
theorem small_multiple [ProperSpace L] (O : OriginChart G) (y : G.Point L)
    (s : Finset O.R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (x : O.R →ₐ[k] L), 0 < m ∧ O.toChart.point x = m • y ∧
      ∀ t ∈ s, ‖x t - O.atZero L t‖ < δ := by
  obtain ⟨i, j, hij, ⟨x, he, hsmall⟩, _⟩ := small_differences O (fun i => i • y) s hδ
  refine ⟨i - j, x, Nat.sub_pos_of_lt hij, ?_, hsmall⟩
  rw [he, sub_eq_iff_eq_add, ← add_smul, Nat.sub_add_cancel hij.le]

/-- The finite quotient step in draft Lemma 8.1 (`lem:avoid`). Recurrence in both
orders gives a finite-index subgroup inside the additive submonoid. -/
private lemma mem_of_forall_nsmul {A : Type*} [AddCommGroup A] (B : AddSubmonoid A)
    (hB : ∀ y : ℕ → A, ∃ i j : ℕ, j < i ∧ y i - y j ∈ B ∧ y j - y i ∈ B)
    (x : A) (hx : ∀ n : ℕ, 0 < n → ∃ y : A, n • y = x) : x ∈ B := by
  let H : AddSubgroup A :=
    { carrier := {a | a ∈ B ∧ -a ∈ B}
      zero_mem' := ⟨B.zero_mem, by rw [neg_zero]; exact B.zero_mem⟩
      add_mem' := fun ha hb =>
        ⟨B.add_mem ha.1 hb.1, by rw [neg_add]; exact B.add_mem ha.2 hb.2⟩
      neg_mem' := fun ha => ⟨ha.2, by rw [neg_neg]; exact ha.1⟩ }
  have : Finite (A ⧸ H) := by
    apply not_infinite_iff_finite.mp
    intro hinf
    let f := Infinite.natEmbedding (A ⧸ H)
    choose y hy using fun i => QuotientAddGroup.mk_surjective (f i)
    obtain ⟨i, j, hij, h₁, h₂⟩ := hB y
    refine hij.ne' (f.injective ?_)
    rw [← hy i, ← hy j, QuotientAddGroup.eq_iff_sub_mem]
    exact ⟨h₁, by rw [neg_sub]; exact h₂⟩
  obtain ⟨y, rfl⟩ := hx H.index (by rw [H.index_eq_card]; exact Nat.card_pos)
  exact (H.nsmul_index_mem y).1

open IsUltrametricDist

/-- The quadratic law makes sufficiently small coordinate balls closed under
addition, giving the neighbourhoods for draft Lemma 8.1 (`lem:avoid`). -/
private lemma Law.near_of_forall_nsmul [ProperSpace L] [IsUltrametricDist L]
    {O : OriginChart G} {s : Finset O.R} (F : Law O L s)
    {t : ℝ} (ht : 0 < t) (hr : t ≤ F.radius) (hc : F.K * t ≤ 1)
    (x : G.Point L) (hx : ∀ n : ℕ, 0 < n → ∃ y : G.Point L, n • y = x) :
    ∃ v : O.R →ₐ[k] L, O.toChart.point v = x ∧ Near s (O.atZero L) v t := by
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
  refine mem_of_forall_nsmul B ?_ x hx
  intro y
  obtain ⟨i, j, hij, ⟨v, hv, hv'⟩, ⟨w, hw, hw'⟩⟩ := small_differences O y s ht
  exact ⟨i, j, hij, ⟨v, hv, fun a ha => (hv' a ha).le⟩, ⟨w, hw, fun a ha => (hw' a ha).le⟩⟩

/-- Finite quotients separate local points as in draft Lemma 8.1 (`lem:avoid`).
The origin chart is injective and its algebra generators determine each lift. -/
private lemma eq_zero_of_forall_nsmul_of_proper [ProperSpace L] [IsUltrametricDist L]
    (x : G.Point L) (hx : ∀ n : ℕ, 0 < n → ∃ y : G.Point L, n • y = x) : x = 0 := by
  obtain ⟨O⟩ := originChart_nonempty G
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := O.R)
  obtain ⟨F⟩ := law O L hs
  have h (ε : ℝ) (hε : 0 < ε) :
      ∃ v : O.R →ₐ[k] L, O.toChart.point v = x ∧ Near s (O.atZero L) v ε := by
    let t := min ε (min F.radius (1 / (F.K + 1)))
    have hK : 0 < F.K + 1 := add_pos_of_nonneg_of_pos F.nonneg one_pos
    have ht : 0 < t := lt_min hε (lt_min F.pos (one_div_pos.mpr hK))
    have hr : t ≤ min F.radius (1 / (F.K + 1)) := min_le_right _ _
    have hc : F.K * t ≤ 1 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le).trans
        ((le_div_iff₀ hK).mp (hr.trans (min_le_right _ _)))
    obtain ⟨v, hv, hv'⟩ := F.near_of_forall_nsmul ht (hr.trans (min_le_left _ _)) hc x hx
    exact ⟨v, hv, hv'.mono (min_le_left _ _)⟩
  obtain ⟨v, hv, _⟩ := h 1 one_pos
  have he : v = O.atZero L := by
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro a ha
    apply eq_of_norm_sub_le_zero
    refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
    obtain ⟨w, hw, hw'⟩ := h ε hε
    rw [O.toChart.point_injective (hv.trans hw.symm)]
    exact hw' a ha
  rw [← hv, he, O.point_atZero]

/-- Over a finite extension of ℚₚ, only zero is divisible by every positive integer.
This is the finite-quotient argument of draft Lemma 8.1 (`lem:avoid`,
`cutjoint.tex`, lines 41–49) for the Abel tests of Lemma 9.3 (`lem:fibre`) and
Corollary 9.4 (`cor:full`, `genapp.tex`). -/
theorem eq_zero_of_forall_nsmul (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (J : SAV.AbVar K) (x : J.Point K)
    (hx : ∀ n : ℕ, 0 < n → ∃ y : J.Point K, n • y = x) : x = 0 := by
  let : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField ℚ_[p] K
  let : NormedAlgebra ℚ_[p] K := spectralNorm.normedAlgebra ℚ_[p] K
  let : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let : LocallyCompactSpace K := .of_finiteDimensional_of_complete ℚ_[p] K
  let : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  exact eq_zero_of_forall_nsmul_of_proper (G := J) (L := K) x hx

end
end SectionConjecture.AV.Local
