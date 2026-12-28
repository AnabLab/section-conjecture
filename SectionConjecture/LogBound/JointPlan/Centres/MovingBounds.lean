import SectionConjecture.LogBound.JointPlan.Centres.MovingAdapted
import SectionConjecture.LogBound.SeedCategory.PivotKernel
import OAI.NumberTheory.Transcendence.Shared.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed

/-!
# Bounded simultaneous frames on a fixed-rank chart

TrWindow 34–44 and TrRank 325–340. At a centre choose a common basis
of two flags. Continue each column in the intersection of the two steps
which contain it, using a maximal minor of the stacked equations. The
resulting basis and its inverse are bounded near the centre. Compactness
makes the bound uniform without requiring a single pivot on the chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
open SeedCategory.Pivot (minor kernelColumns range_kernelColumns)

variable {X ι : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]

section Pivot

variable {κ : Type} [Fintype κ]

/-- A vector in the kernel extends continuously near a point where the
rank cannot increase. The zero-rank case uses the empty minor. -/
theorem extend_kernel_vector (A : X → Matrix κ ι ℂ) (hA : Continuous A) (x : X)
    (hr : ∀ᶠ y in 𝓝 x, (A y).rank ≤ (A x).rank)
    (v : ι → ℂ) (hv : v ∈ LinearMap.ker (A x).mulVecLin) :
    ∃ w : X → ι → ℂ, Continuous w ∧ w x = v ∧
      ∀ᶠ y in 𝓝 x, w y ∈ LinearMap.ker (A y).mulVecLin := by
  obtain ⟨r, s, hn⟩ := ((A x).le_rank_iff_minor (A x).rank).mp le_rfl
  let C := fun y => kernelColumns (A y) r s
  have hd : Continuous fun y => minor (A y) r s := (hA.matrix_submatrix r s).matrix_det
  have hc : Continuous C := by
    unfold C kernelColumns
    exact (hd.smul continuous_const).sub
      ((continuous_const.matrix_mul (hA.matrix_submatrix r s).matrix_adjugate).matrix_mul
        (hA.matrix_submatrix r id))
  have hg : ∀ᶠ y in 𝓝 x, LinearMap.range (C y).mulVecLin = LinearMap.ker (A y).mulVecLin := by
    filter_upwards [hd.continuousAt.eventually_ne hn, hr] with y hy hry
    refine range_kernelColumns (A y) r s hy fun r' s' => ?_
    by_contra nz
    have := ((A y).le_rank_iff_minor ((A x).rank + 1)).mpr ⟨r', s', nz⟩
    omega
  rw [← hg.self_of_nhds] at hv
  obtain ⟨u, hu⟩ := hv
  refine ⟨fun y => C y *ᵥ u, hc.matrix_mulVec continuous_const, hu, ?_⟩
  filter_upwards [hg] with y hy
  rw [← hy]
  exact ⟨u, rfl⟩

end Pivot

namespace BlockFrame

private def lowRows (M : BlockFrame ι) (p : ℤ) : Matrix ι ι ℂ :=
  diagonal (fun i => if M.degree i < p then 1 else 0) * M.mat⁻¹

private theorem lowRows_zero (M : BlockFrame ι) (p : ℤ) (v : ι → ℂ) :
    M.lowRows p *ᵥ v = 0 ↔ v ∈ M.tape p := by
  rw [lowRows, ← mulVec_mulVec, M.shows.mem]
  constructor
  · intro e i hi
    simpa only [mulVec_diagonal, if_pos hi, one_mul, Pi.zero_apply] using congrFun e i
  · intro e
    funext i
    rw [mulVec_diagonal]
    split_ifs with hi
    · rw [e i hi, mul_zero, Pi.zero_apply]
    · rw [zero_mul, Pi.zero_apply]

private theorem inv_continuous (F : X → BlockFrame ι) (hc : Continuous fun y => (F y).mat) :
    Continuous fun y => (F y).mat⁻¹ := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (F y).unit
  have ci := continuousAt_matrix_inv (F y).mat (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hu.ne_zero)
  exact ci.comp (f := fun z => (F z).mat) (x := y) hc.continuousAt

private def bothRows (F G : BlockFrame ι) (p q : ℤ) : Matrix (ι ⊕ ι) ι ℂ :=
  fromRows (F.lowRows p) (G.lowRows q)

private theorem ker_bothRows (F G : BlockFrame ι) (p q : ℤ) :
    LinearMap.ker (bothRows F G p q).mulVecLin = F.tape p ⊓ G.tape q := by
  ext v
  rw [LinearMap.mem_ker, mulVecLin_apply, bothRows, fromRows_mulVec, Submodule.mem_inf,
    ← lowRows_zero, ← lowRows_zero]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb]
    funext i
    cases i <;> rfl

private theorem continuous_bothRows (F : X → BlockFrame ι) (G : BlockFrame ι)
    (hc : Continuous fun y => (F y).mat) (x : X) (hd : ∀ y, (F y).degree = (F x).degree)
    (p q : ℤ) : Continuous fun y => bothRows (F y) G p q := by
  have hL : Continuous fun y => (F y).lowRows p := by
    simp only [lowRows, hd]
    exact continuous_const.matrix_mul (inv_continuous F hc)
  apply continuous_matrix
  rintro (i | i) j
  · exact hL.matrix_elem i j
  · exact continuous_const

private theorem rank_add_inf (F G : BlockFrame ι) (p q : ℤ) :
    (bothRows F G p q).rank + Module.finrank ℂ (F.tape p ⊓ G.tape q : Submodule ℂ _) =
      Fintype.card ι := by
  have e := (bothRows F G p q).mulVecLin.finrank_range_add_finrank_ker
  rw [ker_bothRows, Module.finrank_fintype_fun_eq_card] at e
  exact e

private theorem lift_intersection (F : X → BlockFrame ι) (G : BlockFrame ι)
    (hc : Continuous fun y => (F y).mat) (x : X) (hd : ∀ y, (F y).degree = (F x).degree)
    (p q : ℤ)
    (hr : ∀ᶠ y in 𝓝 x, Module.finrank ℂ ((F x).tape p ⊓ G.tape q : Submodule ℂ _) ≤
      Module.finrank ℂ ((F y).tape p ⊓ G.tape q : Submodule ℂ _))
    (v : ι → ℂ) (hf : v ∈ (F x).tape p) (hg : v ∈ G.tape q) :
    ∃ w : X → ι → ℂ, Continuous w ∧ w x = v ∧
      ∀ᶠ y in 𝓝 x, w y ∈ (F y).tape p ∧ w y ∈ G.tape q := by
  have r : ∀ᶠ y in 𝓝 x, (bothRows (F y) G p q).rank ≤ (bothRows (F x) G p q).rank := by
    filter_upwards [hr] with y hy
    have h₁ := rank_add_inf (F x) G p q
    have h₂ := rank_add_inf (F y) G p q
    omega
  obtain ⟨w, hw, he, hmem⟩ := extend_kernel_vector _ (continuous_bothRows F G hc x hd p q)
    x r v (by rw [ker_bothRows]; exact ⟨hf, hg⟩)
  exact ⟨w, hw, he, by simpa only [ker_bothRows, Submodule.mem_inf] using hmem⟩

private theorem dimension {F : Tape ℂ ι} {d : ι → ℤ} {M : Matrix ι ι ℂ}
    (hs : Shows F d M) (k : ℤ) :
    Module.finrank ℂ (F k) = Module.finrank ℂ (std (R := ℂ) d k) := by
  rw [← hs.eq]
  exact (M.toLinearEquiv' hs.unit.invertible).finrank_map_eq _

private theorem shows_of_columns {F G : Tape ℂ ι} {d : ι → ℤ} {M N : Matrix ι ι ℂ}
    (hf : Antitone F) (hg : Shows G d N)
    (same : ∀ k, Module.finrank ℂ (F k) = Module.finrank ℂ (G k))
    (hu : IsUnit M) (hc : ∀ i, M.col i ∈ F (d i)) : Shows F d M := by
  refine ⟨hu, funext fun p => Submodule.eq_of_le_of_finrank_eq
    (push_le.mpr ((maps_std_left hf).mpr hc) p) ?_⟩
  have hs : Shows (push M (std d)) d M := ⟨hu, rfl⟩
  rw [dimension hs, same p, dimension hg]

end BlockFrame

private theorem local_matrix_bound (M : X → Matrix ι ι ℂ) (hc : Continuous M)
    (x : X) (hu : IsUnit (M x)) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, IsUnit (M y) ∧
      ∀ i j, ‖M y i j‖ ≤ B ∧ ‖(M y)⁻¹ i j‖ ≤ B := by
  let B := max ‖M x‖ ‖(M x)⁻¹‖ + 1
  have h₁ : ‖M x‖ < B := (le_max_left _ _).trans_lt (lt_add_one _)
  have h₂ : ‖(M x)⁻¹‖ < B := (le_max_right _ _).trans_lt (lt_add_one _)
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have ci : ContinuousAt (fun y => (M y)⁻¹) x := by
    have h := continuousAt_matrix_inv (M x) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet)
    exact h.comp (f := M) (x := x) hc.continuousAt
  refine ⟨B, ?_⟩
  filter_upwards [hc.matrix_det.continuousAt.eventually_ne hdet,
    (hc.norm.tendsto x).eventually (gt_mem_nhds h₁),
    ci.norm.tendsto.eventually (gt_mem_nhds h₂)] with y hy hy₁ hy₂
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy), fun i j =>
    ⟨(norm_entry_le_entrywise_sup_norm (M y) (i := i) (j := j)).trans hy₁.le,
     (norm_entry_le_entrywise_sup_norm (M y)⁻¹ (i := i) (j := j)).trans hy₂.le⟩⟩

variable {W : FI} {h d R : ℕ} {band : CentralBand} (a : WireSide W h d R band)

/-- The dimensions of the restrictions of an ordinary flag to the four
moving subspaces. The extreme steps are the whole space and zero. -/
def movingIntersection (F : BlockFrame W.α) (p q : ℤ) : ℕ :=
  Module.finrank ℂ (F.tape p ⊓ a.movingChain q : Submodule ℂ (W.α → ℂ))

set_option maxHeartbeats 400000 in
/-- The two flags admit a locally bounded simultaneous basis whenever
the intersection dimensions do not drop near the given return. -/
theorem local_movingSimultaneous (F : X → BlockFrame W.α) (x : X)
    (hc : Continuous fun y => (F y).mat) (hd : ∀ y, (F y).degree = (F x).degree)
    (hr : ∀ p q, ∀ᶠ y in 𝓝 x,
      a.movingIntersection (F x) p q ≤ a.movingIntersection (F y) p q) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, a.MovingSimultaneous (F y) B := by
  obtain ⟨d₀, e, N, hF, hG⟩ := FlagTests.shows_two (F x).shows.finite a.movingChain_finite
  let G : BlockFrame W.α := ⟨e, N, hG.unit⟩
  have eg : G.tape = a.movingChain := hG.eq
  have lifts (i : W.α) : ∃ w : X → W.α → ℂ, Continuous w ∧ w x = N.col i ∧
      ∀ᶠ y in 𝓝 x, w y ∈ (F y).tape (d₀ i) ∧ w y ∈ G.tape (e i) := by
    refine BlockFrame.lift_intersection F G hc x hd (d₀ i) (e i) ?_ _ (hF.column i) ?_
    · rw [eg]; exact hr _ _
    · rw [eg]; exact hG.column i
  choose w cw ew hw using lifts
  let M (y : X) : Matrix W.α W.α ℂ := Matrix.of fun i j => w j y i
  have cM : Continuous M := continuous_matrix fun i j => (continuous_apply i).comp (cw j)
  have atX : M x = N := Matrix.ext fun i j => congrFun (ew j) i
  obtain ⟨B, hb⟩ := local_matrix_bound M cM x (by rw [atX]; exact hF.unit)
  refine ⟨B, ?_⟩
  filter_upwards [hb, Filter.eventually_all.mpr hw] with y hy hwy
  have dims (p : ℤ) : Module.finrank ℂ ((F y).tape p) = Module.finrank ℂ ((F x).tape p) := by
    rw [BlockFrame.dimension (F y).shows, BlockFrame.dimension (F x).shows, hd y]
  have fy : Shows (F y).tape d₀ (M y) :=
    BlockFrame.shows_of_columns (F y).shows.finite.anti hF dims hy.1 (fun i => (hwy i).1)
  have gy : Shows a.movingChain e (M y) :=
    BlockFrame.shows_of_columns a.movingChain_finite.anti hG (fun _ => rfl) hy.1
      (fun i => by rw [← eg]; exact (hwy i).2)
  refine ⟨⟨d₀, M y, hy.1⟩, fy.eq, ?_, hy.2⟩
  exact a.movingAdapted_of_shows gy

theorem MovingSimultaneous.mono {a : WireSide W h d R band} {F : BlockFrame W.α} {B C : ℝ}
    (u : a.MovingSimultaneous F B) (hBC : B ≤ C) : a.MovingSimultaneous F C := by
  obtain ⟨M, e, ha, hb⟩ := u
  exact ⟨M, e, ha, fun i j => ⟨(hb i j).1.trans hBC, (hb i j).2.trans hBC⟩⟩

/-- On a compact slice with fixed degrees and fixed restriction ranks,
one common bound works even if the selected minors differ between returns. -/
theorem compact_movingSimultaneous (F : X → BlockFrame W.α) (K : Set X) (hK : IsCompact K)
    (hc : ContinuousOn (fun y => (F y).mat) K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, (F y).degree = (F x).degree)
    (hr : ∀ x ∈ K, ∀ y ∈ K, ∀ p q,
      a.movingIntersection (F x) p q = a.movingIntersection (F y) p q) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ y ∈ K, a.MovingSimultaneous (F y) B := by
  let U (B : ℝ) := interior {x : K | a.MovingSimultaneous (F x.val) B}
  have cover : (Set.univ : Set K) ⊆ ⋃ B : ℝ, U B := by
    intro x _
    obtain ⟨B, hB⟩ := a.local_movingSimultaneous (fun y : K => F y.val) x hc.domRestrict
      (fun y => hd x.val x.property y.val y.property)
      (fun p q => Eventually.of_forall fun y => (hr x.val x.property y.val y.property p q).le)
    exact Set.mem_iUnion.mpr ⟨B, mem_interior_iff_mem_nhds.mpr hB⟩
  have mono : Monotone U := fun _ _ h => interior_mono (fun _ hu => MovingSimultaneous.mono hu h)
  obtain ⟨B, hB⟩ := (isCompact_iff_isCompact_univ.mp hK).elim_directed_cover U
    (fun _ => isOpen_interior) cover (fun b c => ⟨max b c, mono (le_max_left _ _),
      mono (le_max_right _ _)⟩)
  refine ⟨max B 1, le_max_right _ _, fun y hy => ?_⟩
  have hu : (⟨y, hy⟩ : K) ∈ U B := hB (Set.mem_univ _)
  unfold U at hu
  have hy' := interior_subset hu
  exact MovingSimultaneous.mono (B := B) hy' (le_max_left _ _)

private theorem std_eq_at_degree (u : ι → ℤ) (p : ℤ) :
    std (R := ℂ) u p = ⊥ ∨ ∃ j, std (R := ℂ) u p = std u (u j) := by
  let J := Finset.univ.filter fun i => p ≤ u i
  by_cases hn : J.Nonempty
  · obtain ⟨j, hj, hm⟩ := J.exists_min_image u hn
    have hp : p ≤ u j := (Finset.mem_filter.mp hj).2
    refine Or.inr ⟨j, ?_⟩
    ext v
    rw [mem_std, mem_std]
    constructor
    · intro hv i hi
      exact hv i (lt_of_not_ge fun h => hi.not_ge (hm i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    · exact fun hv i hi => hv i (hi.trans_le hp)
  · exact Or.inl (std_bot.mpr fun i => lt_of_not_ge fun h =>
      hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)

/-- The only nontrivial comparisons are at actual column degrees and
the four displayed stages. This also covers a moving block of rank zero. -/
theorem movingIntersection_eq_of_degrees (F G : BlockFrame W.α)
    (hd : G.degree = F.degree)
    (hr : ∀ i q, 1 ≤ q → q ≤ 4 →
      a.movingIntersection F (F.degree i) q = a.movingIntersection G (F.degree i) q)
    (p q : ℤ) : a.movingIntersection F p q = a.movingIntersection G p q := by
  by_cases h₀ : q ≤ 0
  · have he : a.movingChain q = ⊤ := by rw [movingChain, if_pos h₀]
    unfold movingIntersection
    rw [he, inf_top_eq, inf_top_eq, BlockFrame.dimension F.shows,
      BlockFrame.dimension G.shows, hd]
  by_cases h₄ : 4 < q
  · have he : a.movingChain q = ⊥ := by rw [movingChain, if_neg h₀, if_pos h₄]
    unfold movingIntersection
    rw [he, inf_bot_eq, inf_bot_eq]
  rcases std_eq_at_degree F.degree p with he | ⟨i, he⟩
  · have zero (U : BlockFrame W.α) (hu : U.degree = F.degree) : U.tape p = ⊥ := by
      unfold BlockFrame.tape FlagInterpolation.push
      rw [hu, he, Submodule.map_bot]
    unfold movingIntersection
    rw [zero F rfl, zero G hd]
  · have step (U : BlockFrame W.α) (hu : U.degree = F.degree) : U.tape p = U.tape (F.degree i) := by
      unfold BlockFrame.tape FlagInterpolation.push
      rw [hu, he]
    unfold movingIntersection
    rw [step F rfl, step G hd]
    exact hr i q (by omega) (by omega)

theorem compact_movingSimultaneous_of_degrees (F : X → BlockFrame W.α) (K : Set X)
    (hK : IsCompact K) (hc : ContinuousOn (fun y => (F y).mat) K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, (F y).degree = (F x).degree)
    (hr : ∀ x ∈ K, ∀ y ∈ K, ∀ i q, 1 ≤ q → q ≤ 4 →
      a.movingIntersection (F x) ((F x).degree i) q =
        a.movingIntersection (F y) ((F x).degree i) q) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ y ∈ K, a.MovingSimultaneous (F y) B :=
  a.compact_movingSimultaneous F K hK hc hd fun x hx y hy =>
    a.movingIntersection_eq_of_degrees (F x) (F y) (hd x hx y hy) (hr x hx y hy)

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
