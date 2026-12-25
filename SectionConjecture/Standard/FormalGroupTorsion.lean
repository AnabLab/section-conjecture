import SectionConjecture.PartI.LocalPointTopology
import SectionConjecture.AbelianVarieties.Local.Orbit
import SectionConjecture.PartI.ChartSmooth
import SectionConjecture.Standard.AlgebraicPointDensity
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Small chart balls of `A(ℂ_p)`: contraction by `p` and torsion quotient

The torsion of `A(ℂ_p)/U` for open subgroups `U` (`Standard.exists_pos_nsmul_mem_of_isOpen`)
has two steps, as in the proof for formal groups.

* On the chart ball where a scaled law controls all multiples, `n • x` has coordinates within
  `‖n‖ * r` of the origin (`AV.Local.Law.scaled`). So powers of `p` move every point of that
  ball into every neighbourhood of `0` (`ScaledLaw.exists_forall_mul_pow_nsmul_mem_chartBall`).
  This is proved here.
* For one scaled law, every point of `A(ℂ_p)` has a positive multiple in that ball
  (`Standard.exists_scaledLaw_forall_exists_pos_nsmul_mem_chartBall`). For `A` over a number
  field this follows from density and compactness. A point `P` of `A(ℂ_p)` is close to a point
  `Q` with coordinates algebraic over `ℚ_p` (`Standard.exists_isAlgebraic_sub_mem_symBall`, from
  weak approximation `Standard.exists_tendsto_isAlgebraic_of_smooth`), and `Q` lies in `A(L)` for
  a finite extension `L` of `ℚ_p`, which is compact, so `Q` has a positive multiple near `0`
  (`Standard.exists_nsmul_mem_symBall_of_isAlgebraic`).
-/

namespace SectionConjecture

open SAV

namespace AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L] [IsUltrametricDist L]
  {G : AbVar k} {O : OriginChart G} {s : Finset O.R}

/-- **Powers of `p` contract the small chart ball of a scaled law.** If the coordinates of `x`
are within `min F.radius F.D⁻¹` of the origin, then for some `j` every multiple
`(m * p ^ j) • x` lies in the chart ball of radius `ε`, since the coordinates of `n • x` are
within `‖n‖ * r` of the origin (`Law.scaled`). -/
theorem ScaledLaw.exists_forall_mul_pow_nsmul_mem_chartBall (F : ScaledLaw O L s)
    {x : O.R →ₐ[k] L} (hx : Near s (O.atZero L) x (min F.radius F.D⁻¹)) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, ∀ m : ℕ, (m * F.prime ^ j) • O.toChart.point x ∈ chartBall O s L ε := by
  set r := min F.radius F.D⁻¹
  have hr0 : 0 ≤ r := le_min F.pos.le (inv_nonneg.mpr F.positive.le)
  have hd : F.D * r ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) F.positive.le).trans
      (mul_inv_cancel₀ F.positive.ne').le
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0 : ℝ) < r + 1)) F.hv
  refine ⟨j, fun m => ?_⟩
  obtain ⟨y, hy, hnear, -⟩ := F.toLaw.scaled F.hp F.hv F.positive.le F.bound hr0
    (min_le_left _ _) hd hx (m * F.prime ^ j)
  refine ⟨y, hy, hnear.mono ?_⟩
  have hn : ‖((m * F.prime ^ j : ℕ) : L)‖ ≤ ‖(F.prime : L)‖ ^ j := by
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one L m)
  calc ‖((m * F.prime ^ j : ℕ) : L)‖ * r ≤ ε / (r + 1) * r :=
        mul_le_mul_of_nonneg_right (hn.trans hj.le) hr0
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith

end

end AV.Local

namespace Standard

open AV AV.Local CategoryTheory Filter Topology
open scoped MonObj

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- **Algebraic points are close to every point.** For `A` over a number field, every point `P`
of `A(ℂ_p)` is within any chart ball of a point `Q = C.point x` of a chart `C` whose coordinates
`x` are algebraic over `ℚ_p`: in both orders, `P - Q` and `Q - P` lie in the ball. Weak
approximation (`exists_tendsto_isAlgebraic_of_smooth`) on the smooth coordinate ring of a chart
at `P` gives such points `Q_n → P` in the coordinates of `C`, and subtraction is continuous in
the coordinates (`AV.Local.readout`), so `P - Q_n → 0` in the coordinates of `O`. -/
theorem exists_isAlgebraic_sub_mem_symBall [NumberField k] {G : SAV.AbVar k}
    (O : OriginChart G) (s : Finset O.R) (P : G.Point ℂ_[p]) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : Chart G) (x : C.R →ₐ[k] ℂ_[p]), (∀ r, IsAlgebraic ℚ_[p] (x r)) ∧
      P - C.point x ∈ symBall O s ℂ_[p] ε := by
  obtain ⟨C, b, rfl⟩ := exists_chart P
  have := C.smooth
  obtain ⟨x, hx, hxb⟩ := exists_tendsto_isAlgebraic_of_smooth (p := p) b
  let F := subPlot (G := G) C.inclusion
  have hF : SAV.specMap (pair b b) ≫ F = Additive.toMul (0 : G.Point ℂ_[p]) := by
    rw [subPlot_at]
    exact congrArg Additive.toMul
      (sub_self (Additive.ofMul (SAV.specMap b ≫ C.inclusion) : G.Point ℂ_[p]))
  obtain ⟨c⟩ := readout O F (pair b b) hF
  have key : ∀ y z : ℕ → C.R →ₐ[k] ℂ_[p], (∀ r, Tendsto (fun n => y n r) atTop (𝓝 (b r))) →
      (∀ r, Tendsto (fun n => z n r) atTop (𝓝 (b r))) →
      ∀ᶠ n in atTop, C.point (y n) - C.point (z n) ∈ chartBall O s ℂ_[p] ε := by
    intro y z hy hz
    have hw (r) := pair_tendsto (l := atTop) hy hz r
    have hn : ∀ᶠ n in atTop, pair (y n) (z n) c.den ≠ 0 :=
      (hw c.den).eventually (eventually_ne_nhds c.nonzero)
    have hs : ∀ᶠ n in atTop, ∀ t ∈ s,
        ‖c.get (pair (y n) (z n)) t - O.atZero ℂ_[p] t‖ < ε := by
      apply (eventually_all_finset s).mpr
      intro t _
      have h := c.tendsto (x := fun n => pair (y n) (z n)) hw t
      rw [c.at_center hF] at h
      simpa only [Metric.mem_ball, dist_eq_norm_sub] using h.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hn, hs] with n hne hsmall
    refine ⟨c.get (pair (y n) (z n)), ?_, fun t ht => (hsmall t ht).le⟩
    have he := c.point _ hne
    rw [subPlot_at] at he
    exact congrArg Additive.ofMul he
  have hb (r : C.R) : Tendsto (fun _ : ℕ => b r) atTop (𝓝 (b r)) := tendsto_const_nhds
  obtain ⟨n, h₁, h₂⟩ := ((key (fun _ => b) x hb hxb).and (key x (fun _ => b) hxb hb)).exists
  exact ⟨C, x n, hx n, h₁, by rw [neg_sub]; exact h₂⟩

/-- **Algebraic points have multiples near `0`.** For `A` over a number field, a point
`Q = C.point x` of `A(ℂ_p)` whose coordinates are algebraic over `ℚ_p` has a positive multiple
in every small symmetric chart ball. Its coordinates and `k` generate a finite extension `L` of
`ℚ_p` inside `ℂ_p`, so `Q` comes from `A(L)`, and `L` is locally compact
(`AV.Local.small_multiple`). -/
theorem exists_nsmul_mem_symBall_of_isAlgebraic [NumberField k] {G : SAV.AbVar k}
    (O : OriginChart G) (s : Finset O.R) (C : Chart G) (x : C.R →ₐ[k] ℂ_[p])
    (hx : ∀ r, IsAlgebraic ℚ_[p] (x r)) {t : ℝ} (ht : SmallRadius O s ℂ_[p] t) :
    ∃ m : ℕ, 0 < m ∧ m • C.point x ∈ symBall O s ℂ_[p] t := by
  classical
  obtain ⟨g, hg⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k C.R).FG)
  let σ := algebraMap k ℂ_[p]
  let e := Module.finBasis ℚ k
  let T : Set ℂ_[p] := Set.range (σ ∘ e) ∪ x '' g
  have : Finite T := ((Set.finite_range _).union (g.finite_toSet.image _)).to_subtype
  let L := IntermediateField.adjoin ℚ_[p] T
  have : FiniteDimensional ℚ_[p] L := by
    refine IntermediateField.finiteDimensional_adjoin fun z hz => ?_
    rcases hz with ⟨i, rfl⟩ | ⟨r, -, rfl⟩
    · exact ((Algebra.IsIntegral.isIntegral (R := ℚ) (e i)).map σ.toRatAlgHom).tower_top
    · exact (hx r).isIntegral
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  have hσ (c : k) : σ c ∈ L := by
    rw [← e.sum_repr c, map_sum]
    refine IntermediateField.sum_mem _ fun i _ => ?_
    rw [Rat.smul_def, map_mul, map_ratCast]
    exact IntermediateField.mul_mem _ (SubfieldClass.ratCast_mem _ _)
      (IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩))
  let : Algebra k L := (σ.codRestrict L hσ).toAlgebra
  have hxL (r : C.R) : x r ∈ L := by
    have hr : r ∈ Algebra.adjoin k (g : Set C.R) := hg ▸ Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem r hr => exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨r, hr, rfl⟩)
    | algebraMap c => rw [x.commutes]; exact hσ c
    | add r r' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul r r' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  let y : C.R →ₐ[k] L :=
    { toRingHom := x.toRingHom.codRestrict L hxL
      commutes' := fun c => Subtype.ext (x.commutes c) }
  let j : L →ₐ[k] ℂ_[p] :=
    { toRingHom := L.val.toRingHom
      commutes' := fun _ => rfl }
  have hj0 : j.comp (O.atZero L) = O.atZero ℂ_[p] := AlgHom.ext fun r => j.commutes _
  have hQ : G.map j (C.point y) = C.point x := by
    rw [Chart.map_point]
    rfl
  have hball (Q : G.Point L) : ∃ m : ℕ, 0 < m ∧ G.map j (m • Q) ∈ chartBall O s ℂ_[p] t := by
    obtain ⟨m, z, hm, hz, hnear⟩ := small_multiple O Q s ht.1
    refine ⟨m, hm, j.comp z, by rw [← Chart.map_point, hz], fun r hr => ?_⟩
    rw [← hj0, AlgHom.comp_apply, AlgHom.comp_apply, ← map_sub]
    exact (hnear r hr).le
  have hmul (n : ℕ) {R : G.Point ℂ_[p]} (hR : R ∈ chartBall O s ℂ_[p] t) :
      n • R ∈ chartBall O s ℂ_[p] t := by
    induction n with
    | zero => rw [zero_smul]; exact zero_mem_chartBall ht.1.le
    | succ n ih => rw [succ_nsmul]; exact add_mem_chartBall ht ih hR
  obtain ⟨m₁, hm₁, h₁⟩ := hball (C.point y)
  obtain ⟨m₂, hm₂, h₂⟩ := hball (-C.point y)
  rw [map_nsmul, hQ] at h₁
  rw [map_nsmul, map_neg, hQ] at h₂
  refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, ?_, ?_⟩
  · rw [mul_comm, mul_smul]
    exact hmul m₂ h₁
  · rw [← smul_neg, mul_smul]
    exact hmul m₁ h₂

/-- **Standard result.** Let `A` be an abelian variety over a number field `k`, with
`k → ℂ_p`, and `O` an origin chart with generators `s` of its coordinate ring. Some scaled
quadratic law `F` for `O` over `ℂ_p` has the following property: every point of `A(ℂ_p)` has a
positive multiple in the chart ball of radius `min F.radius F.D⁻¹`. One law is asked for, and
so one fixed ball: on it `F` controls all multiples, `n • x` having coordinates of size
`≤ ‖n‖ * r` (`Law.scaled`), and these points play the role of the points of the formal group of
`A`. So `A(ℂ_p)` is torsion modulo one fixed small ball; the passage to every open subgroup is
the contraction `ScaledLaw.exists_forall_mul_pow_nsmul_mem_chartBall`.

Any scaled law is a witness, by Yu. G. Zarhin, *p-adic abelian integrals and commutative Lie
groups*, J. Math. Sci. 81 (1996), §1, Example 3 (arXiv alg-geom/9603006): for every open
subgroup `U` of `A(ℂ_p)` the quotient `A(ℂ_p)/U` is torsion; apply it to the single open
subgroup `U = symBall O s ℂ_p (min F.radius F.D⁻¹)`, which lies in the ball. Zarhin attributes
it to R. F. Coleman, *Reciprocity laws on curves*, Compositio Math. 72 (1989), 205–235, with a
proof based on Raynaud's uniformization (M. Raynaud, *Variétés abéliennes et géométrie rigide*,
Actes ICM Nice 1970, Tome 1, 473–477). For good reduction it says that the image `Ã(𝔽̄_p)` of
the reduction map, whose kernel is the formal group, is torsion.

Here `k` is a number field, as in all uses (`EmbCp.exists_logarithm` for Theorem 5.1), and then
uniformization is not needed: the statement follows from density and compactness. First,
`A(ℚ̄_p)` is dense in `A(ℂ_p)`. Near a point of `A(ℂ_p)` the smooth `A` is étale over affine
space, and by Hensel's lemma the algebraic points of affine space near its image lift to
algebraic points of `A` near it (the `p`-adic implicit function theorem). Second, a point
`Q ∈ A(ℚ̄_p)` lies in `A(L)` for a finite extension `L` of `ℚ_p` containing the image of `k`.
`A(L)` is compact, so `Q` has a positive multiple in every neighbourhood of `0`
(`AV.Local.small_multiple`). Given `P`, choose such a `Q` with `P - Q` in the subgroup `U` above,
and `m > 0` with `m • Q ∈ U`; then `m • P ∈ U`.

Searched Mathlib, TauCeti and openai/math: none has rigid uniformization, semistable reduction
of abelian varieties, or formal groups of abelian varieties over `𝒪_{ℂ_p}`. -/
theorem exists_scaledLaw_forall_exists_pos_nsmul_mem_chartBall [NumberField k] {G : SAV.AbVar k}
    (O : OriginChart G) {s : Finset O.R} (hs : Algebra.adjoin k (s : Set O.R) = ⊤) :
    ∃ F : ScaledLaw O ℂ_[p] s, ∀ P : G.Point ℂ_[p],
      ∃ n : ℕ, 0 < n ∧ n • P ∈ chartBall O s ℂ_[p] (min F.radius F.D⁻¹) := by
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends,
      ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  obtain ⟨F₀⟩ := law O ℂ_[p] hs
  obtain ⟨F⟩ := F₀.scale (Fact.out : p.Prime) hp
  refine ⟨F, fun P => ?_⟩
  have hr : 0 < min F.radius F.D⁻¹ := lt_min F.pos (inv_pos.mpr F.positive)
  obtain ⟨t₀, ht₀⟩ := exists_smallRadius O ℂ_[p] (s := s) hs
  have ht : SmallRadius O s ℂ_[p] (min t₀ (min F.radius F.D⁻¹)) :=
    ht₀.mono (lt_min ht₀.1 hr) (min_le_left _ _)
  obtain ⟨C, x, hx, hP⟩ := exists_isAlgebraic_sub_mem_symBall O s P ht.1
  obtain ⟨m, hm, hQ⟩ := exists_nsmul_mem_symBall_of_isAlgebraic O s C x hx ht
  let U := symBallSubgroup O s ℂ_[p] ht
  have h : m • P ∈ U := by
    rw [show m • P = m • (P - C.point x) + m • C.point x by rw [← smul_add, sub_add_cancel]]
    exact U.add_mem (U.nsmul_mem hP m) hQ
  exact ⟨m, hm, chartBall_mono (min_le_right _ _) h.1⟩

end Standard

end SectionConjecture
