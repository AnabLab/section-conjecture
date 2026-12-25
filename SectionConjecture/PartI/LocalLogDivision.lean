import Mathlib.Analysis.Normed.Module.FiniteDimension
import SectionConjecture.PartI.LogBounded
import SectionConjecture.PartI.LocalPointDivision

/-!
# Division in the local logarithm lattice

For the last step of Lemma 2.2 (draft §2, `intnorms.tex` l.219–228), we prove
quantitative division on symmetric chart balls over a finite extension of `ℚ_[p]`.
The logarithm identifies a small subgroup with a lattice in its own `ℚ_[p]`-span.
One radius `r` then works for all `m` at the scale `‖p‖ ^ m * r`.
-/

open Topology

namespace SectionConjecture.AV.Local

section Lattice

variable (p : ℕ) [Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
  [FiniteDimensional ℚ_[p] E] (S : AddSubgroup E) (hS : IsClosed (S : Set E))

include hS in
/-- A closed additive subgroup contains a ball about zero in its span, as needed for
the logarithm lattice in Lemma 2.2 (draft §2, `intnorms.tex` l.219–224). -/
private lemma exists_ball_in_span :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Submodule.span ℚ_[p] (S : Set E), ‖w‖ ≤ r → w ∈ S := by
  have hsmul (x : E) (hx : x ∈ S) (a : ℤ_[p]) : (a : ℚ_[p]) • x ∈ S := by
    refine PadicInt.denseRange_natCast.induction_on a ?_ fun n ↦ ?_
    · exact hS.preimage (continuous_subtype_val.smul continuous_const)
    · rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]
      exact S.nsmul_mem hx n
  let W := Submodule.span ℚ_[p] (S : Set E)
  obtain ⟨t, ht, hspan, hlin⟩ := exists_linearIndependent ℚ_[p] ((↑) ⁻¹' (S : Set E) : Set W)
  let := hlin.setFinite.fintype
  let b : Module.Basis t ℚ_[p] W := Module.Basis.mk hlin (by
    rw [Subtype.range_coe, hspan]
    exact Submodule.span_span_coe_preimage.ge)
  have hb (i : t) : (b i : E) ∈ S := by
    simp only [b, Module.Basis.mk_apply]
    exact ht i.property
  have hU : b.equivFun ⁻¹' Metric.closedBall 0 1 ∈ 𝓝 (0 : W) := by
    apply (continuous_equivFun_basis b).continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact Metric.closedBall_mem_nhds _ zero_lt_one
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  refine ⟨r, hr, fun w hw hnorm ↦ ?_⟩
  let v : W := ⟨w, hw⟩
  have hv : ‖b.equivFun v‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (hsub (mem_closedBall_zero_iff.mpr hnorm))
  change (v : E) ∈ S
  rw [← b.sum_equivFun v, Submodule.coe_sum]
  refine S.sum_mem fun i _ ↦ ?_
  rw [Submodule.coe_smul]
  exact hsmul _ (hb i) ⟨b.equivFun v i, (norm_le_pi_norm _ i).trans hv⟩

include hS in
/-- **Division in the logarithm lattice** (Lemma 2.2, draft §2, `intnorms.tex` l.223–228).
One radius works for every power of `p` in a closed additive subgroup. -/
theorem exists_p_pow_division :
    ∃ r : ℝ, 0 < r ∧ ∀ (m : ℕ) (x : E), x ∈ S → ‖x‖ ≤ ‖(p : ℚ_[p])‖ ^ m * r →
      ∃ y ∈ S, (p ^ m : ℕ) • y = x := by
  obtain ⟨r, hr, hball⟩ := exists_ball_in_span p S hS
  refine ⟨r, hr, fun m x hx hnorm ↦ ?_⟩
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨((p : ℚ_[p]) ^ m)⁻¹ • x, hball _ ?_ ?_, ?_⟩
  · exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  · rw [norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr hp) m)]
    exact hnorm
  · rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow, smul_inv_smul₀ (pow_ne_zero m hp)]

end Lattice

open Filter SAV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G} {s : Finset O.R}
  {L : Type} [NormedField L] [Algebra k L]

/-- The logarithm on a finite list of chart coordinates (Lemma 2.2, draft §2,
`intnorms.tex` l.219–226). -/
def logOn (u : O.Logarithm L) (s : Finset O.R) : G.Point L →+ (s → L) :=
  AddMonoidHom.pi fun a : s ↦ (Pi.evalAddMonoidHom (fun _ : O.R ↦ L) a.val).comp u.log

/-- Shrink the ball so the quadratic error is strictly smaller than the radius
(Lemma 2.2, draft §2, `intnorms.tex` l.219–222). -/
private lemma ScaledLaw.exists_smallRadius_lt (F : ScaledLaw O L s) :
    ∃ r, SmallRadius O s L r ∧ r ≤ F.radius ∧ F.D * r < 1 := by
  obtain ⟨b, hb, hbr, hbd⟩ := F.small_radius
  have hr := (half_lt_self hb).le.trans hbr
  have hd := (mul_lt_mul_of_pos_left (half_lt_self hb) F.positive).trans_le hbd
  have hK : F.K ≤ F.D := F.bound.trans (mul_le_of_le_one_right F.positive.le F.hv.le)
  exact ⟨b / 2, ⟨half_pos hb, F.toLaw, hr,
    (mul_le_mul_of_nonneg_right hK (half_pos hb).le).trans hd.le⟩, hr, hd⟩

variable [IsUltrametricDist L] [CharZero L] {p : ℕ}

/-- The logarithm on generators is continuous for the chart topology (Lemma 2.2,
draft §2, `intnorms.tex` l.219–226). -/
theorem continuous_logOn (hs : Algebra.adjoin k (s : Set O.R) = ⊤)
    (hp : p.Prime) (hv : ‖(p : L)‖ < 1) (u : O.Logarithm L) :
    Continuous[chartTopology O s L hs, inferInstance] (logOn u s) := by
  let _ := chartTopology O s L hs
  have := isTopologicalAddGroup_chartTopology (L := L) hs
  obtain ⟨F⟩ := scaledLaw O hp hv hs
  obtain ⟨r, hr, hrr, hd⟩ := F.exists_smallRadius_lt
  apply continuous_of_tendsto_nhds_zero (logOn u s)
  rw [Metric.nhds_basis_closedBall.tendsto_right_iff]
  intro ε hε
  have ht := hr.mono (lt_min hε hr.1) (min_le_right _ _)
  have htd := (mul_le_mul_of_nonneg_left (min_le_right ε r) F.positive.le).trans hd.le
  filter_upwards [symBall_mem_nhds hs ht] with P hP
  obtain ⟨x, rfl, hx⟩ := hP.1
  refine mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hε.le).mpr fun a ↦ ?_)
  exact (F.norm_le_of_near ht.1.le ((min_le_right _ _).trans hrr) htd hx
    (u.spec _) a.property).trans (min_le_left _ _)

/-- On a small chart ball the logarithm differs from the coordinate displacement
by a quadratic error (Lemma 2.2, draft §2, `intnorms.tex` l.219–226). -/
theorem ScaledLaw.norm_log_sub_le_of_near (F : ScaledLaw O L s) {t : ℝ} (ht : 0 ≤ t)
    (hr : t ≤ F.radius) (hd : F.D * t ≤ 1) {x : O.R →ₐ[k] L}
    (hx : Near s (O.atZero L) x t) {z : O.R → L} (hz : O.HasLog (O.toChart.point x) z)
    {a : O.R} (ha : a ∈ s) : ‖z a - (x a - O.atZero L a)‖ ≤ F.D * t ^ 2 := by
  obtain ⟨w, hw, hwz⟩ := hz
  apply le_of_tendsto ((hwz a).2.sub_const (x a - O.atZero L a)).norm
  filter_upwards [hw] with n hn
  obtain ⟨y, hy, -, he⟩ :=
    F.toLaw.scaled F.hp F.hv F.positive.le F.bound ht hr hd hx n.factorial
  have hne : (n.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [O.toChart.point_injective (hn.trans hy.symm), div_sub' hne, norm_div,
    div_le_iff₀ (norm_pos_iff.mpr hne), mul_right_comm F.D]
  exact he a ha

/-- The logarithm on generators has trivial kernel on a small symmetric chart
subgroup (Lemma 2.2, draft §2, `intnorms.tex` l.219–228). -/
theorem exists_symBall_eq_zero_of_logOn_eq_zero (hs : Algebra.adjoin k (s : Set O.R) = ⊤)
    (hp : p.Prime) (hv : ‖(p : L)‖ < 1) (u : O.Logarithm L) :
    ∃ r, SmallRadius O s L r ∧ ∀ P ∈ symBall O s L r, logOn u s P = 0 → P = 0 := by
  obtain ⟨F⟩ := scaledLaw O hp hv hs
  obtain ⟨r, hr, hrr, hd⟩ := F.exists_smallRadius_lt
  refine ⟨r, hr, fun P hP hzero ↦ ?_⟩
  obtain ⟨x, rfl, hx⟩ := hP.1
  let v : s → L := fun a ↦ x a - O.atZero L a
  have hvr : ‖v‖ ≤ r := (pi_norm_le_iff_of_nonneg hr.1.le).mpr fun a ↦ hx _ a.property
  have hnear : Near s (O.atZero L) x ‖v‖ := fun a ha ↦ norm_le_pi_norm v ⟨a, ha⟩
  have hdv := (mul_le_mul_of_nonneg_left hvr F.positive.le).trans_lt hd
  have hbound : ‖v‖ ≤ F.D * ‖v‖ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg F.positive.le (sq_nonneg _))).mpr fun a ↦ ?_
    have he := F.norm_log_sub_le_of_near (norm_nonneg v) (hvr.trans hrr) hdv.le hnear
      (u.spec _) a.property
    have hz : u.log (O.toChart.point x) a = 0 := congrFun hzero a
    rw [hz, zero_sub, norm_neg] at he
    exact he
  have hv0 : v = 0 := by
    by_contra hne
    rw [sq, ← mul_assoc] at hbound
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) hdv).not_ge hbound
  have hx0 : x = O.atZero L := AlgHom.ext_of_adjoin_eq_top hs fun a ha ↦
    sub_eq_zero.mp (congrFun hv0 ⟨a, ha⟩)
  rw [hx0, O.point_atZero]

omit [IsUltrametricDist L] [CharZero L] in
/-- **Quantitative division on symmetric chart balls** (Lemma 2.2, draft §2,
`intnorms.tex` l.219–228). Over a finite extension of `ℚ_[p]`, the symmetric ball
of radius `‖p‖ ^ m * r` consists of `p ^ m`-multiples for a single `r > 0`. -/
theorem exists_p_pow_division_of_mem_symBall (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (hs : Algebra.adjoin k (s : Set O.R) = ⊤) :
    ∃ r : ℝ, 0 < r ∧ ∀ (m : ℕ) (P : G.Point L), P ∈ symBall O s L (‖(p : ℚ_[p])‖ ^ m * r) →
      ∃ Q : G.Point L, (p ^ m : ℕ) • Q = P := by
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  have hp : p.Prime := Fact.out
  have hv : ‖(p : L)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap']
    exact Padic.norm_p_lt_one
  let _ := chartTopology O s L hs
  have := isTopologicalAddGroup_chartTopology (L := L) hs
  have := compactSpace_chartTopology (L := L) hs
  obtain ⟨u⟩ := O.exists_logarithm hp hv
  obtain ⟨a, ha, hker⟩ := exists_symBall_eq_zero_of_logOn_eq_zero hs hp hv u
  let H := symBallSubgroup O s L ha
  have hH : IsCompact (H : Set (G.Point L)) :=
    (H.isClosed_of_isOpen (isOpen_symBall hs ha)).isCompact
  have hS : IsClosed (H.map (logOn u s) : Set (s → L)) :=
    (hH.image (continuous_logOn hs hp hv u)).isClosed
  obtain ⟨b, hb, hdiv⟩ := exists_p_pow_division p (H.map (logOn u s)) hS
  obtain ⟨F⟩ := scaledLaw O hp hv hs
  obtain ⟨c, hc, hcr, hcd⟩ := F.small_radius
  let r := min (min a c) b
  have hr : 0 < r := lt_min (lt_min ha.1 hc) hb
  refine ⟨r, hr, fun m P hP ↦ ?_⟩
  let t := ‖(p : ℚ_[p])‖ ^ m * r
  have ht : t ≤ r := mul_le_of_le_one_left hr.le
    (pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le)
  have ⟨hta, htc⟩ := le_min_iff.mp (ht.trans (min_le_left _ _))
  have hPH : P ∈ H := symBall_mono hta hP
  have hpow := pow_nonneg (norm_nonneg (p : ℚ_[p])) m
  have hf : ‖logOn u s P‖ ≤ t := by
    obtain ⟨x, rfl, hx⟩ := hP.1
    have ht0 : 0 ≤ t := mul_nonneg hpow hr.le
    have hd := (mul_le_mul_of_nonneg_left htc F.positive.le).trans hcd
    refine (pi_norm_le_iff_of_nonneg ht0).mpr fun i ↦ ?_
    exact F.norm_le_of_near ht0 (htc.trans hcr) hd hx (u.spec _) i.property
  obtain ⟨y, ⟨Q, hQ, rfl⟩, hy⟩ := hdiv m _ (AddSubgroup.mem_map_of_mem _ hPH)
    (hf.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hpow))
  refine ⟨Q, sub_eq_zero.mp (hker _ (H.sub_mem (H.nsmul_mem hQ _) hPH) ?_)⟩
  rw [map_sub, map_nsmul, hy, sub_self]

omit [IsUltrametricDist L] [CharZero L] in
/-- For a fixed chart in Lemma 2.2 (draft §2, `intnorms.tex` l.210–230), a single
prime-to-`p` multiplier and a fixed extra power of `p` send all `p ^ m`-multiples
into the symmetric ball of radius `‖p‖ ^ m * r`, for every `m`. -/
theorem exists_nsmul_p_pow_mem_symBall (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (hs : Algebra.adjoin k (s : Set O.R) = ⊤) {r : ℝ} (hr : 0 < r) :
    ∃ t N : ℕ, N.Coprime p ∧ ∀ (m : ℕ) (P : G.Point L),
      N • ((p ^ (m + t)) • P) ∈ symBall O s L (‖(p : ℚ_[p])‖ ^ m * r) := by
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  have hp : p.Prime := Fact.out
  have hnorm : ‖(p : L)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap']
  obtain ⟨F⟩ := scaledLaw O hp (hnorm.trans_lt Padic.norm_p_lt_one) hs
  obtain ⟨a, ha, har, had⟩ := F.small_radius
  let b := min a r
  have hb : 0 < b := lt_min ha hr
  have hbr : b ≤ F.radius := (min_le_left _ _).trans har
  have hbd : F.D * b ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_left _ _) F.positive.le).trans had
  have hK : F.K ≤ F.D := F.bound.trans (mul_le_of_le_one_right F.positive.le F.hv.le)
  obtain ⟨n, hn, hnear⟩ := F.toLaw.exists_nsmul_near hb hbr
    ((mul_le_mul_of_nonneg_right hK hb.le).trans hbd)
  obtain ⟨t, N, hN, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  refine ⟨t, N, (hp.coprime_iff_not_dvd.mpr hN).symm, fun m P ↦ ?_⟩
  rw [← mul_nsmul, pow_add, mul_assoc, ← he, mul_nsmul']
  have hball (Q : G.Point L) : (p ^ m) • (n • Q) ∈ chartBall O s L (‖(p : ℚ_[p])‖ ^ m * r) := by
    obtain ⟨x, hx, hnx⟩ := hnear Q
    obtain ⟨y, hy, hny, -⟩ :=
      F.toLaw.scaled F.hp F.hv F.positive.le F.bound hb.le hbr hbd hnx (p ^ m)
    rw [hx] at hy
    refine chartBall_mono (mul_le_mul_of_nonneg_left (min_le_right a r)
      (pow_nonneg (norm_nonneg _) m)) ⟨y, hy, ?_⟩
    simpa only [Nat.cast_pow, norm_pow, hnorm] using hny
  exact ⟨hball P, by simpa only [smul_neg] using hball (-P)⟩

end

end SectionConjecture.AV.Local
