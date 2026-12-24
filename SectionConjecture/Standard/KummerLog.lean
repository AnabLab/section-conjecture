import SectionConjecture.Standard.LocalFieldFinite
import SectionConjecture.Standard.TateDuality
import SectionConjecture.Standard.CocycleRepresentatives
import SectionConjecture.PartI.EmbCpLogarithm
import SectionConjecture.PartI.LocalLogDivision
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Comparing integral Kummer classes and local logarithms

For Lemma 5.3 of the draft (§5, `splitglobal.tex` l.472–508), a finite combination of local
points with coefficients in `ℤ_p` has a single representative modulo all powers of `p`.
Compactness gives the representative without requiring an action of `ℤ_p` on the point group.
Its Kummer class and logarithm represent the respective combinations exactly, by finite-level
detection of cohomology and boundedness of logarithm coordinates.
-/

open TauCeti SAV CategoryTheory

namespace SectionConjecture.Standard

section Compact

variable {p : ℕ} [Fact p.Prime] {X : Type} [AddCommGroup X]

private theorem exists_digit_step (a : ℤ_[p]) (n : ℕ) :
    ∃ z : ℤ, ((PadicInt.toZModPow (n + 1) a).val : ℤ) =
      (PadicInt.toZModPow n a).val + (p ^ n : ℕ) * z := by
  have he : (PadicInt.toZModPow n a).val ≡ (PadicInt.toZModPow (n + 1) a).val [MOD p ^ n] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
      ← PadicInt.zmod_cast_comp_toZModPow n (n + 1) n.le_succ, RingHom.comp_apply,
      ← ZMod.natCast_zmod_val (PadicInt.toZModPow (n + 1) a), map_natCast,
      ZMod.natCast_zmod_val]
  obtain ⟨z, hz⟩ := he.dvd
  exact ⟨z, by rw [← hz, add_sub_cancel]⟩

/-- A point representing a finite `ℤ_p`-linear combination modulo all powers of `p`.
The error at each level is itself a multiple of a finite combination, with the same
coefficients for every additive map into a `ℤ_p`-module. -/
theorem exists_point_mod_p_pow [TopologicalSpace X] [IsTopologicalAddGroup X] [T2Space X]
    [CompactSpace X] (c : X →₀ ℤ_[p]) :
    ∃ P : X, ∀ n : ℕ, ∃ d : X →₀ ℤ_[p], ∀ {M : Type} [AddCommGroup M] [Module ℤ_[p] M]
      (f : X →+ M), (p ^ n) • (d.sum fun i a ↦ a • f i) = (c.sum fun i a ↦ a • f i) - f P := by
  classical
  let r (n : ℕ) (i : X) := (PadicInt.toZModPow n (c i)).val
  let x (n : ℕ) := ∑ i ∈ c.support, r n i • i
  -- The integral approximations agree modulo successively higher powers of p.
  let S (n : ℕ) := Set.range fun y : X ↦ x n + (p ^ n) • y
  have hcomp (n : ℕ) : IsCompact (S n) :=
    isCompact_range (continuous_const.add (continuous_id.nsmul _))
  have hstep (n : ℕ) : S (n + 1) ⊆ S n := by
    choose z hz using fun i ↦ exists_digit_step (c i) n
    have hx : x (n + 1) = x n + (p ^ n) • ∑ i ∈ c.support, z i • i := by
      unfold x r
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← natCast_zsmul, hz, add_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    rintro _ ⟨y, rfl⟩
    exact ⟨(∑ i ∈ c.support, z i • i) + p • y, by
      dsimp only
      rw [hx, pow_succ, mul_smul, smul_add, add_assoc]⟩
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hstep
    (fun _ ↦ Set.range_nonempty _) (hcomp 0) fun n ↦ (hcomp n).isClosed
  refine ⟨P, fun n ↦ ?_⟩
  obtain ⟨y, hy⟩ := Set.mem_iInter.mp hP n
  -- Keep the coefficient errors and the correction term y in one finitely supported sum.
  have hdiv (i : X) : ∃ a : ℤ_[p], c i = r n i + (p ^ n) • a := by
    have h : c i - r n i ∈ RingHom.ker (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by rw [nsmul_eq_mul, Nat.cast_pow, ← ha, add_sub_cancel]⟩
  choose a ha using hdiv
  refine ⟨(∑ i ∈ c.support, Finsupp.single i (a i)) - Finsupp.single y 1, ?_⟩
  intro M _ _ f
  have he : (c.sum fun i b ↦ b • f i) =
      f (x n) + (p ^ n) • ∑ i ∈ c.support, a i • f i := by
    unfold x
    rw [Finsupp.sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ha i, add_smul, map_nsmul, Nat.cast_smul_eq_nsmul, smul_assoc]
  rw [← Finsupp.linearCombination_apply, map_sub, map_sum,
    Finsupp.linearCombination_single, one_smul, he, ← hy, map_add, map_nsmul, add_sub_add_left_eq_sub,
    smul_sub]
  simp only [Finsupp.linearCombination_single]

end Compact

section Logarithm

open AV Filter Topology

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {A : AbVar K}

private theorem norm_natCast_localField_lt_one (σ : K →+* ℂ_[p]) :
    ‖(p : localField p σ)‖ < 1 := by
  change ‖(p : ℂ_[p])‖ < 1
  exact EmbCp.norm_natCast_p_lt_one σ

private theorem log_localFieldEmb (σ : K →+* ℂ_[p]) (O : AV.OriginChart A)
    (u : O.Logarithm (EmbCp p σ)) (v : O.Logarithm (localField p σ))
    (P : A.Point (localField p σ)) :
    u.log (A.map (localFieldEmb p σ) P) = fun a => localFieldEmb p σ (v.log P a) := by
  let e := localFieldEmb p σ
  have he : Isometry e := isometry_subtype_coe
  apply (u.spec _).unique
  obtain ⟨x, hx, hlim⟩ := v.spec P
  have hzero (a : O.R) : e (O.atZero (localField p σ) a) = O.atZero (EmbCp p σ) a :=
    e.commutes (O.origin a)
  refine ⟨fun n => e.comp (x n), ?_, fun a => ⟨?_, ?_⟩⟩
  · filter_upwards [hx] with n hn
    rw [← O.toChart.map_point, hn, map_nsmul]
  · change Tendsto (fun n => e (x n a)) atTop (𝓝 (O.atZero (EmbCp p σ) a))
    rw [← hzero]
    exact (he.continuous.tendsto _).comp (hlim a).1
  · have ht := (he.continuous.tendsto (v.log P a)).comp (hlim a).2
    change Tendsto
      (fun n => e ((x n a - O.atZero (localField p σ) a) / (n.factorial : localField p σ)))
      atTop (𝓝 (e (v.log P a))) at ht
    simpa only [map_div₀, map_sub, map_natCast, hzero, AlgHom.comp_apply] using ht

variable [NumberField K]

/-- Logarithm coordinates are bounded on the local points (draft §5, `lem:kcost`). -/
theorem exists_bound_log_localField (σ : K →+* ℂ_[p]) (O : AV.OriginChart A)
    (u : O.Logarithm (EmbCp p σ)) (a : O.R) :
    ∃ B : ℝ, ∀ P : A.Point (localField p σ),
      ‖u.log (A.map (localFieldEmb p σ) P) a‖ ≤ B := by
  let : ProperSpace (localField p σ) := FiniteDimensional.proper ℚ_[p] (localField p σ)
  let : IsUltrametricDist (localField p σ) := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hp : p.Prime := Fact.out
  have hv := norm_natCast_localField_lt_one σ
  obtain ⟨v⟩ := O.exists_logarithm hp hv
  obtain ⟨B, hB⟩ := AV.Local.exists_bound_hasLog O hp hv a
  refine ⟨B, fun P => ?_⟩
  rw [log_localFieldEmb σ O u v P]
  exact hB P _ (v.spec P)

/-- Every local point in the kernel of the logarithm is torsion (draft §5, `lem:kcost`). -/
theorem exists_nsmul_eq_zero_of_log_localField_eq_zero
    (σ : K →+* ℂ_[p]) (O : AV.OriginChart A) (u : O.Logarithm (EmbCp p σ))
    (P : A.Point (localField p σ)) (h : u.log (A.map (localFieldEmb p σ) P) = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ m • P = 0 := by
  let L := localField p σ
  let : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hp : p.Prime := Fact.out
  have hv : ‖(p : L)‖ < 1 := norm_natCast_localField_lt_one σ
  obtain ⟨v⟩ := O.exists_logarithm hp hv
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := O.R)
  obtain ⟨r, hr, hker⟩ := AV.Local.exists_symBall_eq_zero_of_logOn_eq_zero hs hp hv v
  let _ := AV.Local.chartTopology O s L hs
  have := AV.Local.isTopologicalAddGroup_chartTopology (L := L) hs
  have := AV.Local.compactSpace_chartTopology (L := L) hs
  let H := AV.Local.symBallSubgroup O s L hr
  have : Finite (A.Point L ⧸ H) :=
    H.quotient_finite_of_isOpen (AV.Local.isOpen_symBall hs hr)
  have hz : v.log P = 0 := by
    rw [log_localFieldEmb σ O u v P] at h
    funext a
    apply (localFieldEmb p σ).injective
    change localFieldEmb p σ (v.log P a) = localFieldEmb p σ 0
    rw [map_zero]
    exact congrFun h a
  refine ⟨H.index, ?_, hker _ (H.nsmul_index_mem P) ?_⟩
  · rw [H.index_eq_card]
    exact Nat.card_pos.ne'
  · have hlog : AV.Local.logOn v s P = 0 := by
      exact funext fun a => congrFun hz a
    rw [map_nsmul, hlog, smul_zero]

end Logarithm

section Kummer

variable {k : Type} [Field k] [CharZero k] {A : AbVar k} {L : Type} [Field L] [Algebra k L]
  {p : ℕ} [Fact p.Prime]

/-- Draft §5, Lemma 5.3 (Kummer sequences). A point of Kummer class zero has a rational
`p^n`-division point at every level. -/
theorem exists_pow_nsmul_eq_of_kummer_eq_zero (P : A.Point L) (hP : kummer A L p P = 0) :
    ∀ n : ℕ, ∃ Q : A.Point L, (p ^ n) • Q = P := by
  let Q : kummerTowers A L p := ⟨_, divTower_mem P⟩
  have h : cocycleClass (continuous_tateRep A L p) (kummerCocycle Q) = 0 := hP
  obtain ⟨t, ht⟩ := coboundary_of_cocycleClass_eq_zero _ _ h
  intro n
  let R := Q.val n - (TateModule.proj n (t : TateMod A L p)).val
  have hR (σ : Field.absoluteGaloisGroup L) : A.act (K := L) σ R = R := by
    have hh := congrArg (fun u : tateRep A L p ↦
      (TateModule.proj n (u : TateMod A L p)).val) (ht σ)
    change A.act (K := L) σ (Q.val n) - Q.val n =
      A.act (K := L) σ (TateModule.proj n (t : TateMod A L p)).val -
        (TateModule.proj n (t : TateMod A L p)).val at hh
    dsimp only [R]
    rw [← sub_eq_zero, map_sub, sub_sub_sub_comm, hh, sub_self]
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨S, hS⟩ := A.descent R hR
  refine ⟨S, A.map_injective (toClosure k L) ?_⟩
  rw [map_nsmul, hS]
  change (p ^ n) • (Q.val n - (TateModule.proj n (t : TateMod A L p)).val) = A.toGeom L P
  rw [smul_sub, pow_smul_kummerTower, AddSubgroup.torsionBy.nsmul_iff.mp
    (TateModule.proj n (t : TateMod A L p)).property, sub_zero]
  rfl

/-- Draft §5, Lemma 5.3 (Kummer sequences). A class divisible by every power of `p`
vanishes, since its reductions at all finite levels vanish. -/
theorem eq_zero_of_forall_pow_nsmul_eq_tateRep_H1 (x : continuousCohomology 1 (tateRep A L p))
    (hx : ∀ n : ℕ, ∃ y : continuousCohomology 1 (tateRep A L p), (p ^ n) • y = x) : x = 0 := by
  apply LocalTate.eq_zero_of_forall_levelClass_eq_zero A L p x
  intro n
  obtain ⟨y, hy⟩ := hx n
  rw [← hy, map_nsmul]
  have h : ((p ^ n : ℕ) : ℤ) • 𝟙 (LocalTate.levelRep A L p n) = 0 := by
    apply TopRep.hom_ext
    refine DFunLike.ext _ _ fun (a : LocalTate.LevelPt A L p n) ↦ ?_
    change ((p ^ n : ℕ) : ℤ) • a = 0
    rw [natCast_zsmul]
    exact AddSubgroup.torsionBy.nsmul a
  rw [← natCast_zsmul, ← LocalTate.coeffMap_smul_id_apply, h]
  change (ContinuousCohomology.continuousCohomologyFunctor ℤ (Field.absoluteGaloisGroup L) 1).map
    (0 : LocalTate.levelRep A L p n ⟶ LocalTate.levelRep A L p n)
      (LocalTate.levelClass A L p n y) = 0
  rw [Functor.map_zero]
  rfl

end Kummer

section Comparison

open Filter
open scoped Topology

/-- The integral span of a bounded family in a normed extension of `ℚ_[p]` has no
nonzero element divisible by every power of `p` in that span. -/
theorem eq_zero_of_forall_p_pow_nsmul_finsupp_sum {p : ℕ} [Fact p.Prime]
    {I L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L] (f : I → L)
    (hb : ∃ B : ℝ, ∀ i, ‖f i‖ ≤ B) (x : L)
    (hx : ∀ n : ℕ, ∃ c : I →₀ ℤ_[p], (p ^ n) • (c.sum fun i a ↦ (a : ℚ_[p]) • f i) = x) :
    x = 0 := by
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  obtain ⟨B, hB⟩ := hb
  have hbound (n : ℕ) : ‖x‖ ≤ ‖(p : ℚ_[p])‖ ^ n * max B 0 := by
    obtain ⟨c, hc⟩ := hx n
    have hsum : ‖c.sum (fun i a ↦ (a : ℚ_[p]) • f i)‖ ≤ max B 0 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (le_max_right B 0) ?_
      intro i _
      calc
        ‖(c i : ℚ_[p]) • f i‖ ≤ ‖(c i : ℚ_[p])‖ * ‖f i‖ := norm_smul_le _ _
        _ ≤ 1 * ‖f i‖ := mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
        _ ≤ max B 0 := by simpa only [one_mul] using (hB i).trans (le_max_left B 0)
    rw [← hc, ← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow]
    refine (norm_smul_le _ _).trans ?_
    rw [norm_pow]
    exact mul_le_mul_of_nonneg_left hsum (pow_nonneg (norm_nonneg _) _)
  have hlim : Tendsto (fun n : ℕ ↦ ‖(p : ℚ_[p])‖ ^ n * max B 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p))).mul
        (tendsto_const_nhds (x := max B 0))
  exact norm_le_zero_iff.mp (ge_of_tendsto' hlim hbound)

open AV.Local

variable {K : Type} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime] {A : AbVar K}

/-- The local point from compactness represents both the Kummer and log combinations.
The error is divisible by every `p^n` in the respective span, hence is zero by
finite-level detection for cohomology and by boundedness for each coordinate of the log. -/
theorem exists_kummer_log_representative [NumberField K] (σ : K →+* ℂ_[p])
    (O : AV.OriginChart A) (u : O.Logarithm (EmbCp p σ)) (c : A.Point (localField p σ) →₀ ℤ_[p]) :
    ∃ P : A.Point (localField p σ),
      (c.sum fun y a ↦ a • kummer A (localField p σ) p y) = kummer A (localField p σ) p P ∧
      (c.sum fun y a ↦ (a : ℚ_[p]) • u.log (A.map (localFieldEmb p σ) y)) =
        u.log (A.map (localFieldEmb p σ) P) := by
  let L := localField p σ
  let : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let _ := pointTopology A L
  have := isTopologicalAddGroup_pointTopology A L
  have := t2Space_pointTopology A L
  have : CompactSpace (A.Point L) := compactSpace_chartTopology (L := L) (adjoin_pointGens A)
  obtain ⟨P, hP⟩ := exists_point_mod_p_pow c
  refine ⟨P, sub_eq_zero.mp ?_, ?_⟩
  · apply eq_zero_of_forall_pow_nsmul_eq_tateRep_H1
    intro n
    obtain ⟨d, hd⟩ := hP n
    exact ⟨_, hd (kummer A L p)⟩
  · funext a
    let f : A.Point L →+ ℂ_[p] :=
      (Pi.evalAddMonoidHom (fun _ : O.R ↦ EmbCp p σ) a).comp
        (u.log.comp (A.map (localFieldEmb p σ)))
    rw [Finsupp.sum, Finset.sum_apply]
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_p_pow_nsmul_finsupp_sum (p := p) f (exists_bound_log_localField σ O u a)
    intro n
    obtain ⟨d, hd⟩ := hP n
    let : Module ℤ_[p] ℂ_[p] := Module.compHom _ (algebraMap ℤ_[p] ℚ_[p])
    exact ⟨d, hd f⟩

/-- A point with vanishing local Kummer class has zero logarithm. Its log coordinates
are divisible by all powers of `p` in the bounded image of local points. -/
theorem log_eq_zero_of_kummer_eq_zero [NumberField K] (σ : K →+* ℂ_[p])
    (O : AV.OriginChart A) (u : O.Logarithm (EmbCp p σ)) (P : A.Point (localField p σ))
    (hP : kummer A (localField p σ) p P = 0) : u.log (A.map (localFieldEmb p σ) P) = 0 := by
  funext a
  let f : A.Point (localField p σ) →+ ℂ_[p] :=
    (Pi.evalAddMonoidHom (fun _ : O.R ↦ EmbCp p σ) a).comp (u.log.comp (A.map (localFieldEmb p σ)))
  change f P = 0
  apply eq_zero_of_forall_p_pow_nsmul_finsupp_sum (p := p) f (exists_bound_log_localField σ O u a)
  intro n
  obtain ⟨Q, hQ⟩ := exists_pow_nsmul_eq_of_kummer_eq_zero P hP n
  refine ⟨Finsupp.single Q 1, ?_⟩
  rw [Finsupp.sum_single_index (by simp), PadicInt.coe_one, one_smul, ← map_nsmul, hQ]

end Comparison

end SectionConjecture.Standard
