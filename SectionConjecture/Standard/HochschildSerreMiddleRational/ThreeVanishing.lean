import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Ultra.Pi
import SectionConjecture.Foundations.HochschildSerreSurjective
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup

/-!
# Vanishing of `H³` for `ℚ_p`-representations of a group with `cd_p ≤ 2`

Let `Q` be a profinite group with `cd_p Q ≤ 2` and `V` a finite dimensional continuous
`ℚ_p`-representation of `Q`. Then every continuous inhomogeneous three-cocycle `Q³ → V` is the
coboundary of a continuous two-cochain (`exists_continuous_coboundaryTwo_eq_of_padic`), that is
`H³(Q, V) = 0` (J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976),
257–274, §2).

The proof is by successive approximation. The vectors whose orbit stays in the unit ball form an
open bounded `Q`-stable subgroup `T` of `V`. After scaling by a power of `p`, the cocycle has
values in `T`. As `H³(Q, T / p T) = 0`, a cocycle `z` with values in `T` is `d b + p z'` for a
continuous `b : Q² → T` and a cocycle `z' : Q³ → T` (`exists_coboundaryTwo_add_smul`). Iterating,
`z = d (∑ pᵏ bₖ)`, and the series converges uniformly.
-/

namespace SectionConjecture.Standard

open TauCeti SectionConjecture.Foundations.HochschildSerre

section Step

/-- A distributive action commutes with multiples. -/
private theorem smul_nsmul_comm {Q T : Type*} [Monoid Q] [AddCommGroup T] [DistribMulAction Q T]
    (g : Q) (n : ℕ) (t : T) : g • n • t = n • g • t :=
  map_nsmul (DistribSMul.toAddMonoidHom T g) n t

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  {p : ℕ} {T : Type} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DistribMulAction Q T] [ContinuousSMul Q T]

/-- **One step of the approximation.** If `cd_p Q ≤ 2` and multiplication by `p` on the
topological `Q`-module `T` is an open embedding, a continuous three-cocycle `z` with values in `T`
is `d b + p z'` for a continuous two-cochain `b` and a continuous three-cocycle `z'`. -/
theorem exists_coboundaryTwo_add_smul (hcd : CohomologicalDimensionLE.{0} p Q 2)
    (hp : Topology.IsOpenEmbedding fun t : T ↦ p • t)
    (z : Q × Q × Q → T) (hz : Continuous z)
    (hc : ∀ g h k l : Q, g • z (h, k, l) - z (g * h, k, l) + z (g, h * k, l) -
      z (g, h, k * l) + z (g, h, k) = 0) :
    ∃ (b : Q × Q → T) (w : Q × Q × Q → T), Continuous b ∧ Continuous w ∧
      (∀ g h k l : Q, g • w (h, k, l) - w (g * h, k, l) + w (g, h * k, l) -
        w (g, h, k * l) + w (g, h, k) = 0) ∧
      ∀ g h k, z (g, h, k) = coboundaryTwo b g h k + p • w (g, h, k) := by
  let P : AddSubgroup T := (nsmulAddMonoidHom p : T →+ T).range
  have hPo : IsOpen (P : Set T) := hp.isOpen_range
  have hP : ∀ g : Q, ∀ x ∈ P, g • x ∈ P := by
    rintro g _ ⟨t, rfl⟩
    exact ⟨g • t, (smul_nsmul_comm g p t).symm⟩
  let := P.quotientDistribMulAction hP
  have : ContinuousSMul Q (T ⧸ P) := P.quotientDistribMulAction_continuousSMul hP
  have : DiscreteTopology (T ⧸ P) := QuotientAddGroup.discreteTopology hPo
  have hmk (g : Q) (t : T) : ((g • t : T) : T ⧸ P) = g • (t : T ⧸ P) :=
    (P.quotientDistribMulAction_smul_mk hP g t).symm
  have htor : IsPPrimaryTorsion p (T ⧸ P) := isPPrimaryTorsion_iff.2 fun a ↦ ⟨1, by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
    rw [pow_one, ← QuotientAddGroup.mk_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨t, rfl⟩⟩
  obtain ⟨β, hβc, hβ⟩ := exists_continuous_d2_eq (hcd (T ⧸ P) htor 3 (by norm_num))
    (fun x ↦ ((z x : T) : T ⧸ P)) (QuotientAddGroup.continuous_mk.comp hz) fun g h k l ↦ by
      have := congrArg (QuotientAddGroup.mk : T → T ⧸ P) (hc g h k l)
      simpa only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, hmk,
        QuotientAddGroup.mk_zero] using this
  let b : Q × Q → T := fun x ↦ (β x).out
  have hb : Continuous b := (continuous_of_discreteTopology (f := fun a : T ⧸ P ↦ a.out)).comp hβc
  have hbβ (x : Q × Q) : ((b x : T) : T ⧸ P) = β x := QuotientAddGroup.out_eq' _
  have hw (x : Q × Q × Q) : ∃ w : T, p • w = z x - coboundaryTwo b x.1 x.2.1 x.2.2 := by
    have : ((z x - coboundaryTwo b x.1 x.2.1 x.2.2 : T) : T ⧸ P) = 0 := by
      simp only [coboundaryTwo, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, hmk, hbβ,
        hβ, Prod.mk.eta, sub_self]
    exact (QuotientAddGroup.eq_zero_iff _).1 this
  choose w hw using hw
  refine ⟨b, w, hb, ?_, fun g h k l ↦ ?_, fun g h k ↦ ?_⟩
  · rw [hp.isInducing.continuous_iff]
    refine (hz.sub ?_).congr fun x ↦ (hw x).symm
    simp only [coboundaryTwo]
    fun_prop
  · apply hp.injective
    have h1 := coboundaryTwo_cocycle b g h k l
    have h2 := hc g h k l
    simp only [smul_zero, smul_add, smul_sub, ← smul_nsmul_comm g, hw]
    linear_combination (norm := abel) h2 - h1
  · rw [hw]
    abel

/-- **Iterated approximation.** -/
theorem exists_seq_coboundaryTwo (hcd : CohomologicalDimensionLE.{0} p Q 2)
    (hp : Topology.IsOpenEmbedding fun t : T ↦ p • t)
    (z : Q × Q × Q → T) (hz : Continuous z)
    (hc : ∀ g h k l : Q, g • z (h, k, l) - z (g * h, k, l) + z (g, h * k, l) -
      z (g, h, k * l) + z (g, h, k) = 0) :
    ∃ b : ℕ → Q × Q → T, (∀ n, Continuous (b n)) ∧ ∀ (n : ℕ) (g h k : Q), ∃ t : T,
      z (g, h, k) = coboundaryTwo (fun x ↦ ∑ i ∈ Finset.range n, p ^ i • b i x) g h k +
        p ^ n • t := by
  let S := {z : Q × Q × Q → T // Continuous z ∧ ∀ g h k l : Q, g • z (h, k, l) -
    z (g * h, k, l) + z (g, h * k, l) - z (g, h, k * l) + z (g, h, k) = 0}
  have H (s : S) := exists_coboundaryTwo_add_smul hcd hp s.1 s.2.1 s.2.2
  choose b w hb hw hwc hbw using H
  let Z : ℕ → S := Nat.rec ⟨z, hz, hc⟩ fun _ s ↦ ⟨w s, hw s, hwc s⟩
  refine ⟨fun n ↦ b (Z n), fun n ↦ hb _, fun n g h k ↦ ⟨(Z n).1 (g, h, k), ?_⟩⟩
  induction n with
  | zero => simp [coboundaryTwo, Z]
  | succ n ih =>
    have hs := hbw (Z n) g h k
    rw [ih, hs]
    change _ = _ + p ^ (n + 1) • w (Z n) (g, h, k)
    simp only [coboundaryTwo, Finset.sum_range_succ, smul_add, smul_sub, pow_succ, mul_smul,
      smul_nsmul_comm g]
    abel

end Step

section Padic

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] {V : Type} [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V] [T2Space V] [FiniteDimensional ℚ_[p] V]
  [DistribMulAction Q V] [SMulCommClass Q ℚ_[p] V] [ContinuousSMul Q V]

/-- **`H³(Q, V) = 0`** for a finite dimensional continuous `ℚ_p`-representation `V` of a profinite
group `Q` with `cd_p Q ≤ 2`, in inhomogeneous cochains. -/
theorem exists_continuous_coboundaryTwo_eq_of_padic (hcd : CohomologicalDimensionLE.{0} p Q 2)
    (z : Q × Q × Q → V) (hz : Continuous z)
    (hc : ∀ g h k l : Q, g • z (h, k, l) - z (g * h, k, l) + z (g, h * k, l) -
      z (g, h, k * l) + z (g, h, k) = 0) :
    ∃ b : Q × Q → V, Continuous b ∧ ∀ g h k, coboundaryTwo b g h k = z (g, h, k) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let φ : V ≃L[ℚ_[p]] (Fin (Module.finrank ℚ_[p] V) → ℚ_[p]) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  -- the stable lattice
  let B : Set V := φ ⁻¹' Metric.closedBall 0 1
  have hBo : IsOpen B := (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage φ.continuous
  let T : AddSubgroup V :=
    { carrier := {v | ∀ g : Q, ‖φ (g • v)‖ ≤ 1}
      add_mem' := fun {a b} ha hb g ↦ by
        rw [smul_add, map_add]
        exact (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le (ha g) (hb g))
      zero_mem' := fun g ↦ by simp
      neg_mem' := fun {a} ha g ↦ by simpa using ha g }
  have hTo : IsOpen (T : Set V) := by
    let F : V → C(Q, V) := ContinuousMap.curry ⟨fun x : V × Q ↦ x.2 • x.1, by fun_prop⟩
    have hF : Continuous F := (ContinuousMap.curry _).continuous
    convert (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hBo).preimage hF using 1
    ext v
    refine forall_congr' fun g ↦ ?_
    simp [F, B]
  have hTs : ∀ g : Q, ∀ x ∈ T, g • x ∈ T := fun g x hx h ↦ by
    rw [smul_smul]; exact hx _
  let := T.restrictDistribMulAction hTs
  have : ContinuousSMul Q T := T.restrictDistribMulAction_continuousSMul hTs
  have hTsm (g : Q) (t : T) : ((g • t : T) : V) = g • (t : V) := rfl
  have hns (n : ℕ) (v : V) : p ^ n • v = (p : ℚ_[p]) ^ n • v := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow]
  have hpV : Topology.IsOpenEmbedding fun v : V ↦ p • v := by
    have : (fun v : V ↦ p • v) = Homeomorph.smulOfNeZero (p : ℚ_[p]) hp0 := by
      funext v
      exact (Nat.cast_smul_eq_nsmul ℚ_[p] p v).symm
    rw [this]
    exact (Homeomorph.smulOfNeZero _ hp0).isOpenEmbedding
  have hpT : Topology.IsOpenEmbedding fun t : T ↦ p • t :=
    Topology.IsOpenEmbedding.of_comp _ hTo.isOpenEmbedding_subtypeVal
      (hpV.comp hTo.isOpenEmbedding_subtypeVal :)
  have hnp : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hpow (v : V) : Filter.Tendsto (fun n : ℕ ↦ (p : ℚ_[p]) ^ n • v) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnp).smul_const v
  -- cocycles with values in the lattice
  have key : ∀ y : Q × Q × Q → T, Continuous y → (∀ g h k l : Q, g • y (h, k, l) -
      y (g * h, k, l) + y (g, h * k, l) - y (g, h, k * l) + y (g, h, k) = 0) →
      ∃ b : Q × Q → V, Continuous b ∧ ∀ g h k, coboundaryTwo b g h k = y (g, h, k) := by
    intro y hy hyc
    obtain ⟨b, hb, hby⟩ := exists_seq_coboundaryTwo hcd hpT y hy hyc
    have hT1 (t : T) : ‖φ t‖ ≤ 1 := by simpa using t.2 1
    have hbd (n : ℕ) (x : Q × Q) :
        ‖(p : ℚ_[p]) ^ n • φ (b n x)‖ ≤ ‖(p : ℚ_[p])‖ ^ n := by
      rw [norm_smul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (hT1 _)
    have hsum : Summable fun n : ℕ ↦ ‖(p : ℚ_[p])‖ ^ n :=
      summable_geometric_of_lt_one (norm_nonneg _) hnp
    let β : Q × Q → V := fun x ↦ φ.symm (∑' n, (p : ℚ_[p]) ^ n • φ (b n x))
    have hβ : Continuous β := φ.symm.continuous.comp (continuous_tsum (fun n ↦
      (φ.continuous.comp (continuous_subtype_val.comp (hb n))).fun_const_smul _) hsum hbd)
    have hlim (x : Q × Q) : Filter.Tendsto (fun n ↦ ((∑ i ∈ Finset.range n, p ^ i • b i x : T) : V))
        Filter.atTop (nhds (β x)) := by
      have h := (Summable.of_norm_bounded hsum fun n ↦ hbd n x).hasSum.tendsto_sum_nat
      refine ((φ.symm.continuous.tendsto _).comp h).congr fun n ↦ ?_
      rw [Function.comp_apply, map_sum, AddSubgroup.val_finsetSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← map_smul φ, φ.symm_apply_apply, AddSubgroup.coe_nsmul, hns]
    refine ⟨β, hβ, fun g h k ↦ ?_⟩
    have h1 : Filter.Tendsto (fun n ↦ ((coboundaryTwo (fun x ↦ ∑ i ∈ Finset.range n,
        p ^ i • b i x) g h k : T) : V)) Filter.atTop (nhds (coboundaryTwo β g h k)) :=
      ((((hlim _).const_smul g).sub (hlim _)).add (hlim _)).sub (hlim _)
    refine tendsto_nhds_unique h1 ?_
    choose t ht using fun n ↦ hby n g h k
    have h2 (n : ℕ) : ((coboundaryTwo (fun x ↦ ∑ i ∈ Finset.range n, p ^ i • b i x) g h k : T) :
        V) = (y (g, h, k) : V) - (p : ℚ_[p]) ^ n • (t n : V) := by
      have := congrArg (Subtype.val : T → V) (ht n)
      rw [this, AddSubgroup.coe_add, AddSubgroup.coe_nsmul, hns, add_sub_cancel_right]
    simp only [h2]
    have h3 : Filter.Tendsto (fun n ↦ (p : ℚ_[p]) ^ n • (t n : V)) Filter.atTop (nhds 0) := by
      have : Filter.Tendsto (fun n ↦ (p : ℚ_[p]) ^ n • φ (t n)) Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm (fun n ↦ ?_)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hnp)
        rw [norm_smul, norm_pow]
        exact mul_le_of_le_one_right (by positivity) (hT1 _)
      have := (φ.symm.continuous.tendsto _).comp this
      simpa [Function.comp_def] using this
    simpa using h3.const_sub (y (g, h, k) : V)
  -- scaling
  obtain ⟨a, ha⟩ : ∃ a : ℕ, ∀ x, (p : ℚ_[p]) ^ a • z x ∈ T := by
    have hcov : (Set.univ : Set (Q × Q × Q)) ⊆
        ⋃ a : ℕ, (fun x ↦ (p : ℚ_[p]) ^ a • z x) ⁻¹' (T : Set V) := fun x _ ↦ by
      obtain ⟨a, ha⟩ := ((hpow (z x)).eventually (hTo.mem_nhds T.zero_mem)).exists
      exact Set.mem_iUnion.2 ⟨a, ha⟩
    have hmono : Monotone fun a : ℕ ↦ (fun x ↦ (p : ℚ_[p]) ^ a • z x) ⁻¹' (T : Set V) := by
      refine monotone_nat_of_le_succ fun a x hx ↦ ?_
      change (p : ℚ_[p]) ^ (a + 1) • z x ∈ T
      rw [pow_succ', mul_smul, Nat.cast_smul_eq_nsmul]
      exact T.nsmul_mem hx p
    obtain ⟨a, ha⟩ := isCompact_univ.elim_directed_cover _
      (fun a ↦ hTo.preimage (hz.const_smul _)) hcov hmono.directed_le
    exact ⟨a, fun x ↦ ha (Set.mem_univ x)⟩
  obtain ⟨b, hb, hbz⟩ := key (fun x ↦ ⟨_, ha x⟩) (by fun_prop) fun g h k l ↦ by
    apply Subtype.ext
    have := congrArg ((p : ℚ_[p]) ^ a • ·) (hc g h k l)
    simp only [smul_add, smul_sub, smul_zero, ← smul_comm g] at this
    exact this
  refine ⟨fun x ↦ ((p : ℚ_[p]) ^ a)⁻¹ • b x, hb.const_smul _, fun g h k ↦ ?_⟩
  have := congrArg (((p : ℚ_[p]) ^ a)⁻¹ • ·) (hbz g h k)
  simp only [inv_smul_smul₀ (pow_ne_zero a hp0)] at this
  rw [← this]
  simp only [coboundaryTwo, smul_add, smul_sub, smul_comm g]

end Padic

end SectionConjecture.Standard
