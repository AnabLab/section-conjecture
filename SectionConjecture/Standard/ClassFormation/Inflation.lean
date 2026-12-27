import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression

/-! Inflation–restriction on continuous degree-two cohomology. -/

namespace SectionConjecture.Standard.InflationRestriction

open TauCeti TauCeti.ContCohomology

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
private lemma d1_mem_B2 (f : C(G, M)) : d1 G M f ∈ B2 G M :=
  mem_B2_iff.mpr ⟨f, f.continuous, rfl⟩

private def subtractBoundary (z : Z2 G M) (f : C(G, M)) : Z2 G M :=
  z - ⟨d1 G M f, B2_le_Z2 G M (d1_mem_B2 f)⟩

private lemma subtractBoundary_apply (z : Z2 G M) (f : C(G, M)) (g h : G) :
    (subtractBoundary z f).1 (g, h) = z.1 (g, h) - (g • f h - f (g * h) + f g) := rfl

private lemma class_subtractBoundary (z : Z2 G M) (f : C(G, M)) :
    (subtractBoundary z f : H2 G M) = (z : H2 G M) := by
  let c : Z2 G M := ⟨d1 G M f, B2_le_Z2 G M (d1_mem_B2 f)⟩
  have hc : H2pi G M c = 0 := H2pi_eq_zero_iff.mpr (d1_mem_B2 f)
  change H2pi G M (z - c) = H2pi G M z
  rw [map_sub, hc, sub_zero]

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
private lemma covary_right {N : Subgroup G} (z : Z2 G M)
    (hz : ∀ (g : G) (n : N), z.1 (g, n) = 0) (g h : G) (n : N) :
    z.1 (g, h * n) = z.1 (g, h) := by
  have hh := (mem_Z2_iff.mp z.2).2 g h (n : G)
  simpa only [hz (g * h) n, hz h n, smul_zero, zero_add] using hh.symm

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
private lemma covary_right_quotient {N : Subgroup G} [N.Normal] (z : Z2 G M)
    (hz : ∀ (g : G) (n : N), z.1 (g, n) = 0) (g h h' : G)
    (he : (h : G ⧸ N) = h') : z.1 (g, h') = z.1 (g, h) := by
  let n : N := ⟨h⁻¹ * h', (QuotientGroup.eq_one_iff _).mp (by simp [he])⟩
  simpa only [n, Subgroup.coe_mk, mul_inv_cancel_left] using covary_right z hz g h n

set_option maxHeartbeats 400000 in
private theorem exists_descend_of_res_zero (U : OpenNormalSubgroup G)
    (hH1 : Subsingleton (H1 U.toSubgroup M)) (x : H2 G M)
    (hx : explicitRes2 G M U.toSubgroup x = 0) :
    ∃ y : H2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M),
      explicitInfl2 G M U.toSubgroup y = x := by
  classical
  let N := U.toSubgroup
  let : N.Normal := U.isNormal'
  let : DiscreteTopology (G ⧸ N) := inferInstanceAs (DiscreteTopology (G ⧸ U.toOpenSubgroup.toSubgroup))
  let π := ContinuousMonoidHom.quotientMk N
  have hπN (n : N) : π n = 1 := (QuotientGroup.eq_one_iff _).mpr n.2
  obtain ⟨s₀, hs₀⟩ := Function.Surjective.hasRightInverse (QuotientGroup.mk'_surjective N)
  let s (q : G ⧸ N) : G := if q = 1 then 1 else s₀ q
  have hs (q : G ⧸ N) : π (s q) = q := by
    change QuotientGroup.mk' N (s q) = q
    by_cases h : q = 1
    · simp [s, h]
    · simpa only [s, ite_eq_right h] using hs₀ q
  have hs₁ : s 1 = 1 := by simp [s]
  have hsec : Continuous s := continuous_of_discreteTopology
  let tail (g : G) : N :=
    ⟨(s (π g))⁻¹ * g, (QuotientGroup.eq_one_iff _).mp (by
      change π ((s (π g))⁻¹ * g) = 1
      rw [map_mul, map_inv, hs, inv_mul_cancel])⟩
  have htail : Continuous tail := by
    exact ((hsec.comp π.continuous).inv.mul continuous_id).subtype_mk _
  have s_tail (g : G) : s (π g) * (tail g : G) = g := by simp [tail]
  have tail_N (n : N) : tail n = n := by
    apply Subtype.ext
    change (s (π n))⁻¹ * n = (n : G)
    rw [hπN, hs₁, inv_one, one_mul]
  have tail_mul (g : G) (n : N) : tail (g * n) = tail g * n := by
    apply Subtype.ext
    change (s (π (g * n)))⁻¹ * (g * n) = ((s (π g))⁻¹ * g) * n
    rw [map_mul, hπN, mul_one, mul_assoc]
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    rw [explicitRes2_mk, H2pi_eq_zero_iff, mem_B2_iff'] at hx
    obtain ⟨b, hb, hbr⟩ := hx
    have hbr' (n n' : N) : n • b n' - b (n * n') + b n = z.1 (n, n') := by
      have hh := hbr n n'
      rw [cocyclesMap2_apply] at hh
      exact hh
    let b₀ : C(G, M) := ⟨b ∘ tail, hb.comp htail⟩
    let z₀ := subtractBoundary z b₀
    have hz₀ (n n' : N) : z₀.1 (n, n') = 0 := by
      rw [subtractBoundary_apply]
      change z.1 (n, n') - (n • b (tail n') - b (tail (↑(n * n') : G)) + b (tail n)) = 0
      rw [tail_N, tail_N, tail_N, hbr', sub_self]
    let b₁ : C(G, M) :=
      ⟨fun g ↦ -z₀.1 (s (π g), tail g), by
        exact ((mem_Z2_iff.mp z₀.2).1.comp
          ((hsec.comp π.continuous).prodMk
            (continuous_subtype_val.comp htail))).neg⟩
    have hb₁N (n : N) : b₁ n = 0 := by
      change -z₀.1 (s (π n), tail n) = 0
      rw [hπN, hs₁, tail_N, show z₀.1 (1, n) = 0 from hz₀ 1 n, neg_zero]
    let z₁ := subtractBoundary z₀ b₁
    have hz₁ (g : G) (n : N) : z₁.1 (g, n) = 0 := by
      have hh := (mem_Z2_iff.mp z₀.2).2 (s (π g)) (tail g : G) (n : G)
      rw [s_tail, hz₀ (tail g) n, smul_zero, zero_add] at hh
      rw [subtractBoundary_apply, hb₁N, smul_zero]
      change z₀.1 (g, n) - (0 - -z₀.1 (s (π (g * n)), tail (g * n)) +
        -z₀.1 (s (π g), tail g)) = 0
      rw [map_mul, hπN, mul_one, tail_mul]
      change z₀.1 (g, n) - (0 - -z₀.1 (s (π g), (tail g : G) * n) +
        -z₀.1 (s (π g), tail g)) = 0
      rw [← hh]
      abel
    have cocycle_left (g : G) : ∃ a : M, ∀ n : N, n • a - a = z₁.1 (n, g) := by
      let c : Z1 N M := ⟨fun n ↦ z₁.1 (n, g), mem_Z1_iff.mpr ⟨
        (mem_Z2_iff.mp z₁.2).1.comp (continuous_subtype_val.prodMk continuous_const),
        fun n n' ↦ ?_⟩⟩
      · exact mem_B1_iff.mp (H1pi_eq_zero_iff.mp (hH1.elim (c : H1 N M) 0))
      · change z₁.1 ((n : G) * n', g) = (n : G) • z₁.1 (n', g) + z₁.1 (n, g)
        have hh := (mem_Z2_iff.mp z₁.2).2 (n : G) (n' : G) g
        rw [hz₁ (n : G) n', add_zero] at hh
        rw [covary_right_quotient z₁ hz₁ (n : G) g ((n' : G) * g) (by
          change π g = π ((n' : G) * g)
          rw [map_mul, hπN, one_mul])] at hh
        exact hh
    choose a ha using fun q : G ⧸ N ↦ cocycle_left (s q)
    let e (q : G ⧸ N) : M := if q = 1 then 0 else a q
    have he (n : N) (g : G) : n • e (π g) - e (π g) = z₁.1 (n, g) := by
      by_cases hg : π g = 1
      · simp only [e, hg, ite_eq_left rfl, smul_zero, sub_zero]
        exact (hz₁ (n : G) ⟨g, (QuotientGroup.eq_one_iff g).mp hg⟩).symm
      · have heq : e (π g) = a (π g) := ite_eq_right hg
        rw [heq, ha]
        exact covary_right_quotient z₁ hz₁ (n : G) g (s (π g)) (hs _).symm
    let b₂ : C(G, M) := ⟨e ∘ π, continuous_of_discreteTopology.comp π.continuous⟩
    have hb₂N (n : N) : b₂ n = 0 := by
      change e (π n) = 0
      simp [e, hπN]
    let z₂ := subtractBoundary z₁ b₂
    have hz₂R (g : G) (n : N) : z₂.1 (g, n) = 0 := by
      rw [subtractBoundary_apply, hz₁, hb₂N, smul_zero]
      change 0 - (0 - e (π (g * n)) + e (π g)) = 0
      simp only [map_mul, hπN, mul_one, zero_sub, neg_add_cancel, sub_zero]
    have hz₂L (n : N) (g : G) : z₂.1 (n, g) = 0 := by
      rw [subtractBoundary_apply, hb₂N, add_zero]
      change z₁.1 (n, g) - (n • e (π g) - e (π ((n : G) * g))) = 0
      rw [map_mul, hπN, one_mul, he, sub_self]
    have hfirst (g h : G) (n : N) : z₂.1 (g * n, h) = z₂.1 (g, h) := by
      have hh := (mem_Z2_iff.mp z₂.2).2 g (n : G) h
      rw [hz₂R g n, hz₂L n h, smul_zero, zero_add, add_zero] at hh
      refine hh.trans (covary_right_quotient z₂ hz₂R g h ((n : G) * h) ?_)
      change π h = π ((n : G) * h)
      rw [map_mul, hπN, one_mul]
    have hfixed (n : N) (g h : G) : n • z₂.1 (g, h) = z₂.1 (g, h) := by
      let n' : N := ⟨g⁻¹ * n * g, (QuotientGroup.eq_one_iff _).mp (by
        change π (g⁻¹ * n * g) = 1
        rw [map_mul, map_mul, map_inv, hπN, mul_one, inv_mul_cancel])⟩
      have hng : (n : G) * g = g * (n' : G) := by simp [n', ← mul_assoc]
      have hh := (mem_Z2_iff.mp z₂.2).2 (n : G) g h
      rw [hz₂L n g, hz₂L n (g * h), add_zero, add_zero, hng, hfirst g h n'] at hh
      exact hh.symm
    have hright (g h : G) (n n' : N) : z₂.1 (g * n, h * n') = z₂.1 (g, h) :=
      (hfirst g (h * n') n).trans (covary_right z₂ hz₂R g h n')
    refine ⟨descendZ2 z₂ hright hfixed, (explicitInfl2_descendZ2 z₂ hright hfixed).trans ?_⟩
    exact (class_subtractBoundary z₁ b₂).trans
      ((class_subtractBoundary z₀ b₁).trans (class_subtractBoundary z b₀))

/-- The kernel of restriction in degree two is the image of inflation when the open
normal subgroup has vanishing first cohomology. This is the degree-two part of the
inflation–restriction sequence used in Milne, *Arithmetic Duality Theorems*, I.1.8. -/
theorem explicitInfl2_range_eq_ker (U : OpenNormalSubgroup G)
    (h : Subsingleton (H1 U.toSubgroup M)) :
    (explicitInfl2 G M U.toSubgroup).range = (explicitRes2 G M U.toSubgroup).ker := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun (explicitRes2_comp_explicitInfl2 G M U.toSubgroup) y
  · exact exists_descend_of_res_zero U h x

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Inflation identifies the degree-two cohomology of the quotient with the kernel
of restriction, under vanishing of degree one on the open normal subgroup. -/
noncomputable def explicitInfRes2Equiv (U : OpenNormalSubgroup G)
    (h : Subsingleton (H1 U.toSubgroup M)) :
    H2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M) ≃+
      (explicitRes2 G M U.toSubgroup).ker := by
  letI : Subsingleton (H1 U.toSubgroup M) := h
  have : Subsingleton (H1ConjInvariants G M U.toSubgroup) := inferInstance
  let f := (explicitInfl2 G M U.toSubgroup).codRestrict (explicitRes2 G M U.toSubgroup).ker
    (fun y ↦ DFunLike.congr_fun (explicitRes2_comp_explicitInfl2 G M U.toSubgroup) y)
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · exact fun a b hab ↦ explicitInfl2_injective_of_subsingleton G M U.toSubgroup
      U.toOpenSubgroup.isClosed (congrArg Subtype.val hab)
  · intro x
    obtain ⟨y, hy⟩ := exists_descend_of_res_zero U h x.1 x.2
    exact ⟨y, Subtype.ext hy⟩

/-- The forward map of `explicitInfRes2Equiv` is inflation. -/
@[simp] theorem explicitInfRes2Equiv_apply_coe (U : OpenNormalSubgroup G)
    (h : Subsingleton (H1 U.toSubgroup M))
    (y : H2 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M)) :
    (explicitInfRes2Equiv U h y : H2 G M) = explicitInfl2 G M U.toSubgroup y := rfl

end SectionConjecture.Standard.InflationRestriction
