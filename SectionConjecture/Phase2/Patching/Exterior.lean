import SectionConjecture.Phase2.Patching.Circle
import SectionConjecture.Phase2.Patching.Normality
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Evaluation at an exterior point

Evaluate the patched cover of §3 (`prop:patching`) of *The p-adic section conjecture* at a point
of rank one where `|h| ≤ 1`, with values in a completed residue field. There the patched cover is
the pullback of the given cover `E / X`, so the functions on that cover can be evaluated too.
-/

namespace SectionConjecture.Phase2

open Standard
open scoped TensorProduct Topology NNReal

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section RealNorm

variable {H Γ : Type} [Field H] [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ] [Valued H Γ]

/-- A valuation of rank one is equivalent to a real absolute value with a given value at `ϖ`, which
defines the same topology. -/
theorem exists_real_norm {ϖ : H} (h0 : ϖ ≠ 0) (h1 : Valued.v ϖ < (1 : Γ)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    ∃ ν : MulRingSeminorm H, IsNonarchimedean ν ∧ ν ϖ = ρ ∧
      (∀ x y : H, ν x ≤ ν y ↔ (Valued.v x : Γ) ≤ Valued.v y) ∧
      ∀ s : Set H, s ∈ 𝓝 0 ↔ ∃ ε > 0, ∀ x, ν x < ε → x ∈ s := by
  let v : Valuation H Γ := Valued.v
  have hv0 : v ϖ ≠ 0 := v.ne_zero_iff.mpr h0
  have : v.IsNontrivial := ⟨⟨ϖ, hv0, h1.ne⟩⟩
  obtain ⟨hr⟩ := (Valuation.nonempty_rankOne_iff_mulArchimedean (v := v)).mpr inferInstance
  let f := Valuation.RankOne.hom v
  have hf : StrictMono f := Valuation.RankOne.strictMono v
  let g (x : H) : ℝ≥0 := f (v.restrict x)
  have hg (x y : H) : g x ≤ g y ↔ v x ≤ v y := by
    rw [hf.le_iff_le]
    exact v.restrict_le_iff
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 1 := by simp [g]
  have hgm (x y : H) : g (x * y) = g x * g y := by simp [g]
  have hga (x y : H) : g (x + y) ≤ max (g x) (g y) := by
    rcases le_total (v x) (v y) with h | h
    · exact ((hg _ _).mpr ((v.map_add x y).trans (max_le h le_rfl))).trans (le_max_right _ _)
    · exact ((hg _ _).mpr ((v.map_add x y).trans (max_le le_rfl h))).trans (le_max_left _ _)
  have hgϖ0 : 0 < g ϖ := by
    rw [← hg0, ← not_le, hg, map_zero, le_zero_iff]
    exact hv0
  have hgϖ1 : g ϖ < 1 := by
    rw [← hg1, ← not_le, hg, map_one, not_le]
    exact h1
  -- Normalize at `ϖ`.
  let c : ℝ := Real.log ρ / Real.log (g ϖ)
  have hlog : Real.log (g ϖ) < 0 := Real.log_neg hgϖ0 hgϖ1
  have hc : 0 < c := div_pos_of_neg_of_neg (Real.log_neg hρ0 hρ1) hlog
  let ν : MulRingSeminorm H :=
    { toFun := fun x ↦ ((g x ^ c : ℝ≥0) : ℝ)
      map_zero' := by rw [hg0, NNReal.zero_rpow hc.ne', NNReal.coe_zero]
      map_one' := by rw [hg1, NNReal.one_rpow, NNReal.coe_one]
      map_mul' := fun x y ↦ by rw [hgm, NNReal.mul_rpow, NNReal.coe_mul]
      add_le' := fun x y ↦ by
        rw [← NNReal.coe_add, NNReal.coe_le_coe]
        refine (NNReal.rpow_le_rpow (hga x y) hc.le).trans ?_
        rcases max_choice (g x) (g y) with h | h <;> rw [h]
        exacts [le_self_add, le_add_self]
      neg' := fun x ↦ by simp [g] }
  have hν (x : H) : ν x = ((g x ^ c : ℝ≥0) : ℝ) := rfl
  have hle (x y : H) : ν x ≤ ν y ↔ v x ≤ v y := by
    rw [hν, hν, NNReal.coe_le_coe, NNReal.rpow_le_rpow_iff hc, hg]
  have hνϖ : ν ϖ = ρ := by
    rw [hν, NNReal.coe_rpow, Real.rpow_def_of_pos (by exact_mod_cast hgϖ0),
      mul_div_cancel₀ _ hlog.ne, Real.exp_log hρ0]
  refine ⟨ν, fun x y ↦ ?_, hνϖ, hle, fun s ↦ ?_⟩
  · rcases le_total (v x) (v y) with h | h
    · exact ((hle _ _).mpr ((v.map_add x y).trans (max_le h le_rfl))).trans (le_max_right _ _)
    · exact ((hle _ _).mpr ((v.map_add x y).trans (max_le le_rfl h))).trans (le_max_left _ _)
  · rw [Valued.mem_nhds_zero]
    constructor
    · rintro ⟨γ, hγ⟩
      obtain ⟨n, hn⟩ := exists_pow_lt₀ (a := v.restrict ϖ) (by
        rw [← map_one v.restrict]
        exact lt_of_not_ge fun h ↦ h1.not_ge (by
          have := v.restrict_le_iff.mp h
          rwa [map_one] at this)) γ
      refine ⟨ρ ^ n, pow_pos hρ0 n, fun x hx ↦ hγ ?_⟩
      rw [← hνϖ, ← map_pow, ← not_le, hle, not_le] at hx
      refine lt_of_le_of_lt (v.restrict_le_iff.mpr hx.le) ?_
      rwa [map_pow]
    · rintro ⟨ε, hε, h⟩
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ1
      refine ⟨Units.mk0 (v.restrict (ϖ ^ n)) ?_, fun x hx ↦ h x ?_⟩
      · rw [map_pow]
        exact pow_ne_zero _ (by simpa using h0)
      · have h2 : v x ≤ v (ϖ ^ n) := v.restrict_le_iff.mp hx.le
        rw [← hle, map_pow, hνϖ] at h2
        exact h2.trans_lt hn

end RealNorm

/-- Two real numbers whose powers compare in the same way with the powers of `ρ < 1` are equal. -/
theorem eq_of_pow_le_iff {ρ a b : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ (m : ℕ) (n : ℤ), a ^ m ≤ ρ ^ n ↔ b ^ m ≤ ρ ^ n) : a = b := by
  have key {a b : ℝ} (ha : 0 ≤ a) (h : ∀ (m : ℕ) (n : ℤ), a ^ m ≤ ρ ^ n → b ^ m ≤ ρ ^ n) :
      b ≤ a := by
    by_contra hab
    rw [not_le] at hab
    have hb : 0 < b := ha.trans_lt hab
    rcases ha.eq_or_lt with rfl | ha
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hb h1
      have := h 1 n (by simpa using (zpow_pos h0 (n : ℤ)).le)
      rw [pow_one, zpow_natCast] at this
      exact this.not_gt hn
    · obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ρ⁻¹ ((one_lt_div ha).mpr hab)
      rw [div_pow, lt_div_iff₀ (pow_pos ha m)] at hm
      obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (pow_pos ha m) (one_lt_inv_iff₀.mpr ⟨h0, h1⟩)
      have h2 := h m (-(n + 1)) (by rwa [zpow_neg, ← inv_zpow])
      rw [zpow_neg, ← inv_zpow, zpow_add_one₀ (inv_ne_zero h0.ne'), mul_comm] at h2
      have h3 : ρ⁻¹ * ρ⁻¹ ^ n < ρ⁻¹ * a ^ m := mul_lt_mul_of_pos_left hn1 (inv_pos.mpr h0)
      linarith
  exact le_antisymm (key hb fun m n ↦ (h m n).mpr) (key ha fun m n ↦ (h m n).mp)

/-- **Evaluation at an exterior point.** -/
theorem exists_exterior_evaluation {K C X D M E N N' H Γ : Type} [Field K] [CharZero K]
    [NormedField C] [Algebra K C] [Field X] [Algebra K X] [Field D] [Algebra K D] [Algebra X D]
    [IsScalarTower K X D] (hD : IsCurveFunctionField K D) [Field M] [Algebra C M]
    [Algebra K M] [Algebra D M] [Algebra X M] [IsScalarTower K C M] [IsScalarTower K D M]
    [IsScalarTower X D M] [Algebra (C ⊗[K] D) M] [IsFractionRing (C ⊗[K] D) M]
    [IsScalarTower C (C ⊗[K] D) M] [IsScalarTower D (C ⊗[K] D) M]
    [Field E] [Algebra X E] [CommRing N] [Algebra D N] [Algebra.Etale D N]
    [CommRing N'] [Algebra M N'] (e : M ⊗[D] N ≃ₐ[M] N')
    -- The constants are dense.
    (hdense : DenseRange (algebraMap K C)) {ϖ : K} (hϖ0 : ϖ ≠ 0) (hϖ : ‖algebraMap K C ϖ‖ < 1)
    -- The point.
    [Field H] [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ] [Valued H Γ] [CompleteSpace H]
    (j : N →+* H) (hj : ∀ (c : K) (n : ℤ), (Valued.v (j (algebraMap D N (algebraMap K D c))) : Γ) ≤
      Valued.v (j (algebraMap D N (algebraMap K D ϖ))) ^ n ↔
        ‖algebraMap K C c‖ ≤ ‖algebraMap K C ϖ‖ ^ n)
    {h : X} (hjh : (Valued.v (j (algebraMap D N (algebraMap X D h))) : Γ) ≤ 1)
    -- The patched cover.
    {A₀ : Type} [NormedCommRing A₀] [Algebra (regularRing C {algebraMap X M h}) A₀]
    [Algebra (regularRing K {h}) A₀]
    (hA₀ : IsSupCompletion {φ | IsBerkovichPoint C φ ∧
        φ (regularRing.of (Set.mem_singleton (algebraMap X M h))) ≤ 1}
          (algebraMap (regularRing C {algebraMap X M h}) A₀))
    (hKA : ∀ (y : regularRing K {h}) (z : regularRing C {algebraMap X M h}), algebraMap X M y = z →
        algebraMap _ A₀ y = algebraMap _ A₀ z)
    (e₀ : A₀ ⊗[regularRing C {algebraMap X M h}]
          integralClosure (regularRing C {algebraMap X M h}) N' ≃ₐ[A₀]
            A₀ ⊗[regularRing K {h}] integralClosure (regularRing K {h}) E) :
    ∃ f : integralClosure (regularRing K {h}) E →+* H, ∀ r : regularRing K {h},
      f (algebraMap _ _ r) = j (algebraMap D N (algebraMap X D r)) := by
  let jK : K →+* H := j.comp ((algebraMap D N).comp (algebraMap K D))
  have hρ0 : 0 < ‖algebraMap K C ϖ‖ := by simpa using hϖ0
  obtain ⟨ν, hν1, hν2, hν3, hν4⟩ := exists_real_norm (H := H) (Γ := Γ) (ϖ := jK ϖ)
    (by simpa using hϖ0) (by
      have h1 := (hj ϖ 2).not.mpr (by
        rw [not_le, zpow_ofNat]
        exact pow_lt_self_of_lt_one₀ hρ0 hϖ one_lt_two)
      rw [not_le, zpow_ofNat, pow_two] at h1
      have h2 : (0 : Γ) < Valued.v (jK ϖ) := by simpa [Valuation.pos_iff] using hϖ0
      exact (mul_lt_iff_lt_one_left h2).mp h1) hρ0 hϖ
  -- The constants.
  have hνK (c : K) : ν (jK c) = ‖algebraMap K C c‖ := by
    refine eq_of_pow_le_iff hρ0 hϖ (apply_nonneg _ _) (norm_nonneg _) fun m n ↦ ?_
    have h1 : ‖algebraMap K C ϖ‖ ^ n = ν (jK (ϖ ^ n)) := by
      have (l : ℕ) : ν (jK (ϖ ^ l)) = ‖algebraMap K C ϖ‖ ^ l := by rw [map_pow, map_pow, hν2]
      rcases n with l | l
      · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, this]
      · rw [zpow_negSucc, zpow_negSucc]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← this, ← map_mul, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hϖ0), map_one, map_one]
    rw [h1, ← map_pow, ← map_pow, hν3, ← h1, ← norm_pow, ← map_pow, map_zpow₀, map_zpow₀]
    exact hj (c ^ m) n
  obtain ⟨fC, hfC, hfC'⟩ := exists_extend_of_denseRange hdense jK fun s hs ↦ by
    obtain ⟨ε, hε, h1⟩ := (hν4 s).mp hs
    exact ⟨ε, hε, fun x hx ↦ h1 _ (by rwa [hνK])⟩
  have hνC (c : C) : ν (fC c) = ‖c‖ := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    have h1 : {y : H | ν y < ε / 2} ∈ 𝓝 (fC 0) := by
      rw [map_zero]
      exact (hν4 _).mpr ⟨ε / 2, half_pos hε, fun _ h ↦ h⟩
    have h2 : {y : C | ν (fC (c - y)) < ε / 2 ∧ ‖c - y‖ < ε / 2} ∈ 𝓝 c := by
      have h3 : Filter.Tendsto (fun y ↦ c - y) (𝓝 c) (𝓝 0) := by
        have h4 : Continuous fun y : C ↦ c - y := by fun_prop
        simpa using h4.tendsto c
      have h5 : {y : C | ‖y‖ < ε / 2} ∈ 𝓝 0 := by
        simpa [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds (0 : C) (half_pos hε)
      exact Filter.inter_mem (h3 (hfC.continuousAt h1)) (h3 h5)
    obtain ⟨k, hk1, hk2⟩ := hdense.exists_mem_open isOpen_interior
      ⟨c, mem_interior_iff_mem_nhds.mpr h2⟩
      |>.imp fun k hk ↦ interior_subset hk
    have h3 : |ν (fC c) - ν (fC (algebraMap K C k))| ≤ ν (fC (c - algebraMap K C k)) := by
      rw [map_sub]
      exact abs_sub_map_le_sub ν _ _
    have h4 : |‖algebraMap K C k‖ - ‖c‖| ≤ ‖c - algebraMap K C k‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le _ _
    rw [hfC', hνK] at h3
    rw [Real.dist_eq]
    calc |ν (fC c) - ‖c‖| ≤ |ν (fC c) - ‖algebraMap K C k‖| + |‖algebraMap K C k‖ - ‖c‖| :=
          abs_sub_le _ _ _
      _ ≤ ε := by linarith
  -- Functions on the base change of the upper cover.
  obtain ⟨Θ, hΘN, hΘC⟩ := exists_evaluation (h' := algebraMap X M h) hD e fC j hfC'
    (IsScalarTower.algebraMap_apply X D M h)
  let R := regularRing C {algebraMap X M h}
  let S := integralClosure (regularRing C {algebraMap X M h}) N'
  have hΘX (x : X) (r : R) (hr : (r : M) = algebraMap X M x) :
      Θ (algebraMap R S r) = j (algebraMap D N (algebraMap X D x)) := by
    refine hΘN _ _ ?_
    change algebraMap M N' (r : M) = _
    rw [hr, IsScalarTower.algebraMap_apply X D M, ← e.commutes]
    congr 1
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul _
  let φ : MulRingSeminorm R := comapSeminorm ν (Θ.comp (algebraMap R S))
  have hφ : IsBerkovichPoint C φ ∧ φ (regularRing.of (Set.mem_singleton _)) ≤ 1 := by
    refine ⟨⟨fun x y ↦ ?_, fun c ↦ ?_⟩, ?_⟩
    · rw [comapSeminorm_apply, map_add]
      exact hν1 _ _
    · rw [← hνC c]
      exact congrArg ν (hΘC _ c rfl)
    · have h1 : φ (regularRing.of (Set.mem_singleton _)) = _ :=
        congrArg ν (hΘX h (regularRing.of (Set.mem_singleton _)) rfl)
      rw [h1, ← map_one ν, hν3, map_one]
      exact hjh
  obtain ⟨G, -, hG⟩ := exists_extend_of_denseRange hA₀.denseRange (Θ.comp (algebraMap R S))
    fun s hs ↦ by
      obtain ⟨ε, hε, h1⟩ := (hν4 s).mp hs
      exact ⟨ε, hε, fun x hx ↦ h1 _ ((hA₀.le_norm hφ x).trans_lt hx)⟩
  let : Algebra R H := (Θ.comp (algebraMap R S)).toAlgebra
  let G' : A₀ →ₐ[R] H := { G with commutes' := hG }
  let Θ' : S →ₐ[R] H := { Θ with commutes' := fun _ ↦ rfl }
  let L : A₀ ⊗[R] S →ₐ[R] H := Algebra.TensorProduct.lift G' Θ' fun _ _ ↦ Commute.all _ _
  refine ⟨L.toRingHom.comp (e₀.symm.toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := regularRing K {h}) (A := A₀)).toRingHom),
    fun r ↦ ?_⟩
  have : IsScalarTower K X M := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply X D M, ← IsScalarTower.algebraMap_apply K X D,
      ← IsScalarTower.algebraMap_apply K D M]
  have hr : algebraMap X M r ∈ R :=
    algebraMap_mem_regularRing (by simp) r.2
  change L (e₀.symm (1 ⊗ₜ algebraMap _ _ r)) = _
  rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, hKA r ⟨_, hr⟩ rfl]
  have h1 := e₀.symm.commutes (algebraMap R A₀ ⟨_, hr⟩)
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [h1, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  exact (hG _).trans (hΘX r _ rfl)

end SectionConjecture.Phase2
