import SectionConjecture.LogBound.SeedEstimates.CuspLine

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CuspLine

open OAI.AlgebraicGeometry.ZilberPink Tangent
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped unitInterval

private theorem clear_open {J : Hall} (C : Cage J) {x y : J.A →+* ℂ}
    (θ : Path x y) (z : ℂ) :
    IsOpen {t : I | Clear C (fun _ => θ t) z} := by
  classical
  let ray := Set.range fun r : I => (r : ℝ) * Puiseux.q z
  have hc : IsClosed ray := (isCompact_range (f := fun r : I => (r : ℝ) * Puiseux.q z)
    (by fun_prop)).isClosed
  have he : {t : I | Clear C (fun _ => θ t) z} =
      ⋂ i ∈ C.holes.erase 0, {t : I | θ t i ∉ ray} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_erase, Clear]
    constructor
    · rintro h i ⟨hi, hmem⟩ ⟨r, hr⟩
      exact h r i hmem hi hr
    · exact fun h r i hmem hi e => h i ⟨hi, hmem⟩ ⟨r, e⟩
  rw [he]
  exact isOpen_biInter_finset fun i _ =>
    hc.isOpen_compl.preimage (Tangent.continuous_points.mp θ.continuous i)

private theorem clear_rise {J : Hall} {C : Cage J} {x : J.A →+* ℂ} {z : ℂ}
    (h : Clear C (fun _ => x) z) {d : ℝ} (hd : 0 ≤ d) :
    Clear C (fun _ => x) (z + (d : ℂ) * Complex.I) := by
  let r := Real.exp (-2 * Real.pi * d)
  have hr : r ∈ I := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (by have := Real.pi_pos; linarith) hd
  have hq : Puiseux.q ((d : ℂ) * Complex.I) = r := by
    unfold Puiseux.q r
    rw [Complex.ofReal_exp]
    push_cast
    congr 1
    linear_combination (2 * Real.pi * (d : ℂ)) * Complex.I_mul_I
  intro t i hi hne
  rw [Puiseux.q_add, hq, mul_comm (Puiseux.q z), ← mul_assoc, ← Complex.ofReal_mul]
  exact h ⟨_, unitInterval.mul_mem t.property hr⟩ i hi hne

private theorem high_clear {J : Hall} (C : Cage J) (hc : C.cusp)
    {x y : J.A →+* ℂ} (θ : Path x y) :
    ∃ B : ℝ, ∀ t : I, ∀ z : ℂ, B ≤ z.im → Clear C (fun _ => θ t) z := by
  classical
  let norms (i : J.A) : Set ℝ := Set.range (fun t : I => ‖θ t i‖)
  let S : Set ℝ := ⋃ i ∈ C.holes.erase 0, norms i
  have hS : IsCompact S := (C.holes.erase 0).isCompact_biUnion (fun i _ =>
    isCompact_range ((Tangent.continuous_points.mp θ.continuous i).norm))
  have hpos : ∀ a ∈ S, 0 < a := by
    intro a ha
    obtain ⟨i, hi, t, rfl⟩ := Set.mem_iUnion₂.mp ha
    have hunit := (C.sep i (Finset.mem_of_mem_erase hi) 0 hc
      (Finset.ne_of_mem_erase hi)).map (θ t)
    rw [map_sub, map_zero, sub_zero] at hunit
    exact norm_pos_iff.mpr hunit.ne_zero
  obtain ⟨ρ, hρ, hbound⟩ := hS.exists_forall_le' continuous_id.continuousOn hpos
  have hπ : 0 < 2 * Real.pi := by positivity
  refine ⟨(-Real.log ρ + 1) / (2 * Real.pi), ?_⟩
  intro t z hz s i hi hne
  have hlower : ρ ≤ ‖θ t i‖ := hbound _ (Set.mem_iUnion₂.mpr
    ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩, t, rfl⟩)
  have hsmall : ‖Puiseux.q z‖ < ρ := by
    rw [Puiseux.norm_q, ← Real.exp_log hρ, Real.exp_lt_exp]
    have hb := (div_le_iff₀ hπ).mp hz
    linarith only [hb]
  have hradial : ‖((s : ℝ) : ℂ) * Puiseux.q z‖ ≤ ‖Puiseux.q z‖ := by
    rw [norm_mul, Complex.norm_of_nonneg (unitInterval.nonneg s)]
    exact mul_le_of_le_one_left (norm_nonneg _) (unitInterval.le_one s)
  exact fun eq => (hradial.trans_lt (hsmall.trans_le hlower)).ne (congrArg norm eq)

/-- Continue two prescribed logarithms along a passive path without
hitting a puncture anywhere on any radial segment. -/
theorem clear_bridge {J : Hall} (C : Cage J) (hc : C.cusp)
    {x y : J.A →+* ℂ} (θ : Path x y) {τ₀ τ₁ : ℂ}
    (a : Clear C (fun _ => x) τ₀) (b : Clear C (fun _ => y) τ₁) :
    ∃ p : Path τ₀ τ₁, ∀ t : I, Clear C (fun _ => θ t) (p t) := by
  obtain ⟨B, hB⟩ := high_clear C hc θ
  let H := max B (max τ₀.im τ₁.im)
  -- Interpolate the logarithms between two intervals with constant endpoint values.
  obtain ⟨f, hf, hf', _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_le (continuous_subtype_val : Continuous fun t : I => (t : ℝ))
      (continuous_const (y := (1 / 3 : ℝ))))
    (isClosed_le (continuous_const (y := (2 / 3 : ℝ))) continuous_subtype_val)
    (Set.disjoint_left.mpr fun t (hl : (t : ℝ) ≤ 1 / 3) (hr : 2 / 3 ≤ (t : ℝ)) => by linarith)
  let u (t : I) := τ₀ + (f t : ℂ) * (τ₁ - τ₀)
  have ul (t : I) (ht : (t : ℝ) ≤ 1 / 3) : u t = τ₀ := by
    have e : f t = 0 := hf ht
    simp [u, e]
  have ur (t : I) (ht : 2 / 3 ≤ (t : ℝ)) : u t = τ₁ := by
    have e : f t = 1 := hf' ht
    simp [u, e]
  -- Lift to height H everywhere except in safe neighborhoods of the endpoints.
  let U := {t : I | Clear C (fun _ => θ t) τ₀} ∩ {t : I | (t : ℝ) < 1 / 3}
  let V := {t : I | Clear C (fun _ => θ t) τ₁} ∩ {t : I | 2 / 3 < (t : ℝ)}
  have hU : IsOpen U := (clear_open C θ τ₀).inter (isOpen_lt continuous_subtype_val continuous_const)
  have hV : IsOpen V := (clear_open C θ τ₁).inter (isOpen_lt continuous_const continuous_subtype_val)
  have h0 : (0 : I) ∈ U := ⟨by simpa using a, by norm_num⟩
  have h1 : (1 : I) ∈ V := ⟨by simpa using b, by norm_num⟩
  have closedEnds : IsClosed ({0, 1} : Set I) :=
    ((Set.finite_singleton (1 : I)).insert 0).isClosed
  obtain ⟨g, hg, hg', hgI⟩ := exists_continuous_zero_one_of_isClosed
    closedEnds (hU.union hV).isClosed_compl
    (Set.disjoint_left.mpr (by
      rintro t (rfl | ht) ht'
      · exact ht' (Or.inl h0)
      · rw [Set.mem_singleton_iff] at ht
        exact ht' (Or.inr (ht ▸ h1))))
  let p (t : I) := u t + ((g t * (H - (u t).im) : ℝ) : ℂ) * Complex.I
  have cp : Continuous p := by
    have cu : Continuous u := by
      unfold u
      fun_prop
    unfold p
    fun_prop
  have p0 : p 0 = τ₀ := by
    have e : g 0 = 0 := hg (by simp)
    simp [p, e, ul 0 (by norm_num)]
  have p1 : p 1 = τ₁ := by
    have e : g 1 = 0 := hg (by simp)
    simp [p, e, ur 1 (by norm_num)]
  refine ⟨⟨⟨p, cp⟩, p0, p1⟩, fun t => ?_⟩
  change Clear C (fun _ => θ t) (p t)
  by_cases ht : t ∈ U ∪ V
  · rcases ht with h | h
    · unfold p
      rw [ul t (le_of_lt h.2)]
      exact clear_rise h.1 (mul_nonneg (hgI t).1
        (sub_nonneg.mpr (le_max_of_le_right (le_max_left ..))))
    · unfold p
      rw [ur t (le_of_lt h.2)]
      exact clear_rise h.1 (mul_nonneg (hgI t).1
        (sub_nonneg.mpr (le_max_of_le_right (le_max_right ..))))
  · have e : g t = 1 := hg' ht
    apply hB
    simp [p, e, H]

end SectionConjecture.LogBound.SeedEstimates.CuspLine
