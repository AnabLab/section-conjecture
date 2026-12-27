import SectionConjecture.Phase2.Patching.Near

/-!
# Disjoint small disks about finitely many points

For the gluing step of §3 (`prop:patching`) of *The p-adic section conjecture*, let `P Q` be
finitely many places of the curve and `τ Q` functions vanishing there. We choose functions `x Q`
whose only pole is at `P Q` such that `|x Q| = 1` is the circle `|τ Q| = |π Q|` about `P Q` and
`|x Q| ≥ 1` is the closed disk with this boundary. The radii `|π Q|` are arbitrary up to a bound
that depends only on the places and functions. The disks are disjoint, and the functions
`x Q - c` with `|c| < 1` have no zeros on the circle.
-/

namespace SectionConjecture.Phase2

open _root_.ValuationSubring FreeCoverRigidity

variable {K C X : Type} [Field K] [NormedField C] [Algebra K C] [Field X] [Algebra K X]

theorem exists_forall_norm_le {ι : Type} [Finite ι] (f : ι → K) :
    ∃ c : K, ∀ i, ‖algebraMap K C (f i)‖ ≤ ‖algebraMap K C c‖ := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, fun i ↦ isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ ‖algebraMap K C (f i)‖
    exact ⟨f i, hi⟩

/-- **Disjoint disks with prescribed small radii.** -/
theorem exists_disk_functions [IsAlgClosed K] [CharZero K]
    [WeilCurves.FunctionField.IsFunctionField K X] {β : Type} [Finite β]
    (P : β → WeilCurves.FunctionField.Place K X) (hP : Function.Injective P)
    (τ υ : β → X) (hτ0 : ∀ Q, τ Q ≠ 0) (hτ : ∀ Q, τ Q ∈ (P Q).1.nonunits)
    (hυ : ∀ Q, υ Q ∈ (P Q).1.nonunits)
    (Z : β → Set (WeilCurves.FunctionField.Place K X)) (hZ : ∀ Q, (Z Q).Finite)
    (hPZ : ∀ Q, P Q ∉ Z Q)
    {ϖ : K} (hϖ0 : ϖ ≠ 0) (hϖ : ‖algebraMap K C ϖ‖ < 1) :
    ∃ L : β → ℕ, ∀ π : β → K, (∀ Q, π Q ≠ 0) →
      (∀ Q, ‖algebraMap K C (π Q)‖ ≤ ‖algebraMap K C ϖ‖ ^ L Q) →
      ∃ x : β → X, (∀ Q, x Q ∉ (P Q).1) ∧
        (∀ Q, ∀ R : WeilCurves.FunctionField.Place K X, R ≠ P Q → x Q ∈ R.1) ∧
        (∀ Q, ∀ R ∈ Z Q, ∃ c : K, ‖algebraMap K C c‖ < 1 ∧
          x Q - algebraMap K X c ∈ R.1.nonunits) ∧
        ∀ V : ValuationSubring X, ExtendsNorm K C V → ∀ Q, 1 ≤ V.valuation (x Q) →
          V.valuation (υ Q) ≤ V.valuation (algebraMap K X ϖ) ∧
          (∀ Q', Q' ≠ Q → V.valuation (x Q') ≤ V.valuation (algebraMap K X ϖ)) ∧
          (V.valuation (x Q) = 1 → V.valuation (τ Q) = V.valuation (algebraMap K X (π Q))) ∧
          (1 < V.valuation (x Q) →
            V.valuation (τ Q) < V.valuation (algebraMap K X (π Q))) := by
  classical
  have hϖpos : 0 < ‖algebraMap K C ϖ‖ := by simpa using hϖ0
  have hK : ∀ r : ℝ, ∃ c : K, r < ‖algebraMap K C c‖ := by
    intro r
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r (one_lt_inv_iff₀.mpr ⟨hϖpos, hϖ⟩)
    exact ⟨ϖ⁻¹ ^ n, by simpa using hn⟩
  choose s hsP hs using fun Q ↦ exists_single_pole (P Q)
  have hs0 (Q) : s Q ≠ 0 := fun h ↦ hsP Q (h ▸ (P Q).1.zero_mem)
  -- The orders of `s` and `τ`, and the value of `τ ^ e * s ^ n`.
  have h1 (Q) : ∃ n e : ℕ, 0 < n ∧ 0 < e ∧ ∃ c : K, c ≠ 0 ∧
      τ Q ^ e * s Q ^ n - algebraMap K X c ∈ (P Q).1.nonunits := by
    have ho1 : (P Q).ord (s Q) < 0 := (P Q).ord_neg_iff.mpr (hsP Q)
    have ho2 : 0 < (P Q).ord (τ Q) := (P Q).ord_pos_iff.mpr ⟨hτ0 Q, hτ Q⟩
    obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr ho1.le)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ho2.le
    refine ⟨n, e, by omega, by omega, ?_⟩
    have hne : τ Q ^ e * s Q ^ n ≠ 0 := mul_ne_zero (pow_ne_zero _ (hτ0 Q)) (pow_ne_zero _ (hs0 Q))
    have hord : (P Q).ord (τ Q ^ e * s Q ^ n) = 0 := by
      rw [(P Q).ord_mul (pow_ne_zero _ (hτ0 Q)) (pow_ne_zero _ (hs0 Q)), (P Q).ord_pow,
        (P Q).ord_pow, hn, show (P Q).ord (s Q) = -(e : ℤ) by rw [← he, neg_neg]]
      ring
    obtain ⟨c, hc⟩ := exists_sub_mem_nonunits (P Q) ((P Q).mem_of_ord_nonneg hord.ge)
    refine ⟨c, ?_, hc⟩
    rintro rfl
    rw [map_zero, sub_zero] at hc
    exact ((P Q).ord_pos_iff.mpr ⟨hne, hc⟩).ne' hord
  choose n e hn he c hc0 hc using h1
  choose T₁ hT₁ using fun Q ↦ exists_forall_valuation_eq (C := C) hK (hsP Q) (hs Q) (hc0 Q) (hc Q)
  choose T₂ hT₂ using fun Q ↦ exists_forall_valuation_le (C := C) hK (hsP Q) (hs Q) (hυ Q) hϖ0
  have h2 (Q Q' : β) : ∃ m T : K, Q' ≠ Q → ∀ V : ValuationSubring X, ExtendsNorm K C V →
      V.valuation (algebraMap K X T) ≤ V.valuation (s Q) →
        V.valuation (s Q') ≤ V.valuation (algebraMap K X m) := by
    by_cases h : Q' = Q
    · exact ⟨0, 0, fun h' ↦ absurd h h'⟩
    obtain ⟨m, T, -, h'⟩ := mem_boundedNear (C := C) hK (s := s Q) (w := s Q') fun R hR ↦ by
      refine hs Q' R fun h3 ↦ hR (hs Q R fun h4 ↦ h (hP (h3.symm.trans h4)))
    exact ⟨m, T, fun _ ↦ h'⟩
  choose m T₃ hT₃ using h2
  have h3 (Q) (R : Z Q) : ∃ a : K, s Q - algebraMap K X a ∈ R.1.1.nonunits :=
    exists_sub_mem_nonunits R.1 (hs Q R.1 fun h ↦ hPZ Q (h ▸ R.2))
  choose a ha using h3
  -- A common threshold.
  have h4 (Q) : ∃ T : K, ‖algebraMap K C (T₁ Q)‖ ≤ ‖algebraMap K C T‖ ∧
      ‖algebraMap K C (T₂ Q)‖ ≤ ‖algebraMap K C T‖ ∧
      (∀ Q', ‖algebraMap K C (T₃ Q Q')‖ ≤ ‖algebraMap K C T‖) ∧
      (∀ Q', ‖algebraMap K C (m Q' Q / ϖ)‖ ≤ ‖algebraMap K C T‖) ∧
      ∀ R, ‖algebraMap K C (a Q R / ϖ)‖ ≤ ‖algebraMap K C T‖ := by
    have := (hZ Q).to_subtype
    obtain ⟨T, hT⟩ := exists_forall_norm_le (C := C) (ι := Bool ⊕ (β ⊕ (β ⊕ Z Q)))
      (Sum.elim (fun i ↦ if i then T₁ Q else T₂ Q) (Sum.elim (T₃ Q)
        (Sum.elim (fun Q' ↦ m Q' Q / ϖ) fun R ↦ a Q R / ϖ)))
    exact ⟨T, hT (.inl true), hT (.inl false), fun Q' ↦ hT (.inr (.inl Q')),
      fun Q' ↦ hT (.inr (.inr (.inl Q'))), fun R ↦ hT (.inr (.inr (.inr R)))⟩
  choose T hTa hTb hTc hTd hTe using h4
  have h5 (Q) : ∃ L : ℕ, ‖algebraMap K C ϖ‖ ^ L * ‖algebraMap K C (T Q)‖ ^ n Q ≤
      ‖algebraMap K C (c Q)‖ := by
    have hcpos : 0 < ‖algebraMap K C (c Q)‖ := by simpa using hc0 Q
    have h6 : Filter.Tendsto (fun L : ℕ ↦ ‖algebraMap K C ϖ‖ ^ L * ‖algebraMap K C (T Q)‖ ^ n Q)
        Filter.atTop (nhds (0 * ‖algebraMap K C (T Q)‖ ^ n Q)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hϖpos.le hϖ).mul_const _
    rw [zero_mul] at h6
    obtain ⟨L, hL⟩ := (h6.eventually (gt_mem_nhds hcpos)).exists
    exact ⟨L, hL.le⟩
  choose L hL using h5
  refine ⟨L, fun π hπ0 hπ ↦ ?_⟩
  -- The scaling factors.
  have h6 (Q) : ∃ l : K, l ^ n Q = π Q ^ e Q / c Q := IsAlgClosed.exists_pow_nat_eq _ (hn Q)
  choose l hl using h6
  have hl0 (Q) : l Q ≠ 0 := by
    intro h
    have := hl Q
    rw [h, zero_pow (hn Q).ne'] at this
    exact (div_ne_zero (pow_ne_zero _ (hπ0 Q)) (hc0 Q)) this.symm
  have hlT (Q) : ‖algebraMap K C (T Q)‖ ≤ ‖algebraMap K C (l Q)⁻¹‖ := by
    refine le_of_pow_le_pow_left₀ (hn Q).ne' (norm_nonneg _) ?_
    have hπ1 : ‖algebraMap K C (π Q)‖ ≤ 1 := (hπ Q).trans (pow_le_one₀ hϖpos.le hϖ.le)
    have hπe : ‖algebraMap K C (π Q)‖ ^ e Q ≤ ‖algebraMap K C ϖ‖ ^ L Q :=
      (pow_le_of_le_one (norm_nonneg _) hπ1 (he Q).ne').trans (hπ Q)
    have hpe : 0 < ‖algebraMap K C (π Q)‖ ^ e Q := pow_pos (by simpa using hπ0 Q) _
    rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, inv_pow, hl, inv_div, map_div₀, norm_div,
      map_pow, map_pow, norm_pow, norm_pow, le_div_iff₀ hpe, mul_comm]
    exact (mul_le_mul_of_nonneg_right hπe (by positivity)).trans (hL Q)
  have hlm {Q} {z : K} (h : ‖algebraMap K C (z / ϖ)‖ ≤ ‖algebraMap K C (T Q)‖) :
      ‖algebraMap K C (l Q * z)‖ ≤ ‖algebraMap K C ϖ‖ := by
    have h7 := h.trans (hlT Q)
    have hlpos : 0 < ‖algebraMap K C (l Q)‖ := by simpa using hl0 Q
    rw [map_div₀, map_inv₀, norm_div, norm_inv, div_le_iff₀ hϖpos] at h7
    rw [map_mul, norm_mul]
    calc _ ≤ ‖algebraMap K C (l Q)‖ * (‖algebraMap K C (l Q)‖⁻¹ * ‖algebraMap K C ϖ‖) := by gcongr
      _ = _ := by rw [mul_inv_cancel_left₀ hlpos.ne']
  refine ⟨fun Q ↦ algebraMap K X (l Q) * s Q, fun Q h ↦ hsP Q ?_, fun Q R hR ↦ ?_, fun Q R hR ↦ ?_,
    fun V hV Q hxQ ↦ ?_⟩
  · have := mul_mem ((P Q).algebraMap_mem (l Q)⁻¹) h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hl0 Q), map_one, one_mul] at this
  · exact mul_mem (R.algebraMap_mem _) (hs Q R hR)
  · refine ⟨l Q * a Q ⟨R, hR⟩, (hlm (hTe Q ⟨R, hR⟩)).trans_lt hϖ, ?_⟩
    rw [map_mul, ← mul_sub]
    exact mul_mem_nonunits _ (R.algebraMap_mem _) (ha Q ⟨R, hR⟩)
  have hVl (Q) : 0 < V.valuation (algebraMap K X (l Q)) := by simpa [Valuation.pos_iff] using hl0 Q
  have hsl : V.valuation (algebraMap K X (l Q)⁻¹) ≤ V.valuation (s Q) := by
    rw [map_inv₀, map_inv₀, inv_le_iff_one_le_mul₀' (hVl Q), ← map_mul]
    exact hxQ
  have hsT {T' : K} (h : ‖algebraMap K C T'‖ ≤ ‖algebraMap K C (T Q)‖) :
      V.valuation (algebraMap K X T') ≤ V.valuation (s Q) :=
    ((hV.valuation_le_iff _ _).mpr (h.trans (hlT Q))).trans hsl
  have hval := hT₁ Q V hV (hsT (hTa Q))
  -- `|τ| ^ e * |x| ^ n = |π| ^ e`.
  have hkey : V.valuation (τ Q) ^ e Q * V.valuation (algebraMap K X (l Q) * s Q) ^ n Q =
      V.valuation (algebraMap K X (π Q)) ^ e Q := by
    have : τ Q ^ e Q * (algebraMap K X (l Q) * s Q) ^ n Q =
        algebraMap K X (π Q ^ e Q / c Q) * (τ Q ^ e Q * s Q ^ n Q) := by
      rw [mul_pow, ← map_pow, hl]; ring
    rw [← map_pow, ← map_pow, ← map_mul, this, map_mul, hval, ← map_mul, ← map_mul,
      div_mul_cancel₀ _ (hc0 Q), map_pow, map_pow]
  refine ⟨hT₂ Q V hV (hsT (hTb Q)), fun Q' hQ' ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have h7 := hT₃ Q Q' hQ' V hV (hsT (hTc Q Q'))
    rw [map_mul]
    refine (mul_le_mul_of_nonneg_left h7 zero_le).trans ?_
    rw [← map_mul, ← map_mul]
    exact (hV.valuation_le_iff _ _).mpr (hlm (hTd Q' Q))
  · rw [h1, one_pow, mul_one] at hkey
    exact (pow_left_inj₀ zero_le zero_le (he Q).ne').mp hkey
  · refine lt_of_pow_lt_pow_left₀ (e Q) zero_le ?_
    rw [← hkey]
    have h8 : 0 < V.valuation (τ Q) := by simpa [Valuation.pos_iff] using hτ0 Q
    exact lt_mul_of_one_lt_right (pow_pos h8 _) (one_lt_pow₀ h1 (hn Q).ne')

end SectionConjecture.Phase2
