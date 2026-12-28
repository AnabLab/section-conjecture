import SectionConjecture.LogBound.SmallDivision.DivisionLipschitz

/-! One neighborhood at the origin works for every depth of the divided tuple. -/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SmallDivision.Disk

noncomputable section

open SAV AV AV.Local Vertical Division Filter Topology

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G} (B : Disk O L)

/-- Open conditions on the undivided group and logarithm coordinates. -/
def slotWindow (ρ : Type) (n : ℕ) (t : ℝ) :
    Set ((O.R → L) × (ρ → L) × (Fin n → L)) :=
  {w | (∀ i : B.s, ‖w.1 i.val - O.atZero L i.val‖ < t) ∧
    (∀ i, ‖w.2.1 i‖ < 1) ∧ ∀ i, ‖w.2.2 i‖ < 1}

theorem isOpen_slotWindow (ρ : Type) [Finite ρ] (n : ℕ) (t : ℝ) :
    IsOpen (B.slotWindow ρ n t) := by
  simp only [slotWindow, Set.ofPred_and, Set.ofPred_forall]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i => ?_)
    (IsOpen.inter (isOpen_iInter_of_finite fun i => ?_) (isOpen_iInter_of_finite fun i => ?_))
  all_goals exact isOpen_lt (by fun_prop) continuous_const

theorem zero_mem_slotWindow (ρ : Type) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ((O.atZero L : O.R → L), (0 : ρ → L), (0 : Fin n → L)) ∈ B.slotWindow ρ n t := by
  simp [slotWindow, ht]

private theorem translated_ne_zero (d a : L) (hd : ‖d‖ = 1) (ha : ‖a‖ < 1) :
    1 + a / d ≠ 0 := by
  intro h
  have he : a / d = -1 := eq_neg_of_add_eq_zero_right h
  have ht : ‖a / d‖ < 1 := by rwa [norm_div, hd, div_one]
  rw [he, norm_neg, norm_one] at ht
  exact lt_irrefl _ ht

variable [IsUltrametricDist L] [CharZero L] (hc : B.CompleteMultiples) {p : ℕ}
  (ho : Odd p) (hv : ‖(p : L)‖ < 1)

private theorem root_origin (y₀ : B.Point) (h₀ : y₀.val = O.atZero L) (N : ℕ) :
    B.root hc ho hv N y₀ = y₀ := by
  apply (B.bijective hc ho hv N).1
  rw [B.mult_root]
  apply B.ext
  rw [B.point_mult, h₀, O.point_atZero, smul_zero]

variable {n : ℕ} {V : Family G n} (s : V.Normalized O) {σ : Type} {u : σ → O.R}
  (T : Tower s u)

/-- The normalized regular functions, translated horizontal logs and translated
vertical logs are all nonzero at every dyadic root in a fixed smaller window. -/
theorem entries_nonzero_near (hu : ∀ i, u i ∈ B.s) (hnorm : ∀ i, O.origin (u i) = 1)
    {κ : ℝ} (hκ : 0 < κ) (hden : ∀ y : B.Point, κ ≤ ‖MvPolynomial.aeval (y.val ∘ u) T.law.den‖) :
    ∃ t : ℝ, 0 < t ∧ ∀ {ρ : Type} (x : Tuple O ρ n L) (y : B.Point), y.val = x.q →
      ((x.q : O.R → L), x.z, x.v) ∈ B.slotWindow ρ n t →
      ∀ (N : ℕ) (i : σ ⊕ ρ ⊕ Fin n),
        (x.divide s (2 ^ N) (B.root hc ho hv N y).val).entries u i ≠ 0 := by
  obtain ⟨K, hK, hL⟩ := B.values_lipschitz hc ho hv s T hκ hden
  let t := min (B.r / 2) (1 / (K + 1))
  have ht : 0 < t := lt_min (half_pos B.pos) (by positivity)
  have hr : t < B.r := (min_le_left _ _).trans_lt (half_lt_self B.pos)
  have hKt : K * t < 1 := by
    have hmul : (K + 1) * t ≤ 1 :=
      (le_div_iff₀' (by positivity : 0 < K + 1)).mp (min_le_right _ _)
    linarith
  let y₀ : B.Point := ⟨O.atZero L, Near.refl _ _ B.pos.le⟩
  have hzero : s.values (0 : V.B L) = 0 := s.values_zero L
  refine ⟨t, ht, ?_⟩
  intro ρ x y hy hwin N i
  obtain ⟨hq, hz, hv'⟩ := hwin
  have hn : Near B.s (O.atZero L) y.val t := by
    rw [hy]
    exact fun a ha => (hq ⟨a, ha⟩).le
  have h₂ : ‖((2 ^ N : ℕ) : L)‖ = 1 := norm_power ho hv N
  rcases i with i | i | i
  · intro he
    change (B.root hc ho hv N y).val (u i) = 0 at he
    have hone : O.atZero L (u i) = 1 := by
      rw [OriginChart.atZero, AlgHom.comp_apply, hnorm i, map_one]
    have hh := B.near_root hc ho hv N y ht.le hr.le hn (u i) (hu i)
    rw [he, hone, zero_sub, norm_neg, norm_one] at hh
    exact (hr.trans_le B.small).not_ge hh
  · exact translated_ne_zero _ _ h₂ (hz i)
  · have hd := hL t ht N y₀ y hn i
    rw [B.root_origin hc ho hv y₀ rfl N, show y₀.val = O.atZero L from rfl,
      s.at_zero, smul_zero, sub_zero, hzero, Pi.zero_apply, sub_zero, hy] at hd
    have hd' : ‖x.discrepancy s (2 ^ N) (B.root hc ho hv N y).val i‖ < 1 :=
      hd.trans_lt hKt
    exact translated_ne_zero _ _ h₂
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hv' i) hd'))

end

end SectionConjecture.LogBound.SmallDivision.Disk
