import SectionConjecture.LogBound.Flags.Amplitude
import SectionConjecture.LogBound.Scales.Range
import SectionConjecture.LogBound.Scales.Rounding

/-!
# Returning to the prepared lists after choosing the limiting exponents

Proof-Selection §4, trperiod 974–979, trchoice 396–402 and trsync 113–120.
The lists at a scale can grow arbitrarily slowly. Only exhaustion of each
fixed rational pair at each fixed dyadic level is needed.
-/

namespace SectionConjecture.LogBound.Scales.Rounded

noncomputable section

open Filter Topology

variable {K : ℕ → ℕ} {x : ℝ} {P : ℕ → Prop} (u : Rounded K x P)
  {l : Filter ℕ} {B : Band} {a s : ℝ}

private theorem rational_limit {x a b : ℝ} (hx : x ∈ Set.Ioo a b) :
    ∃ q : ℕ → ℚ, (∀ i, (q i : ℝ) ∈ Set.Ioo a b) ∧
      Tendsto (fun i => (q i : ℝ)) atTop (𝓝 x) := by
  have h (i : ℕ) : x < min b (x + 1 / ((i : ℝ) + 1)) :=
    lt_min hx.2 (lt_add_of_pos_right _ (by positivity))
  choose q hq hq' using fun i => exists_rat_btwn (h i)
  refine ⟨q, fun i => ⟨hx.1.trans (hq i), (lt_min_iff.mp (hq' i)).1⟩, ?_⟩
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_add x
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => (hq i).le) (fun i => (lt_min_iff.mp (hq' i)).2.le)

/-- The power and its complementary power are integers at a retained
exponent. The very same denominator works for both. -/
theorem integral_pair (i : ℕ) {q : ℚ} (hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (hd : q.den ≤ u.depth i) :
    ∃ p r : ℕ, (u.k i : ℝ) ^ (q : ℝ) = (p : ℝ) ∧
      (u.k i : ℝ) ^ (1 - (q : ℝ)) = (r : ℝ) := by
  have hpos : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hq.1)
  have he : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
    rw [Rat.cast_def, ← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg hn]
  have hle : q.num.toNat ≤ q.den := by
    have hl := hq.2
    rw [he, div_le_iff₀ hpos, one_mul] at hl
    exact_mod_cast hl
  obtain ⟨p, hp⟩ := u.integral i q.num.toNat q.den q.den_pos hd
  obtain ⟨r, hr⟩ := u.integral i (q.den - q.num.toNat) q.den q.den_pos hd
  rw [Nat.cast_sub hle, sub_div, div_self hpos.ne'] at hr
  exact ⟨p, r, he.symm ▸ hp, by rw [he]; exact hr⟩

/-- One pair for both lists. `ready i a s n` records availability at
scale i for the two rational exponents and the dyadic mode n. -/
structure RetainedPair (B : Band) (l : Filter ℕ) (ready : ℕ → ℚ → ℚ → ℕ → Prop)
    (a s : ℝ) where
  α : ℕ → ℚ
  σ : ℕ → ℚ
  admits : ∀ i, B.admits (α i) (σ i)
  receiver : Tendsto (fun i => (α i : ℝ)) l (𝓝 a)
  active : Tendsto (fun i => (σ i : ℝ)) l (𝓝 s)
  den : ∀ᶠ i in l, (α i).den ≤ u.depth i ∧ (σ i).den ≤ u.depth i
  modes : ∀ n, ∀ᶠ i in l, ready i (α i) (σ i) n

variable {u} {ready : ℕ → ℚ → ℚ → ℕ → Prop}

/-- The receiver size and both active dimensions are exact powers at the
selected rational exponents, including when the exponents vary with i. -/
theorem RetainedPair.integers (v : u.RetainedPair B l ready a s) :
    ∀ᶠ i in l, ∃ p q r : ℕ, (u.k i : ℝ) ^ (v.α i : ℝ) = (p : ℝ) ∧
      (u.k i : ℝ) ^ (v.σ i : ℝ) = (q : ℝ) ∧
      (u.k i : ℝ) ^ (1 - (v.σ i : ℝ)) = (r : ℝ) := by
  filter_upwards [v.den] with i hi
  have ha := (v.admits i).1
  have hs := B.admitted_common (v.admits i)
  have hα : (v.α i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rcases ha with ⟨ha, ha'⟩
    simp only [Band.upper, Band.lower] at ha ha'
    constructor <;> linarith only [ha, ha', B.gamma.1, B.gamma.2]
  have hσ : (v.σ i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨h, h', h''⟩ := hs.ceiling
    constructor <;> linarith only [hs.floor, h, h', h'']
  obtain ⟨p, _, hp, _⟩ := u.integral_pair i hα hi.1
  obtain ⟨q, r, hq, hr⟩ := u.integral_pair i hσ hi.2
  exact ⟨p, q, r, hp, hq, hr⟩

variable (u)

/-- Choose the exponents after seeing the grid. The two limits may depend
on it. At each fixed pair we only ask to have each fixed mode eventually.
Keep an increasing prefix in the diagonal argument before selecting a mode. -/
theorem retained_pair (hl : l ≤ atTop)
    (ha : a ∈ Set.Ioo B.lower B.upper) (hs : s ∈ Set.Ioo (1 - B.δ) (1 - B.δ / 2))
    (h : ∀ α σ : ℚ, B.admits α σ → ∀ n, ∀ᶠ i in l, ready i α σ n) :
    Nonempty (u.RetainedPair B l ready a s) := by
  obtain ⟨α, hα, ta⟩ := rational_limit ha
  obtain ⟨σ, hσ, ts⟩ := rational_limit hs
  have hab (j) : B.admits (α j) (σ j) :=
    ⟨Set.Ioo_subset_Icc_self (hα j), Set.Ioo_subset_Icc_self (hσ j)⟩
  have hg := u.grows.tendsto_atTop.mono_left hl
  have hstep (j : ℕ) : ∀ᶠ i in l, ((α j).den ≤ u.depth i ∧ (σ j).den ≤ u.depth i) ∧
      ∀ n : Fin (j + 1), ready i (α j) (σ j) n :=
    ((hg.eventually_ge_atTop _).and (hg.eventually_ge_atTop _)).and
      (eventually_all.mpr fun n => h _ _ (hab j) n)
  obtain ⟨m, _, hm, hready⟩ := Flags.Amplitude.diagonal hg (P := fun i j =>
    ((α j).den ≤ u.depth i ∧ (σ j).den ≤ u.depth i) ∧
      ∀ n : Fin (j + 1), ready i (α j) (σ j) n) hstep
  refine ⟨⟨α ∘ m, σ ∘ m, fun i => hab (m i), ta.comp hm, ts.comp hm,
    hready.mono fun _ hi => hi.1, fun n => ?_⟩⟩
  filter_upwards [hready, hm.eventually_ge_atTop n] with i hi hn
  exact hi.2 ⟨n, Nat.lt_succ_of_le hn⟩

end
end SectionConjecture.LogBound.Scales.Rounded
