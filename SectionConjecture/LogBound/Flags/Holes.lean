import SectionConjecture.LogBound.Flags.Dyadic

/-!
# Uniform hole bounds in the arithmetic scale

Appendix A, Proposition A.1 (`prop:ucal`), and erratum A-1.
Convert the energy in [A, Theorem G.12, lines 13471–13490] by
the factor k²/2 of [M, lines 7967–7971]. The extra term is
per lifted disk as in the proof of [A, Lemma H.9, lines
14875–14884]. The estimates of those sources are hypotheses
here. The cancellation and convergence are uniform in the
cover degree and in every label on the given grid.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Flags

noncomputable section

namespace Holes

/-- Uniform constants before choosing the truncation radius. -/
structure Constants where
  area : ℝ
  count : ℕ
  factor : ℝ
  growth : ℝ
  area_nonneg : 0 ≤ area
  factor_nonneg : 0 ≤ factor

/-- One field and its modified energy on a finite cover. The
first energy is downstairs in [A]'s units. The second is the
total raw energy upstairs. -/
structure FieldEnergy where
  degree : ℕ
  deg_pos : 0 < degree
  disks : ℕ
  area : ℝ
  original : ℝ
  modified : ℝ

/-- The squared Lipschitz factor times the squared disk radius. -/
def extra (C : Constants) (H k : ℝ) :=
  C.factor * Real.exp (2 * C.growth * k) * Real.exp (-H * k) ^ 2

/-- A uniform error after dividing by the degree and k log k.
The area and the count are bounds per sheet. -/
def cost (C : Constants) (H k e : ℝ) :=
  e * C.area + 2 * C.count * extra C H k

/-- Twice the degree-normalized energy in units of k log k. -/
def FieldEnergy.error (x : FieldEnergy) (k : ℝ) :=
  2 * x.modified / (x.degree * (k * Real.log k))

/-- Separate the area estimate, number of lifts, and local
modification. The last bound allows arbitrary cusp cutoff error. -/
structure FieldEnergy.Estimate (x : FieldEnergy) (C : Constants) (H k e : ℝ) : Prop where
  area : x.area ≤ C.area
  count : x.disks ≤ C.count * x.degree
  variation : x.original ≤ e * (Real.log k / k) * x.area
  holes : ∀ δ : ℝ, 0 < δ → x.modified ≤
    x.degree * (k ^ 2 / 2 * x.original) + x.disks * extra C H k + δ

variable {C : Constants} {H k e : ℝ}

theorem extra_nonneg (C : Constants) (H k : ℝ) : 0 ≤ extra C H k :=
  mul_nonneg (mul_nonneg C.factor_nonneg (Real.exp_pos _).le) (sq_nonneg _)

/-- The degree cancels even with no uniform bound on it. -/
theorem FieldEnergy.Estimate.error_le {x : FieldEnergy} (h : x.Estimate C H k e)
    (hk : 1 ≤ k) (hl : 1 ≤ Real.log k) (he : 0 ≤ e) :
    x.error k ≤ cost C H k e := by
  have hd : (0 : ℝ) < x.degree := by exact_mod_cast x.deg_pos
  have hp : 0 < k := zero_lt_one.trans_le hk
  have hlog : 0 < Real.log k := zero_lt_one.trans_le hl
  have hv : x.original ≤ e * (Real.log k / k) * C.area :=
    h.variation.trans (mul_le_mul_of_nonneg_left h.area (by positivity))
  have hh : x.modified ≤ x.degree * (k ^ 2 / 2 * x.original) + x.disks * extra C H k :=
    le_of_forall_pos_le_add h.holes
  have hc : (x.disks : ℝ) ≤ C.count * (x.degree : ℝ) := by exact_mod_cast h.count
  have hu := extra_nonneg C H k
  rw [FieldEnergy.error, div_le_iff₀ (by positivity), cost, add_mul]
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [mul_add]
  apply add_le_add
  · calc
      _ ≤ 2 * (x.degree * (k ^ 2 / 2 * (e * (Real.log k / k) * C.area))) := by
        gcongr
      _ = _ := by field_simp
  · calc
      _ ≤ 2 * (C.count * (x.degree : ℝ) * extra C H k) := by gcongr
      _ ≤ 2 * (C.count * (x.degree : ℝ) * extra C H k) * (k * Real.log k) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hk hl)
      _ = _ := by ring
/-- With the hole exponent fixed strictly above the growth
exponent, the cost per lift tends to zero. -/
theorem extra_small (hH : C.growth < H) : Tendsto (extra C H) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℝ => 2 * (H - C.growth) * k) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) tendsto_id
  have hu := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul C.factor
  rw [mul_zero] at hu
  refine hu.congr fun k => ?_
  simp only [Function.comp_apply, extra, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  push_cast
  ring_nf

variable {l : Filter ℕ} {K E : ℕ → ℝ}

theorem cost_small (hH : C.growth < H) (hk : Tendsto K l atTop) (he : Tendsto E l (𝓝 0)) :
    Tendsto (fun i => cost C H (K i) (E i)) l (𝓝 0) := by
  have ht := (he.mul_const C.area).add (((extra_small hH).comp hk).const_mul (2 * C.count : ℝ))
  simpa only [cost, Function.comp_def, zero_mul, mul_zero, add_zero] using ht

/-- Uniform version of the energy bound over a family of labels.
The labels and covers may vary freely with the index. -/
theorem uniform {Γ : ℕ → Type*} (x : ∀ i, Γ i → FieldEnergy)
    (hH : C.growth < H) (hk : Tendsto K l atTop) (he : Tendsto E l (𝓝 0))
    (hn : ∀ᶠ i in l, 0 ≤ E i)
    (hx : ∀ᶠ i in l, ∀ z, (x i z).Estimate C H (K i) (E i)) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ z, (x i z).error (K i) ≤ ε := by
  intro ε hε
  filter_upwards [hx, hn, hk.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp hk).eventually_ge_atTop 1,
    (cost_small hH hk he).eventually_lt_const hε] with i hi he' hki hli ht
  exact fun z => ((hi z).error_le hki hli he').trans ht.le

variable {w : Survey} (r : w.Schedule) (l : Filter ℕ)

/-- The energy data for one arithmetic schedule. Each label set
is finite, with no uniform cardinality bound. The data are fixed
before the dyadic mode or any replica threshold. The energy uses
arithmetic scale k, which is the square of the geometric label in
the two-copy presentation (Register.scales). -/
structure Data where
  large : l ≤ atTop
  k : ℕ → ℕ
  square : ∀ i, k i = r.scale i ^ 2
  Γ : ℕ → Type
  [finite : ∀ i, Finite (Γ i)]
  x : ∀ i, Γ i → FieldEnergy
  C : Constants
  H : ℝ
  sep : C.growth < H
  rate : ℕ → ℝ
  vanishes : Tendsto rate l (𝓝 0)
  nonneg : ∀ᶠ i in l, 0 ≤ rate i
  estimate : ∀ᶠ i in l, ∀ z, (x i z).Estimate C H (k i) (rate i)

attribute [instance] Data.finite

variable {r l} (d : Data r l)

/-- The arithmetic scale diverges on the chosen filter. -/
theorem Data.grows : Tendsto (fun i => (d.k i : ℝ)) l atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop_mono _ (r.strictMono.tendsto_atTop.mono_left d.large)
  intro i
  rw [d.square]
  exact Nat.le_self_pow (by decide) _

variable [l.NeBot]

/-- Produce the calibration used in the two-list comparison from
the estimates of the fields at the chosen scales. -/
def Data.calibration : Calibration r where
  l := l
  large := d.large
  Γ := d.Γ
  E i z := (d.x i z).error (d.k i)
  small := uniform d.x d.sep d.grows d.vanishes d.nonneg d.estimate
  cap := r.depth
  retained _ := le_rfl
  grows := r.grows.mono_left d.large

/-- The filter of scales is unchanged, including when prescribed
in advance for synchronization with the rank profiles. -/
@[simp] theorem Data.filter_eq : d.calibration.l = l := rfl

/-- The scalar restrictions need only hold eventually at every
fixed mode. The common amplitude can then be chosen on this
very filter. -/
theorem Data.choose {ok : ℕ → ℕ → Prop} (ho : ∀ n, ∀ᶠ i in l, ok i n) :
    ∃ a : d.calibration.Amplitudes,
      (∀ᶠ i in l, Calibration.Usable (r := r) ok i (a.m i)) ∧
      Tendsto (fun i => Amplitude.dyadic (a.m i) * Real.log (d.k i)) l atTop := by
  obtain ⟨a, ha⟩ := d.calibration.choose_dyadic (ok := ok) ho
  refine ⟨a, ha, ?_⟩
  have ht := (Calibration.high (a := a) ha).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  apply ht.congr'
  filter_upwards with i
  rw [d.square, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  ring

end Holes
end
end SectionConjecture.LogBound.Flags
