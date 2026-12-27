import SectionConjecture.LogBound.JointPlan.Centres.GenericSlope
import SectionConjecture.LogBound.JointPlan.Centres.ThermalGrids

/-!
# Traces of a grid as standard parts of ordinary defects

The nonstandard part of `Proof-GridProfiles` §5 (blueprint, #2332), for the generic limit of the
exponent of §14, `trperiod.tex` 1176–1180.

* `unitDefect w k P x`: the ordinary defect from the scaled state `exp (-k ^ x) • w (P, P)` to
  `w (-P, -P)`, in units of `(4 P + 1) log k / 2` and clipped to `[0, 1]`;
* `st_starDefect`: at a standard box `P` on which the sheet is sound for a grid system `m`, the
  standard part of the transferred defect is `(m.trace P β + 2 P) / (4 P + 1)`;
* `st_starEnvelope`: the same for the running supremum of the defects over the exponents;
* `trace_eq_of_slope`: traces at exponents with the same standard part agree, if the running
  suprema have a bounded slope up to an infinitesimal error.
-/

namespace SectionConjecture.LogBound.GenericExponent

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid PadCalculus ValuedLattice RealAPI
open Filter Topology

/-- `Proof-GridProfiles` §5: the defect from `exp (-k ^ x) • w (P, P)` to `w (-P, -P)`, in units of
`(4 P + 1) log k / 2` and clipped to `[0, 1]`. -/
def unitDefect {A : Arena} (w : LocalScale A) (k : ℝ) (P : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 ((((w (P, P)).wire (((Real.exp (-(k ^ x)) : ℝ) : ℂ) • 1)).D
    (w (-P, -P))).toReal / (1 / 2 * Real.log k) / (4 * P + 1)))

theorem unitDefect_mem {A : Arena} (w : LocalScale A) (k : ℝ) (P : ℕ) (x : ℝ) :
    unitDefect w k P x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The running supremum of `unitDefect` over the exponents. -/
def envelope {A : Arena} (w : LocalScale A) (k : ℝ) (P : ℕ) (x : ℝ) : ℝ :=
  upperEnv (unitDefect w k P) x

section Star

variable [M : World] {a : ★ Arena}

/-- The transfer of `unitDefect`, at an internal box. -/
def starDefect (w : Sheet a) (k : ★ ℝ) (n : ★ ℕ) (x : ★ ℝ) : ★ ℝ := ☆(unitDefect w k n x)

/-- The transfer of `envelope`, at an internal box. -/
def starEnvelope (w : Sheet a) (k : ★ ℝ) (n : ★ ℕ) (x : ★ ℝ) : ★ ℝ := ☆(envelope w k n x)

/-- The transfer of `2 ^ n`, at an internal exponent. -/
def starPow (n : ★ ℕ) : ★ ℝ := ☆((2 : ℝ) ^ n)

end Star

/-- The transferred defect, in terms of the operations on internal states. -/
private theorem starDefect_eq : ∀ᵂ M, ∀ {a : ★ Arena} (w : Sheet a) (k : ★ ℝ) (n : ★ ℕ)
    (x : ★ ℝ), starDefect w k n x =
      max 0 (min 1 (((cell w (n : ★ ℤ) (n : ★ ℤ)).scale (pulse k x)).D
        (cell w (-(n : ★ ℤ)) (-(n : ★ ℤ))) / (1 / 2 * sLog k) / (4 * (n : ★ ℝ) + 1))) := by
  eventually M =>
  intro a w k n x
  unfold starDefect pulse
  transfer +merge
  simp [unitDefect]

private theorem D_nonneg : ∀ᵂ M, ∀ {a : ★ Arena} {t : Temp} (x y : Roll a t .unit),
    0 ≤ x.D y := by
  eventually M =>
  intro a t x y
  transfer
  exact ENNReal.toReal_nonneg

section Grid

variable [M : World] [Arith M] [BandRules M] {k : ★ ℝ} {a : ★ Arena} {c : ℕ}
  (m : GridSystem k a c)

omit [BandRules M] in
private theorem limited_two_mul (P : ℕ) : Limited (2 * (P : ★ ℝ)) :=
  (Limited.ofNat 2).mul (Limited.natCast P)

private theorem limited_tally (P : ℕ) (β : ★ ℝ) : Limited (tally (m.imageAt P β)) :=
  Limited.between (show Limited (tally (m.lo P)) by simpa using limited_two_mul P)
    (show Limited (tally (m.hi P)) by simpa using limited_two_mul P) (ht_mono (le_active ..))
    (ht_mono ((pulse_soft m.huge_k β).active_le (m.lo_hi P)))

/-- A trace lies between the heights of the two corners. -/
theorem trace_le (P : ℕ) (β : ★ ℝ) : m.trace P β ≤ 2 * P := by
  have h := (limited_tally m P β).st_mono (limited_two_mul P) ((ht_mono
    ((pulse_soft m.huge_k β).active_le (m.lo_hi P))).trans_eq (m.ht_hi P))
  rwa [(Limited.ofNat 2).st_mul (Limited.natCast P), st_ofNat, st_natCast] at h

/-- Traces are nonincreasing in the exponent. -/
theorem trace_antitone (P : ℕ) : Antitone (m.trace P) := fun _ _ h =>
  (limited_tally m P _).st_mono (limited_tally m P _)
    (ht_mono (active_compare (pulse_ne _ _) (pulse_ne _ _) (pulse_anti m.huge_k h) _ _))

/-- The normalized trace from the unrounded gap `r`: clipping to `[0, 1]` has no effect. -/
private theorem st_clip (P : ℕ) (x : ★ ℝ) {r : ★ ℝ} (hr₀ : 0 ≤ r)
    (hgap : gap (scale (pulse k x) (m.hi P)) (m.lo P) = trim r) :
    st (max 0 (min 1 (r / (4 * (P : ★ ℝ) + 1)))) = (m.trace P x + 2 * P) / (4 * P + 1) := by
  have htal : tally (m.imageAt P x) = -(2 * P) + trim r := by
    rw [GridSystem.imageAt, ht_active, m.ht_lo, hgap]
  have hlt : Limited (trim r) := by
    have h := (limited_tally m P x).add (limited_two_mul P)
    rwa [htal, neg_add_cancel_comm] at h
  have hl : Limited r := limited_trim.1 hlt
  have htr : m.trace P x + 2 * P = st r := by
    rw [GridSystem.trace, htal, (limited_two_mul P).neg.st_add hlt, st_neg,
      (Limited.ofNat 2).st_mul (Limited.natCast P), st_ofNat, st_natCast, trim_of_limited hl,
      st_map_real]
    ring
  have hP : Limited (4 * (P : ★ ℝ) + 1) :=
    ((Limited.ofNat 4).mul (Limited.natCast P)).add .one
  have hPst : st (4 * (P : ★ ℝ) + 1) = 4 * P + 1 := by
    rw [((Limited.ofNat 4).mul (Limited.natCast P)).st_add .one,
      (Limited.ofNat 4).st_mul (Limited.natCast P), st_ofNat, st_natCast, st_one]
  have hP₀ : (0 : ★ ℝ) < 4 * P + 1 := by positivity
  have hlt' : r < 4 * P + 1 := hl.lt_of_st_lt hP (by
    rw [hPst, ← htr]
    linarith [trace_le m P x])
  have hPt : ¬ Tiny (4 * (P : ★ ℝ) + 1) := not_tiny_of_st_ne_zero (by rw [hPst]; positivity)
  rw [min_eq_right ((div_le_one hP₀).2 hlt'.le), max_eq_right (div_nonneg hr₀ hP₀.le),
    hl.st_div hPt, hPst, htr]

end Grid

/-- `Proof-GridProfiles` §5: at a standard box on which the sheet is sound, the transferred defect
is limited and its standard part is the normalized trace. -/
theorem st_starDefect : ∀ᵂ M, ∀ [BandRules M] {k : ★ ℝ} {a : ★ Arena} {c : ℕ}
    (m : GridSystem k a c) (w : Sheet a) (P : ℕ),
    m.Sound (I := Unit) (cellAt w (north P)) (m.hi P) →
    m.Sound (I := Unit) (cellAt w (south P)) (m.lo P) → ∀ x : ★ ℝ,
      st (starDefect w k (P : ★ ℕ) x) = (m.trace P x + 2 * P) / (4 * P + 1) := by
  eventually M =>
  intro _ k a c m w P hhi hlo x
  have hz : (((P : ★ ℕ) : ★ ℤ)) = ((P : ℤ) : ★ ℤ) := by
    rw [Int.cast_natCast, ← NumFacts.num_eq P]
    rfl
  have hz' : (-((P : ℤ) : ★ ℤ)) = ((-(P : ℤ) : ℤ) : ★ ℤ) := by simp
  have hn : (((P : ★ ℕ) : ★ ℝ)) = (P : ★ ℝ) := by
    rw [← NumFacts.num_eq P]
    rfl
  rw [‡starDefect_eq w k P x, hz, hn, hz']
  have hgap := (hhi.scale (pulse_ne k x)).gap hlo
  rw [Temp.unit, ‡GridRefinement.rig_w, zoom_apply] at hgap
  exact st_clip m P x (div_nonneg (‡D_nonneg _ _)
    (mul_nonneg (by norm_num) (log_pos m.huge_k.one_lt).le)) hgap

/-- The running supremum lies between the defect at `x` and the defects at larger exponents, up to
any positive error. -/
private theorem starEnvelope_spec : ∀ᵂ M, ∀ {a : ★ Arena} (w : Sheet a) (k : ★ ℝ) (n : ★ ℕ)
    (x ε : ★ ℝ), 0 ≤ x → x ≤ 1 → 0 < ε → starDefect w k n x ≤ starEnvelope w k n x ∧
      ∃ y, x ≤ y ∧ starEnvelope w k n x ≤ starDefect w k n y + ε := by
  eventually M =>
  intro a w k n x ε h₀ h₁ hε
  unfold starDefect starEnvelope
  transfer +merge [h₀, h₁, hε]
  refine ⟨le_upperEnv (unitDefect_mem w k n) ⟨h₀, h₁⟩, ?_⟩
  obtain ⟨y, -, hy⟩ := exists_upperEnv_le (unitDefect_mem w k n) ⟨h₀, h₁⟩ hε
  exact ⟨y, hy⟩

private theorem starDefect_mem : ∀ᵂ M, ∀ {a : ★ Arena} (w : Sheet a) (k : ★ ℝ) (n : ★ ℕ)
    (x : ★ ℝ), 0 ≤ starDefect w k n x ∧ starDefect w k n x ≤ 1 := by
  eventually M =>
  intro a w k n x
  unfold starDefect
  transfer +merge
  exact unitDefect_mem w k n x

private theorem starEnvelope_mem : ∀ᵂ M, ∀ {a : ★ Arena} (w : Sheet a) (k : ★ ℝ) (n : ★ ℕ)
    (x : ★ ℝ), 0 ≤ starEnvelope w k n x ∧ starEnvelope w k n x ≤ 1 := by
  eventually M =>
  intro a w k n x
  unfold starEnvelope
  transfer +merge
  exact upperEnv_mem (unitDefect_mem w k n) x

/-- `Proof-GridProfiles` §5: the running supremum of the transferred defects over the exponents has
the same standard part, since traces are nonincreasing. -/
theorem st_starEnvelope : ∀ᵂ M, ∀ [BandRules M] {k : ★ ℝ} {a : ★ Arena} {c : ℕ}
    (m : GridSystem k a c) (w : Sheet a) (P : ℕ),
    m.Sound (I := Unit) (cellAt w (north P)) (m.hi P) →
    m.Sound (I := Unit) (cellAt w (south P)) (m.lo P) → ∀ x : ★ ℝ, 0 ≤ x → x ≤ 1 →
      st (starEnvelope w k (P : ★ ℕ) x) = (m.trace P x + 2 * P) / (4 * P + 1) := by
  eventually M =>
  intro _ k a c m w P hhi hlo x h₀ h₁
  have hst := ‡st_starDefect m w P hhi hlo
  have hd (y : ★ ℝ) : Limited (starDefect w k (P : ★ ℕ) y) :=
    Limited.one.of_le (‡starDefect_mem w k _ y).1 (‡starDefect_mem w k _ y).2
  have he : Limited (starEnvelope w k (P : ★ ℕ) x) :=
    Limited.one.of_le (‡starEnvelope_mem w k _ x).1 (‡starEnvelope_mem w k _ x).2
  have hk : Tiny k⁻¹ := m.huge_k.inv
  obtain ⟨h, y, hxy, hy⟩ := ‡starEnvelope_spec w k (P : ★ ℕ) x k⁻¹ h₀ h₁
    (inv_pos.2 m.huge_k.pos)
  refine le_antisymm ?_ (hst x ▸ (hd x).st_mono he h)
  have h₂ := he.st_mono ((hd y).add hk.limited) hy
  rw [(hd y).st_add hk.limited, hk.st_zero, add_zero, hst y] at h₂
  refine h₂.trans ?_
  gcongr
  exact trace_antitone m P hxy

private theorem starPow_succ : ∀ᵂ M, ∀ n : ★ ℕ, starPow (n + 1) = 2 * starPow n := by
  eventually M =>
  intro n
  unfold starPow
  transfer +merge
  norm_num [pow_succ, mul_comm]

private theorem starPow_zero : ∀ᵂ M, starPow 0 = 1 := by
  eventually M =>
  unfold starPow
  transfer
  norm_num

/-- The weights `2 ^ P` are limited at a standard `P`. -/
private theorem limited_starPow : ∀ᵂ M, ∀ P : ℕ, Limited (starPow (P : ★ ℕ)) := by
  eventually M =>
  have h₀ := ‡starPow_zero
  have h₁ := ‡starPow_succ
  intro P
  induction P with
  | zero => rw [Nat.cast_zero, h₀]; exact .one
  | succ P ih => rw [Nat.cast_succ, h₁]; exact (Limited.ofNat 2).mul ih

/-- `Proof-GridProfiles` §5: if at an internal exponent `y` with standard part in `(0, 1)` the
running suprema have slope at most `2 ^ (P + 1) K` up to an infinitesimal error, then `y` is generic
for every grid system on which the sheet is sound at the standard corners. -/
theorem generic_of_slope : ∀ᵂ M, ∀ [BandRules M] {k : ★ ℝ} {a : ★ Arena} {c : ℕ}
    (m : GridSystem k a c) (w : Sheet a),
    (∀ P : ℕ, m.Sound (I := Unit) (cellAt w (north P)) (m.hi P) ∧
      m.Sound (I := Unit) (cellAt w (south P)) (m.lo P)) →
    ∀ {y e : ★ ℝ} (K : ℕ), 0 < st y → st y < 1 → Tiny e →
      (∀ (n : ★ ℕ) (x : ★ ℝ), |starEnvelope w k n x - starEnvelope w k n y| ≤
        2 * starPow n * (K * |x - y| + e)) →
      m.Generic y := by
  eventually M =>
  intro _ k a c m w hw y e K h₀ h₁ he hslope
  have hy : Limited y := limited_of_st_ne_zero h₀.ne'
  have key (P : ℕ) {β : ★ ℝ} (hβ : Limited β) (hs : st β = st y) : m.trace P β = m.trace P y := by
    have hmem {z : ★ ℝ} (hz : Limited z) (h : st z = st y) : 0 ≤ z ∧ z ≤ 1 :=
      ⟨(pos_of_st_pos (h ▸ h₀)).le, (hz.lt_of_st_lt .one (by rwa [h, st_one])).le⟩
    have hl {z : ★ ℝ} : Limited (starEnvelope w k (P : ★ ℕ) z) :=
      Limited.one.of_le (‡starEnvelope_mem w k _ z).1 (‡starEnvelope_mem w k _ z).2
    have ht : Tiny (starEnvelope w k (P : ★ ℕ) β - starEnvelope w k (P : ★ ℕ) y) :=
      (((Limited.ofNat 2).mul (‡limited_starPow P)).mul_tiny (((Limited.natCast K).mul_tiny
        ((st_eq_iff_tiny_sub hβ hy).1 hs).abs).add he)).of_abs_le (hslope P β)
    have h := (st_eq_iff_tiny_sub hl hl).2 ht
    rw [‡st_starEnvelope m w P (hw P).1 (hw P).2 β (hmem hβ hs).1 (hmem hβ hs).2,
      ‡st_starEnvelope m w P (hw P).1 (hw P).2 y (hmem hy rfl).1 (hmem hy rfl).2,
      div_left_inj' (by positivity)] at h
    linarith
  refine ⟨h₀, h₁, fun h => ?_⟩
  obtain ⟨P, h⟩ := Set.mem_iUnion.1 h
  obtain ⟨q, ⟨β, hβ, hs, h₂⟩, γ, hγ, hs', h₃⟩ := Set.mem_iUnion.1 h
  rw [key P hβ hs] at h₂
  rw [key P hγ hs'] at h₃
  exact lt_asymm h₂ h₃

/-- `Proof-GridProfiles` §5: an ordinary slope inequality for the running suprema of a sequence of
sheets, uniform in the box and the exponent, holds at an internal index. -/
theorem star_slope {e : ℕ → Engine} (w : ∀ i, LocalScale (e i).arena) (u : ℕ → ℕ) (K : ℕ)
    (σ δ : ℕ → ℝ) (h : ∀ i P x, |envelope (w i) (u i) P x - envelope (w i) (u i) P (σ i)| ≤
      2 * 2 ^ P * (K * |x - σ i| + δ i)) :
    ∀ᵂ M, ∀ (i n : ★ ℕ) (x : ★ ℝ),
      |starEnvelope (a := engineArena ☆(e i)) ☆(w i) (Active.value u i) n x -
        starEnvelope (a := engineArena ☆(e i)) ☆(w i) (Active.value u i) n
          (Active.Stage.sample σ i)| ≤
      2 * starPow n * (K * |x - Active.Stage.sample σ i| + Active.Stage.sample δ i) := by
  eventually M =>
  intro i n x
  unfold starPow starEnvelope Active.value Active.Stage.sample engineArena
  rw [‡(Active.Stage.cast_nat K)]
  transfer +merge
  exact h i n x

end

end SectionConjecture.LogBound.GenericExponent
