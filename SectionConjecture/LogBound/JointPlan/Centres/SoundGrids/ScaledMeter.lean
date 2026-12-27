import SectionConjecture.LogBound.SeedGrid.Seeds
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MeterPrices
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PathsStep
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SparsePerturbation
import OAI.NumberTheory.Transcendence.PeriodBounds.RegisterUnitsProofs

/-!
# A second scale for the phase meter

`Proof-ProbeRate` §1 (blueprint, #2349), for the Hodge grids of §23.8, `trsync.tex` 112–116.
Multiplying the exponents of a meter by a constant `c ∈ (0, 1]` turns a meter obeying the laws at
the height `k` into one obeying them at the height `k c`, except that the bound for tiny exponents
(`Meter.Laws.tiny`) must hold at the larger radius `exp (-k c)`.

* `SoundGrids.scaled`: the scaled meter;
* `SoundGrids.scaled_laws`: the laws, given the bound for tiny exponents;
* `SoundGrids.glass_scaled_laws`: the physical phase meters (`GateCosts.glass`) scaled by any
  `c ∈ [b, 1]` obey the laws with one toll that depends only on `b > 0`.
-/

namespace SectionConjecture.LogBound.GridInputs.SoundGrids

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds CuspComparison
open Schanuel.Circuit Schanuel.CAT Arena
open scoped Alphabet

variable [Digit]

/-- `Proof-ProbeRate` §1: the meter with the exponents multiplied by the constant `c`. -/
def scaled {A : Arena} (m : Meter A) (c : ℝ) : Meter A where
  fee u a p := m.fee u a (fun x q => c * p x q)

/-- On a tone, the scaled meter charges what the meter charges on the tone with the exponents
`z` multiplied by `c`. -/
theorem scaled_tone {A : Arena} (m : Meter A) (c : ℝ) {X Q : Type} [Alphabet Q] (u : ℝ) (a : A X)
    (z : X → ℂ) (w : Q → ℂ) :
    (scaled m c).fee u a (tone z w) = m.fee u a (tone (fun x => c * z x) w) := by
  have e : (fun x q => (c : ℂ) * tone z w x q) = tone (fun x => c * z x) w := by
    funext x q
    exact (mul_assoc _ _ _).symm
  exact congrArg (m.fee u a) e

/-- Scaling by a constant of absolute value at most one does not increase the gauge. -/
theorem gauge_scaled_le {X Q : Type} [Alphabet X] [Alphabet Q] {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1)
    (p : X → Q → ℂ) :
    CuspComparison.gauge (fun x q => c * p x q) ≤ CuspComparison.gauge p := by
  unfold CuspComparison.gauge
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine MixedTate.Interpolation.Law.avg_mono _ fun x _ =>
    MixedTate.Interpolation.Law.avg_mono _ fun q _ => ?_
  rw [Complex.re_ofReal_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h0 h1)

/-- `Proof-ProbeRate` §1: the laws of the scaled meter at the height `k c`, for `0 < c ≤ 1`, given
the bound for tiny exponents at the radius `exp (-k c)`. -/
theorem scaled_laws {A : Arena} [Fold A] {m : Meter A} {k c : ℝ} {toll toll' : ℝ → ℝ}
    (L : m.Laws k toll) (h0 : 0 < c) (h1 : c ≤ 1)
    (tiny : ∀ {d : ℝ}, 1 ≤ d → ∀ {X S Q : Type} [Alphabet X] [Alphabet Q] {l u : ℝ},
      l ≤ u → -d ≤ l → u ≤ d → ∀ (f : X → S) {z : X → ℂ} {w : Q → ℂ}, EvenList w →
      (∀ q, ‖w q‖ ≤ d) → (∀ x, ‖z x‖ ≤ Real.exp (-(k * c))) →
        m.fee u (reread A l u f) (tone z w) ≤ toll' d) :
    (scaled m c).Laws (k * c) toll' := by
  have norm_le (z : ℂ) : ‖(c : ℂ) * z‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  constructor
  case nonneg => exact fun u a p => L.nonneg u a _
  case zero =>
    intro Q _ X u a
    simpa only [scaled, mul_zero] using L.zero Q u a
  case neg =>
    intro X Q _ u a p
    simpa only [scaled, mul_neg] using L.neg u a _
  case add_le =>
    intro X Q _ u a p p'
    simpa only [scaled, mul_add] using L.add_le u a (fun x q => c * p x q) (fun x q => c * p' x q)
  case periodic =>
    intro X Q _ u a p p' h
    refine L.periodic u a fun x q => ?_
    simpa only [Complex.ofReal_mul, mul_assoc] using h x q
  case lip => exact fun u a b p => L.lip u a b _
  case chord_le => exact fun u v a b p t => L.chord_le u v a b _ t
  case center_le => exact fun u a p => L.center_le u a _
  case fee_run => exact fun u e a p => L.fee_run u e a _
  case perm => exact fun u a e p => L.perm u a e fun x q => c * p x q
  case pack =>
    intro X Y Q R _ _ u a b p p'
    simpa only [scaled, mul_add] using
      L.pack u a b (fun x q => c * p x q) (fun x q => c * p' x q)
  case pack_left => exact fun u a b p => L.pack_left u a b fun x q => c * p x q
  case larger => exact fun R _ X Q _ u a p => L.larger R u a fun x q => c * p x q
  case fee_refold =>
    intro X Q _ u i a p
    simpa only [scaled, mul_add] using L.fee_refold u i a fun x q => c * p x q
  case read_hot =>
    intro X S Q _ _ l u h f p hp
    exact (L.read_hot h f _ fun x y e => by simp only [hp e]).trans
      (gauge_scaled_le h0.le h1 p)
  case read_ghost =>
    intro X S Q T _ _ u l v h f g p hp
    exact (L.read_ghost u h f g _ fun x q r e => by simp only [hp x e]).trans
      (add_le_add (gauge_scaled_le h0.le h1 p) le_rfl)
  case tiny =>
    intro d hd X S Q _ _ l u h hl hu f z w sw hw hz
    rw [scaled_tone]
    exact tiny hd h hl hu f sw hw fun x => (norm_le _).trans (hz x)
  case tame =>
    intro l u h d ε he
    obtain ⟨δ, hδ, b⟩ := L.tame h d he
    refine ⟨δ, hδ, fun f z w sw hw hz => ?_⟩
    rw [scaled_tone]
    exact b f sw hw fun x => (norm_le _).trans (hz x)
  case hol =>
    intro l u h X S Q _ _ a ha p hp w sw
    simpa only [scaled_tone] using
      L.hol h a ha (fun z x => c * p z x) (fun x => analyticOnNhd_const.mul (hp x)) sw
  case lower =>
    intro X Q _ l a ha d hd z w sw hp
    rw [scaled_tone]
    refine L.lower ha hd sw fun x q => ?_
    simpa only [tone, mul_assoc] using (norm_le _).trans (hp x q)
  case transfer =>
    intro l u h X N _ a ha j
    have e : (fun x (q : ZMod N) => (c : ℂ) * cycl (k * c) j x q) = cycl k j := by
      funext x q
      have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
      rcases eq_or_ne (k : ℂ) 0 with hk | hk
      · simp [cycl, hk]
      · simp only [cycl, Complex.ofReal_mul]
        field_simp
    simpa only [scaled, e] using L.transfer h ha j

/-- `Proof-ProbeRate` §1: the bound for tiny exponents of the physical phase meters at the radius
`exp (-b k)`, for any `b > 0`, uniformly in the thermal data (`Paths.tiny` with
`b` in place of `1`). -/
theorem exists_glass_tiny {b : ℝ} (hb : 0 < b) : ∃ toll : ℝ → ℝ,
    ∀ [OriginalSpaceLaws] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
      [F.MatchedTemperature] {d : ℝ} {X S Q : Type} [Alphabet X] [Alphabet Q] {l u : ℝ},
      l ≤ u → -d ≤ l → u ≤ d → ∀ (f : X → S) {z : X → ℂ} {w : Q → ℂ}, EvenList w →
      (∀ q, ‖w q‖ ≤ d) → (∀ x, ‖z x‖ ≤ Real.exp (-b * F.k)) →
        (GateCosts.glass F).fee u (reread F.A l u f) (tone z w) ≤ toll d := by
  classical
  let := OldUnits.holds
  let := GateCosts.drip
  choose r C _ _ h using fun d : ℝ =>
    GateCosts.Paths.of_prerequisites.tiny d hb (le_max_right d 1)
  refine ⟨fun d => C d * Real.exp (-r d * b), ?_⟩
  intro _ F _ _ _ d X S Q _ _ l u hlu hl hu f z w sw hw hz
  change GateCosts.charge F u (reread F.A l u f) (tone z w) ≤ _
  let : Fintype X := Fintype.ofFinite X
  let : Fintype Q := Fintype.ofFinite Q
  rw [GateCosts.charge_zero_stage]
  have c := h d F 0 0 Q (abs_le.mpr ⟨hl, hlu.trans hu⟩) (abs_le.mpr ⟨hl.trans hlu, hu⟩) le_rfl
    _ _ _ _ (fun _ => F.warm_page 0 X) (GateCosts.chair_tap F hlu f 0)
    ((GateCosts.scale F Q).snow 0 u)
    _ (fun _ _ q => le_max_of_le_left (hw q)) (fun _ _ => sw)
    (fun t => z (t.2.2.1 t.2.2.2)) (fun _ => hz _)
  rw [GateCosts.tilt_same, mul_one] at c
  exact c.le

/-- `Proof-ProbeRate` §1, "Verification of the auxiliary measurements": the physical phase meters,
scaled by constants `c ∈ [b, 1]`, obey the laws at the heights `k c` with one common toll. -/
theorem glass_scaled_laws {b : ℝ} (hb : 0 < b) : ∃ toll : ℝ → ℝ,
    ∀ [OriginalSpaceLaws] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
      [F.MatchedTemperature] {c : ℝ}, b ≤ c → c ≤ 1 →
        (scaled (GateCosts.glass F) c).Laws (F.k * c) toll := by
  obtain ⟨t₀, -, h₀⟩ := GateCosts.PhaseCostControl.holds.ready
  obtain ⟨t, ht⟩ := exists_glass_tiny hb
  refine ⟨t, fun F _ _ _ c hc h1 => scaled_laws (h₀ F) (hb.trans_le hc) h1 ?_⟩
  intro d _ X S Q _ _ l u h hl hu f z w sw hw hz
  refine ht F h hl hu f sw hw fun x => (hz x).trans (Real.exp_le_exp.mpr ?_)
  have := mul_le_mul_of_nonneg_left hc (zero_le_one.trans F.k_one)
  linarith

end

end SectionConjecture.LogBound.GridInputs.SoundGrids
