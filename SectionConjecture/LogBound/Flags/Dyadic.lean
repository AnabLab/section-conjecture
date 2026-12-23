import SectionConjecture.LogBound.Flags.Retention

/-!
# A common retained dyadic amplitude

Erratum A-1, preparation step 2 for (21.1). At fixed level the
scalar restrictions eventually hold. Retain *all* preceding levels.
The condition that the amplitude times the log scale grows is
used by OpenAI/math, `ZilberPink/Transport/PeriodCalibration/Conclusion.lean`,
`whisper`. Impose it before choosing the common amplitude for the
energy bound.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Flags

noncomputable section

namespace Calibration

open Amplitude

variable {w : Survey} {r : w.Schedule} (g : Calibration r)

/-- Simultaneous scalar admissibility up to the selected level,
and a lower bound for the temperature in that mode. -/
def Usable (ok : ℕ → ℕ → Prop) (i m : ℕ) : Prop :=
  (∀ n ≤ m, ok i n) ∧ (m : ℝ) ≤ dyadic m * Real.log (r.scale i)

private theorem at_level {ok : ℕ → ℕ → Prop}
    (ho : ∀ n, ∀ᶠ i in g.l, ok i n) (m : ℕ) :
    ∀ᶠ i in g.l, Usable (r := r) ok i m := by
  have hu : Tendsto (fun i => (r.scale i : ℝ)) g.l atTop :=
    (tendsto_natCast_atTop_atTop.comp r.strictMono.tendsto_atTop).mono_left g.large
  have hm : 0 < dyadic m := by unfold dyadic; positivity
  have h : ∀ᶠ i in g.l, ∀ n : Fin (m+1), ok i n := eventually_all.mpr fun n => ho n
  filter_upwards [h, (Real.tendsto_log_atTop.comp hu).eventually_ge_atTop
    ((m : ℝ) / dyadic m)] with i hi hl
  exact ⟨fun n hn => hi ⟨n, Nat.lt_succ_of_le hn⟩, (div_le_iff₀' hm).mp hl⟩

/-- Choose the mode once for the whole calibration. Even if the
admissibility condition is not monotone in the level, all required
scalar tests at and below the chosen level are available. -/
theorem choose_dyadic {ok : ℕ → ℕ → Prop} (ho : ∀ n, ∀ᶠ i in g.l, ok i n) :
    ∃ a : g.Amplitudes, ∀ᶠ i in g.l, Usable (r := r) ok i (a.m i) := by
  have h (n : ℕ) : ∀ᶠ i in g.l, ∀ j : Fin (n+1), Usable (r := r) ok i j :=
    eventually_all.mpr fun j => g.at_level ho j
  obtain ⟨J, hc, ht, hu⟩ := diagonal g.grows (P := fun i n =>
    ∀ j : Fin (n+1), Usable (r := r) ok i j) h
  obtain ⟨m, hm, h₁, h₂, h₃⟩ := common ht g.small
  have ha (i) := (hm i).trans (hc i)
  refine ⟨⟨m, fun i => (ha i).trans (g.retained i), ha, h₁, h₂, h₃⟩, ?_⟩
  exact hu.mono fun i hi => hi ⟨m i, Nat.lt_succ_of_le (hm i)⟩

variable {g} {ok : ℕ → ℕ → Prop} {a : g.Amplitudes}

/-- Growth at the calibration filter. -/
theorem high (hu : ∀ᶠ i in g.l, Usable (r := r) ok i (a.m i)) :
    Tendsto (fun i => dyadic (a.m i) * Real.log (r.scale i)) g.l atTop :=
  tendsto_atTop_mono' _ (hu.mono fun _ hi => hi.2)
    (tendsto_natCast_atTop_atTop.comp a.grows)

/-- The same growth condition holds on every retained sequence
tested by the corrected addendum Proposition 16. -/
theorem high_on {s : ℕ → ℕ} (hs : ∀ i, a.Ready i (s i))
    (hu : ∀ i, Usable (r := r) ok (s i) (a.m (s i))) :
    Tendsto (fun i => dyadic (a.m (s i)) * Real.log (r.scale (s i))) atTop atTop :=
  tendsto_atTop_mono
    (fun i => (Nat.cast_le.mpr (hs i).1).trans (hu i).2) tendsto_natCast_atTop_atTop

/-- For Proposition 16 it is enough to prove the geometric estimate
on converging centres with vanishing transport leakage. The mode,
centres and the error function are all fixed before extraction.
The only sequence hypotheses about the mode are the estimates used
in the complex argument. -/
theorem uniform_dyadic {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {labels : ℕ → Type*} {e : ∀ i, labels i → ℝ} {ε : ℝ}
    (hu : ∀ᶠ i in g.l, Usable (r := r) ok i (a.m i))
    {K : Set X} (hK : IsCompact K) (centre : ∀ i, labels i → X)
    (hc : ∀ i y, centre i y ∈ K)
    (h : ∀ s : ℕ → ℕ, StrictMono s →
      (∀ i, ∀ n ≤ a.m (s i), ok (s i) n) →
      Tendsto (fun i => dyadic (a.m (s i))) atTop (𝓝 0) →
      Tendsto (fun i => dyadic (a.m (s i)) * Real.log (r.scale (s i))) atTop atTop →
      (∀ d > (0 : ℝ), ∀ᶠ i in atTop, ∀ y,
        g.E (s i) y / dyadic (a.m (s i)) + dyadic (a.m (s i)) ≤ d) →
      ∀ y : ∀ i, labels (s i), ∀ z ∈ K,
        Tendsto (fun i => centre (s i) (y i)) atTop (𝓝 z) →
          ∀ d > ε, ∀ᶠ i in atTop, e (s i) (y i) ≤ d) :
    ∀ d > ε, ∀ᶠ i in g.l, ∀ y, e i y ≤ d := by
  apply a.uniform (keep := fun _ i => Usable (r := r) ok i (a.m i)) (fun _ => hu)
    hK centre hc
  intro s hs he hk
  have hv (i) := hk i i le_rfl
  have hd := Amplitudes.small_on he
  refine h s hs (fun i => (hv i).1) hd (high_on he hv) ?_
  intro d hp
  have ht := hd.const_mul 2
  rw [mul_zero] at ht
  exact (ht.eventually_lt_const hp).mono fun i hi y => ((he i).2.2 y).trans hi.le

end Calibration
end
end SectionConjecture.LogBound.Flags
