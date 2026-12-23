import SectionConjecture.LogBound.Construction.Analytic
import SectionConjecture.LogBound.Flags.Dyadic

/-!
# Testing a single amplitude on all converging centres

Equation (21.1), addendum Proposition 16 as corrected in
erratum A-1, steps 2–4. Compactness is used inside every
eligible subsequence, with its actual labels.
-/

namespace SectionConjecture.LogBound.RetainedTests

noncomputable section

open Filter Topology Flags Construction

variable {w : Survey} {r : w.Schedule} {g : Calibration r} {A : g.Amplitudes}
  {ok keep : ℕ → ℕ → Prop} {s : ℕ → ℕ}

/-- On this sequence the one initial amplitude has all the
required bounds. The extra conditions may in particular pick
out any fixed finite part of the grid. -/
structure Sequence (A : g.Amplitudes) (ok keep : ℕ → ℕ → Prop) (s : ℕ → ℕ) : Prop where
  mono : StrictMono s
  ready : ∀ i, A.Ready i (s i)
  scalar : ∀ i, Calibration.Usable (r := r) ok (s i) (A.m (s i))
  retained : ∀ i n, n ≤ i → keep n (s i)

/-- On such a sequence the original amplitudes still vanish. -/
theorem Sequence.small (v : Sequence A ok keep s) :
    Tendsto (fun i => Amplitude.dyadic (A.m (s i))) atTop (𝓝 0) :=
  Calibration.Amplitudes.small_on v.ready

/-- The temperature grows at the original logarithmic scale. -/
theorem Sequence.high (v : Sequence A ok keep s) :
    Tendsto (fun i => Amplitude.dyadic (A.m (s i)) * Real.log (r.scale (s i))) atTop atTop :=
  Calibration.high_on v.ready v.scalar

/-- The leakage tends to zero uniformly in the choice of the
seed field at every scale. -/
theorem Sequence.leakage (v : Sequence A ok keep s) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ y, g.E (s i) y / Amplitude.dyadic (A.m (s i)) +
      Amplitude.dyadic (A.m (s i)) ≤ δ := by
  have h := v.small.const_mul 2
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds hd)] with i hi y
  exact ((v.ready i).2.2 y).trans hi

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  {Γ : ℕ → Type*} {P : ∀ i, Γ i → Prop}

/-- The angle and row data underlying P are already fixed.
It suffices to check the individual estimates on converging
centres under the dyadic conditions, even if the replica and
marking both vary along the sequence. -/
theorem along (hu : ∀ᶠ i in g.l, Calibration.Usable (r := r) ok i (A.m i))
    (hk : ∀ n, ∀ᶠ i in g.l, keep n i)
    {K : Set X} (hK : IsCompact K) (centre : ∀ i, Γ i → X)
    (hc : ∀ i y, centre i y ∈ K)
    (h : ∀ s, Sequence A ok keep s → ∀ y : ∀ i, Γ (s i), ∀ x ∈ K,
      Tendsto (fun i => centre (s i) (y i)) atTop (𝓝 x) →
        ∀ᶠ i in atTop, P (s i) (y i)) :
    Along g.l P := by
  let test := fun n i => A.Ready n i ∧ Calibration.Usable (r := r) ok i (A.m i) ∧ keep n i
  refine ⟨test, fun n => (A.ready n).and (hu.and (hk n)), ?_⟩
  intro f hf ht y
  obtain ⟨x, hx, t, h₁, hv⟩ := hK.tendsto_subseq (fun i => hc (f i) (y i))
  have he (n : ℕ) : ∀ᶠ i in atTop, test n (f (t i)) :=
    h₁.tendsto_atTop.eventually (ht n)
  obtain ⟨u, h₂, -, h₃⟩ := Markings.extract_retained le_rfl he
    (show ∃ᶠ i : ℕ in atTop, True from Eventually.frequently (Eventually.of_forall fun _ => trivial))
  have hst : Sequence A ok keep (f ∘ t ∘ u) :=
    ⟨hf.comp (h₁.comp h₂), fun i => (h₃ i i le_rfl).1, fun i => (h₃ i i le_rfl).2.1,
      fun i n hin => (h₃ i n hin).2.2⟩
  exact ⟨t ∘ u, h₁.comp h₂,
    h _ hst (fun i => y (t (u i))) x hx (hv.comp h₂.tendsto_atTop)⟩

end
end SectionConjecture.LogBound.RetainedTests
