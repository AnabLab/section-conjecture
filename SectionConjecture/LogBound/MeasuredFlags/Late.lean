import SectionConjecture.LogBound.Flags.Calibration

/-!
# A late replica threshold at fixed accuracy

Section 23.8. All choices made at the arithmetic stage are
preserved. The ordinary target has to work for every successful
replica past one threshold, with the calibrated amplitude.
-/

open Filter Topology
open scoped Classical

namespace SectionConjecture.LogBound.MeasuredFlags

open Flags

noncomputable section

variable {h d R t : ℕ} {η₀ C δ : ℝ}
variable {s : Survey} {r : s.Schedule} {g : Calibration r}

/-- The local assertion on a full list at one scale. The successful
replica can be chosen after the geometric approximations. -/
def Late (a : g.Amplitudes) (δ : ℝ) (i : ℕ) (f : Targets h d) (ε : ℝ) : Prop :=
  ∀ᶠ j in atTop, a.m i ≤ r.depth i →
    (∀ y, g.E i y / Amplitude.dyadic (a.m i) + Amplitude.dyadic (a.m i) ≤
      2 * Amplitude.dyadic (a.m i)) → (r.result i).success j →
        Nonempty (ReplicaTests f (δ / 100 + ε) (r.result i).cloud ((r.result i).ok j))

/-- Attach the thresholds to the original arithmetic schedule. -/
theorem calculations (a : g.Amplitudes) {l : Filter ℕ} (hl : l = g.l)
    (z : ComplexData h d R t η₀ C (l.map r.scale))
    {f : ℕ → Targets h d} (hf : Limits l f z.g)
    {e : ℕ → ℝ} (he : Tendsto e l (𝓝 0))
    (hs : ∀ᶠ i in l, Late a δ i (f i) (e i)) :
    Nonempty (g.Calculations a h d R t η₀ C δ) := by
  subst l
  choose! J hJ using fun i (h : Late a δ i (f i) (e i)) => eventually_atTop.1 h
  refine ⟨{ data := z, targets := f, limits := hf, error := e, vanishes := he
            checks := fun _ => Unit, ready := fun i _ j => J i ≤ j
            late := .of_forall fun i _ => eventually_ge_atTop _
            tests := ?_ }⟩
  filter_upwards [hs] with i hi
  intro hle hsmall j hj hready
  exact hJ i hi j (hready ()) hle hsmall hj

end
end SectionConjecture.LogBound.MeasuredFlags
