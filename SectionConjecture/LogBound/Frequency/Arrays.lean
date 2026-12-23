import SectionConjecture.LogBound.Frequency.Scan
import SectionConjecture.LogBound.PhaseTests.Recovery

/-!
# Use the same scan in the phase recovery test

Lemmas 21.3 and 22.2, equations (21.4) and (22.1).
The rows here stand for joint lifts and markings. Each row has
its own cloud, but its actual and disk states are defined on
the same phase torus and in the same full register.
-/

open Matrix

namespace SectionConjecture.LogBound.Frequency

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.Window Schanuel.Circuit
open Flags Flags.PhaseTests MeasureTheory UnitAddTorus

variable [Presentation.Sound] {P n r d : ℕ} [NeZero P]

/-- A pair of continuous arrays before restriction to the frequency windows. -/
structure Arrays (P d : ℕ) [NeZero P] where
  /-- A single index for the full register, all windows, and both arrays. -/
  ι : Type
  W : Env ι
  m : ι → ℕ
  [size : ∀ i, NeZero (m i)]
  X : ThermalReg W.thermalScale
  actual : UnitAddTorus (Fin d) → Cell W (beltP P m ◇ X)
  disk : UnitAddTorus (Fin d) → Cell W (beltP P m ◇ X)
  centre : Fin P → Cell W (rackP m ◇ X)
  target : Fin P → Cell W (rackP m ◇ X)
  continuous_actual : Continuous actual
  continuous_disk : Continuous disk

attribute [instance] Arrays.size

private abbrev Label (d : ℕ) := Bool × UnitAddTorus (Fin d)

private def full (a : Arrays P d) : Label d → Cell a.W (beltP P a.m ◇ a.X)
  | (false, w) => a.actual w
  | (true, w) => a.disk w

private def part (a : Arrays P d) (p : Fin P) :
    Label d ⊕ Bool → Cell a.W (rackP a.m ◇ a.X)
  | .inl w => scan p (full a w)
  | .inr false => a.centre p
  | .inr true => a.target p

/-- Feed the actual scan into the recovery estimate. The contractive
property is the mean-square estimate of [S] on the same registers.
The cells live in a higher universe. Pull their distances back to
phase labels and the two comparison points. -/
def windows (a : Fin r → Arrays P d) (hr : 0 < r) (e : Fin n ≃ Fin r × Fin P) :
    Windows d n where
  rows := r
  count := P
  rows_pos := hr
  count_pos := NeZero.pos P
  index := e
  X _ := Label d
  Y _ _ := Label d ⊕ Bool
  arrayMetric j := PseudoMetricSpace.induced (full (a j)) inferInstance
  windowMetric j i := PseudoMetricSpace.induced (part (a j) i) inferInstance
  actual _ w := (false, w)
  disk _ w := (true, w)
  window _ _ := Sum.inl
  centre _ _ := .inr false
  target _ _ := .inr true
  continuous_actual j := continuous_induced_rng.2 (a j).continuous_actual
  continuous_disk j := continuous_induced_rng.2 (a j).continuous_disk
  continuous_window j i := by
    let : TopologicalSpace (Label d) := TopologicalSpace.induced (full (a j)) inferInstance
    exact continuous_induced_rng.2
      ((scan_continuous i).comp (continuous_induced_dom (f := full (a j))))
  contract j w z := meanSq_le (full (a j) w) (full (a j) z)

/-- The full estimate with the scans appearing explicitly. Boundary,
inner and central comparisons are all in the same unweighted cell metric. -/
theorem recovery (a : Fin r → Arrays P d) (hr : 0 < r) (e : Fin n ≃ Fin r × Fin P)
    {b o c : ℝ} (hb : 0 ≤ b) (ho : 0 ≤ o) (hc : 0 ≤ c)
    (first : (∫ w, meanSq (fun j => dist ((a j).actual w) ((a j).disk w)) ∂law d) ≤ b ^ 2)
    (second : ∀ j, (∫ w, meanSq (fun i =>
      dist (scan i ((a j).disk w)) ((a j).centre i)) ∂law d) ≤ o ^ 2)
    (third : ∀ j i, dist ((a j).centre i) ((a j).target i) ≤ c) :
    (∫ w, meanSq (fun z => dist (scan (e z).2 ((a (e z).1).actual w))
      ((a (e z).1).target (e z).2)) ∂law d) ≤ (b + o + c) ^ 2 :=
  (windows a hr e).recovery hb ho hc first second third

end
end SectionConjecture.LogBound.Frequency
