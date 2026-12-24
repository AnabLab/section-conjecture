import SectionConjecture.LogBound.TapCoordinates.Sites
import SectionConjecture.LogBound.EndpointFlags.Cloud

/-!
# The complete list of temperatures, including the bottom and the cold top

Section 20 (trmark.tex, lines 73–83). The base is at zero.
The first tap, m, records the starting top. Each subsequent
step adds u in cloud units. All sites have the same multiplier
including on the two sides of the change of marking. The placement
step z can be smaller than the upper bound W.eps.
-/

namespace SectionConjecture.LogBound.TapCoordinates

noncomputable section
open Matrix
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open Schanuel.ShiftedLattice Filter
open scoped Classical Kronecker ValuedScan
open Taps


open RaySizes JointFlags

variable [HasFullValueGroup] {ι : Type} (W : ValuedEnvironment ι) (cap : ℕ) (m u : ℝ)
  (z : ι → ℝ) (hz : ∀ i, |z i| ≤ W.eps i)

/-- Use the entire sequence of levels in its natural order. -/
def window : EndpointFlags.Profile W where
  schedule i := ⟨cap + 1, Fin.val, 0, fun j => (m + j.val * u) * z i⟩
  bound i := (|m| + cap * |u|) * W.eps i
  mild := by
    simpa only [mul_div_cancel_right₀ _ (W.eps_pos _).ne'] using
      W.mild_const (|m| + cap * |u|)
  base i := by
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    have := W.eps_pos i
    positivity
  site i j := by
    change |(m + (j.val : ℝ) * u) * z i| ≤ _
    rw [abs_mul]
    refine mul_le_mul ?_ (hz i) (abs_nonneg _) (by positivity)
    apply (abs_add_le ..).trans
    rw [abs_mul, Nat.abs_cast]
    have hj : j.val ≤ cap := Nat.le_of_lt_succ j.isLt
    gcongr

variable {cap} {X : Reg ι} {A : Type} [AddCommGroup A]
    [Finite A] {J : ι → Type} [∀ i, Fintype (J i)]

/-- The unshifted tap family for an arbitrary list of partitions. -/
def family (x : ∀ i, X i → Labels A (J i)) (v : Sites A cap) : Family W X where
  flag i := flag (x i) v 0 (fun j => (m + j.val * u) * z i)
  bound := (window W cap m u z hz).bound
  mild := (window W cap m u z hz).mild
  base := (window W cap m u z hz).base
  site := (window W cap m u z hz).site

end
end SectionConjecture.LogBound.TapCoordinates
