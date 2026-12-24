import SectionConjecture.LogBound.OrderedBounds.Sum
import SectionConjecture.LogBound.OrderedBounds.Install

/-!
# Scaled controls for ordered gate families

Section 23. Upper bounds on the original endpoint log
sizes and on the scaled number of Taylor slots are enough.
They can depend on the fixed arithmetic sample.
-/

namespace SectionConjecture.LogBound.OrderedBounds

noncomputable section
open Matrix TorusCovariance
open OAI.NumberTheory.Transcendence PadicSchanuel LocalWeights
open UltrametricAbsoluteValue
open scoped Classical Kronecker


open Schanuel Schanuel.Presentation Filter
open scoped ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
    {R : Reg ι} {z : ι → ℝ}

variable {N : ℕ} {s : Polylogarithm.Shape} {x y : ι → Vertex s N}
    (q : ∀ i, Ordered ν (x i) (y i))

/-- Convert the two separate estimates into one hypothesis
for installing the ordered products in either direction. -/
theorem fits {B : ℝ} (hb : 0 ≤ B) (h : ∀ᶠ i in W.U, peak (q i) ≤ B)
    (ht : Fits W (fun i => (slots (q i) : ℝ))) :
    Fits W (fun i => total (q i)) := by
  obtain ⟨b, he⟩ := ht
  refine ⟨3 * b * B, ?_⟩
  filter_upwards [h, he] with i hi hi'
  calc
    W.t i * total (q i) ≤ W.t i * (3 * (slots (q i) : ℝ) * B) :=
      mul_le_mul_of_nonneg_left (majorant (q i) hi) (W.t_pos i).le
    _ = 3 * (W.t i * slots (q i)) * B := by ring
    _ ≤ 3 * b * B := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi' (by norm_num)) hb

end
end SectionConjecture.LogBound.OrderedBounds
