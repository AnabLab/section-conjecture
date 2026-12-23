import SectionConjecture.LogBound.Hubs.Characters

/-!
# Uniform approximation of convergent Laurent rows

Lemma 23.4 (`thm:actual`), unit torus estimates. The coefficient
decay is needed only to make all but finitely many coefficients
small. Allow any index set and any assignment of exponents, as
needed after substitution on the common root cover.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.ThermalPrice PadicSchanuel.LocalWeights
open Tensor Tensor.Flat UltrametricAbsoluteValue
open scoped Matrix

open UnitGrid IsUltrametricDist MvPolynomial

variable {p b : ℕ} [Fact p.Prime]

namespace Laurent

variable {ι D X : Type} {B : ℝ}

private theorem sum_bound {f : ι → ℂ_[p]} {a : ℂ_[p]} (hs : HasSum f a)
    (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) : ‖a‖ ≤ B := by
  have h : Tendsto (fun s : Finset ι => ∑ i ∈ s, f i) atTop (𝓝 a) := hs
  exact le_of_tendsto h.norm (Eventually.of_forall fun _ =>
    norm_sum_le_of_forall_le_of_nonneg hB (fun i _ => hf i))

private theorem tail_bound {f : ι → ℂ_[p]} {a : ℂ_[p]} (hs : HasSum f a)
    (s : Finset ι) (hB : 0 ≤ B) (hf : ∀ i, i ∉ s → ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i - a‖ ≤ B := by
  classical
  rw [norm_sub_rev]
  have h : Tendsto (fun t : Finset ι => ∑ i ∈ t, f i) atTop (𝓝 a) := hs
  apply le_of_tendsto (h.sub_const (∑ i ∈ s, f i)).norm
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [← Finset.sum_sdiff_eq_sub ht]
  exact norm_sum_le_of_forall_le_of_nonneg hB fun i hi => hf i (Finset.mem_sdiff.mp hi).2

/-- An entrywise Laurent expansion. The series converges as a net
of finite subsums, with no fixed ordering of the exponents. -/
structure Expansion (e : ι → Fin b → ℤ) (M : ι → Matrix D X ℂ_[p])
    (T : Torus p b → Matrix D X ℂ_[p]) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  bound : ∀ i, EntrywiseNormBound (M i) B
  tail : ∀ δ : ℝ, 0 < δ → ∃ s : Finset ι, ∀ i, i ∉ s → EntrywiseNormBound (M i) δ
  sum : ∀ x j k, HasSum (fun i => M i j k * character (e i) x) (T x j k)

namespace Expansion

variable {e : ι → Fin b → ℤ} {M : ι → Matrix D X ℂ_[p]} {T : Torus p b → Matrix D X ℂ_[p]}
  (h : Expansion e M T B)

include h

/-- The sup norm on the torus is bounded by the largest coefficient bound. -/
theorem entry (x : Torus p b) : EntrywiseNormBound (T x) B := by
  refine ⟨h.nonneg, fun j k => sum_bound (h.sum x j k) h.nonneg fun i => ?_⟩
  rw [norm_mul, norm_character, mul_one]
  exact (h.bound i).2 _ _

/-- An entry is Lipschitz with the same bound, even when negative
exponents occur. -/
theorem entry_dist (j : D) (k : X) (x y : Torus p b) :
    ‖T x j k - T y j k‖ ≤ B * dist x y := by
  refine sum_bound ((h.sum x j k).sub (h.sum y j k)) (mul_nonneg h.nonneg dist_nonneg)
    (fun i => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul ((h.bound i).2 j k) (character_dist (e i) x y) (norm_nonneg _) h.nonneg

/-- Uniform continuity in the exact norm used for disk radii. -/
theorem uniform [Fintype D] [Fintype X] : UniformContinuous (fun z => vec (T z)) := by
  apply LipschitzWith.uniformContinuous (K := ⟨B, h.nonneg⟩)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg h.nonneg dist_nonneg)).mpr
    fun i => h.entry_dist i.1 i.2 x y

/-- Truncate on one finite set for the whole matrix, then clear
the negative exponents. -/
theorem approximable : Approximable T := by
  classical
  intro δ hδ
  obtain ⟨s, ht⟩ := h.tail δ hδ
  obtain ⟨r, F, hr, hF⟩ := clear_denominators (p := p) e s
  let S (z : Torus p b) := Matrix.of fun j k => ∑ i ∈ s, M i j k * character (e i) z
  refine ⟨r, fun a => ∑ i ∈ s, MvPolynomial.C (M i a.1 a.2) * F i, S, hr, ?_, ?_⟩
  · intro z
    funext a
    simp only [map_sum, map_mul, eval_C, Pi.smul_apply, smul_eq_mul, vec, S,
      Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hF z i hi, mul_left_comm]
  · intro z
    refine ⟨hδ.le, fun j k => tail_bound (h.sum z j k) s hδ.le fun i hi => ?_⟩
    rw [norm_mul, norm_character, mul_one]
    exact (ht i hi).2 j k

end Expansion

end Laurent

end
end SectionConjecture.LogBound.Hubs
