import SectionConjecture.LogBound.Hubs.Approximation
import SectionConjecture.LogBound.Hubs.Powers

/-!
# Uniform separation for rows with scored pivots

Lemma 23.4 (`thm:actual`) and the application of Corollary 23.5
(`cor:orduse`). For any tolerance first fix the error in the
polynomial approximation, the disk radius and the ratio of
degree to multiplicity. Then choose the hub position and
correct the polynomial at a point close to the supremum.
This avoids any uniformity assumption on convergence in the
tensor-power argument.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.ThermalPrice PadicSchanuel.LocalWeights
open Tensor Tensor.Flat UltrametricAbsoluteValue
open scoped Matrix

open UnitGrid MvPolynomial

variable {p b : ℕ} [Fact p.Prime] {D X : Type}
  [Fintype D] [Nonempty D] [DecidableEq D] [Fintype X] [Nonempty X]
  {θ C ε : ℝ}

/-- For every finite hub position use the same local price law and
the same cloud. The locations of the moving leg and the subtracted
shift can be arbitrary here. -/
theorem approximable_separated (P : NonarchimedeanPrice ℂ_[p] θ)
    (A : Layout Plane X) (T : Torus p b → Matrix D X ℂ_[p])
    {f : Reading (Torus p b) C} (ha : Approximable T)
    (hu : UniformContinuous fun z => vec (T z)) {B : ℝ} (hB : 0 < B)
    (hi : ∀ z, ∃ R : Matrix X D ℂ_[p], T z * R = 1 ∧ EntrywiseNormBound R B)
    (hfit : ∀ h, 0 ≤ h → ∃ (H : Layout Plane D) (a : ℝ), ∀ z,
      P.ρ (H.prod A) (vec (T z)) = Real.exp (f.value z h + a))
    (hsup : ∀ h, 0 ≤ h → ∀ e : ℝ, 0 < e → ∃ x, f.target h ≤ f.value x h + e)
    (hε : 0 < ε) : ∃ D, Separated f ε D := by
  have he : 0 < ε / 4 := by positivity
  obtain ⟨δ, hδ, hnear⟩ := price_near (D := D) P A he hB
  obtain ⟨ρ, hr, hd⟩ := disk_radius hu hδ
  obtain ⟨n, hn⟩ := ha.match_at hδ
  have hl : Real.exp (-(ε/2)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hε))⟩
  obtain ⟨k, hk⟩ := pay_radius hr.1 hl θ
  refine ⟨n * k, fun h hh => ?_⟩
  obtain ⟨H, a, hf⟩ := hfit h hh
  obtain ⟨x, hx⟩ := hsup h hh _ he
  obtain ⟨r, F, S, hF, hr', hS, heq, hs⟩ := hn x
  have hu' (w : Torus p b) : P.ρ (H.prod A) (fun i => eval (coords w) (F i)) =
      P.ρ (H.prod A) (vec (S w)) := by
    rw [hS w, P.smul, show ν (eval (coords w) r) = 1 from hr' w, Real.one_rpow, one_mul]
  have hx' : P.ρ (H.prod A) (fun i => eval (coords x) (F i)) =
      Real.exp (f.value x h + a) := by rw [hu', heq, hf]
  refine price_probes P (H.prod A) hr hk x F hF (hx'.symm ▸ Real.exp_pos _) ?_
  intro z hz y hy
  obtain ⟨w, rfl, hw⟩ := torus_disk z y hr.1 hr.2 hy
  obtain ⟨R, hR, hnorm⟩ := hi z
  have hdiff := (hs w).add_same (hd w z hw)
  rw [sub_add_sub_cancel] at hdiff
  unfold coords at hx'
  rw [hu', hx']
  refine (hnear H _ _ R hR hnorm hdiff).trans ?_
  rw [hf, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hx, hz]

end
end SectionConjecture.LogBound.Hubs
