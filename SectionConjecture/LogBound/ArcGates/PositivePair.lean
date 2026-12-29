import SectionConjecture.LogBound.ArcGates.PositivePowers
import SectionConjecture.LogBound.ArcGates.Composite

/-!
# Storing both changes of code with nonnegative digit powers

Pocode 98–105, 148–188 and 222–242. Charge each of the two steps at
its own offset, with the common positive envelope for the digits.
The middle endpoint and the two fresh slots are those of
`stored_arcPairUnit_of_ramp`.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open ScalarGates FullRows
open Equiv (Perm)

set_option autoImplicit false

variable {L K Λ : Type} [Fintype L] [Field K] [CharZero K] {N : ℕ} [NeZero N]
  [Fintype Λ] [DecidableEq Λ]

variable {J : Type} [Fintype J] [NumberField K] {B' : Type} [Fintype B'] [DecidableEq B']
  {A : Type} [Fintype A] [DecidableEq A]
  (φ : K →+* qbar) {e : L → ℕ+} (s : GrowthBudget K e) (D E : ℕ) {ζ : K}
  (hζ : IsPrimitiveRoot ζ N)
  {P : (A × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
  {P₂ : ((A ⊕ B') × ZMod N → ZMod N) → Perm Λ} (hP₂ : ∀ d d', P₂ (d + d') = P₂ d * P₂ d')
  {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d') (d : ℕ)
  (hdiff : ∀ χ, projector ζ P χ ≠ 0 →
    ∀ a, Radicals.cyclicDifference^[d] (fun b => χ (a, b)) = 0)
  (hdiff₂ : ∀ χ, projector ζ P₂ χ ≠ 0 →
    ∀ a, Radicals.cyclicDifference^[d] (fun b => χ (a, b)) = 0)
  (u : L) {i : A → L → ℤ} (hi : ∀ a, 0 ≤ i a) {iB : B' → L → ℤ} (hiB : ∀ c, 0 ≤ iB c)
  (x : J → K) {b : A → J → ℕ} {bB : B' → J → ℕ} {B : J → ℝ} {deg : A → ℕ} {degB : B' → ℕ}
  {r₀ W : ℝ} (hr₀ : 0 < r₀) (hr : ∀ a, r₀ ≤ rampDeg e u (i a))
  (hrB : ∀ c, r₀ ≤ rampDeg e u (iB c))
  (hb : ∀ a j, (b a j : ℝ) ≤ rampDeg e u (i a) * B j)
  (hbB : ∀ c j, (bB c j : ℝ) ≤ rampDeg e u (iB c) * B j)
  (hdeg : ∀ a, (deg a : ℝ) ≤ W * rampDeg e u (i a))
  (hdegB : ∀ c, (degB c : ℝ) ≤ W * rampDeg e u (iB c))
  [DecidableEq L] {t : L} {θ ρ c₂ : K} (hρ : ρ ≠ 0) (h1 : 1 + θ ≠ 0) (hc₂ : c₂ ≠ 0)
  (ht : ∀ v σ, 10 * wild v N + log ‖σ (1 + θ)⁻¹‖ ≤ s.h v σ t)
  (hu : ∀ v (σ : K →+* completedAt v),
    rampSlope v N d r₀ W (positiveEnvelope B x σ) (arcCentreBound N c₂ ρ v σ) ≤ s.h v σ u)

include hζ hdiff hdiff₂ hi hiB hr₀ hr hrB hb hbB hdeg hdegB h1 ht hu in
/-- The two cutoffs may differ. The second step retains the entire
first code and adds the new letters, all with the same digit roots. -/
theorem stored_arcPairUnit_of_positive
    (hbo₁ : ∀ v σ, arcGateCost v N A D (10 * wild v N) (log ‖σ c₂⁻¹‖)
      (log ‖σ ρ‖ + infinity v / N) ≤ s.b v σ)
    (hbo₁' : ∀ v σ, arcGateCost v N A D (10 * wild v N) (log ‖σ ρ⁻¹‖ + infinity v / N)
      (log ‖σ c₂‖) ≤ s.b v σ)
    (hbo₂ : ∀ v σ, arcGateCost v N (A ⊕ B') E (10 * wild v N)
      (log ‖σ ρ⁻¹‖ + infinity v / N) 0 ≤ s.b v σ)
    (hbo₂' : ∀ v σ, arcGateCost v N (A ⊕ B') E (10 * wild v N) 0
      (log ‖σ ρ‖ + infinity v / N) ≤ s.b v σ) :
    Stored φ (s.merge s) (upU φ (arcPairUnit D E hζ hP hP₂ hT
      (fun a => arcMon (i a) x (fun j => b a j)) deg
      (fun a => arcMon (Sum.elim i iB a) x (fun j => Sum.elim b bB a j)) (Sum.elim deg degB)
      (twoCentre c₂ hc₂) (midCentre e t N θ ρ hρ) oneCentre)) :=
  Stored.arcPair D E hζ hP hP₂ hT _ _ _ _ _ _ _
    (stored_arcGateOne φ s D hζ hP hT d hdiff
      (fun a => based_arcMon_of_rampDeg (hi a) hr₀ (hr a) x _)
      (fun v σ a => bill_arcMon_nat x σ e (s.h_nonneg v σ) (hi a) u (hb a)) hρ h1 hc₂ ht
      (fun v σ a => rootCost_ge_of_rampSlope hr₀ (hr a) (hdeg a)
        (arcCentreBound_two N c₂ ρ v σ) (arcCentreBound_nonneg N c₂ ρ v σ) (hu v σ))
      (fun v σ a => rootCost_ge_of_rampSlope hr₀ (hr a) (hdeg a)
        (arcCentreBound_mid N c₂ ρ v σ) (arcCentreBound_nonneg N c₂ ρ v σ) (hu v σ)) hbo₁ hbo₁')
    (by
      have hi' : ∀ c, 0 ≤ Sum.elim i iB c := Sum.forall.2 ⟨hi, hiB⟩
      have hr' : ∀ c, r₀ ≤ rampDeg e u (Sum.elim i iB c) := Sum.forall.2 ⟨hr, hrB⟩
      have hb' : ∀ c j, (Sum.elim b bB c j : ℝ) ≤ rampDeg e u (Sum.elim i iB c) * B j :=
        Sum.forall.2 ⟨hb, hbB⟩
      have hd' : ∀ c, ((Sum.elim deg degB c : ℕ) : ℝ) ≤ W * rampDeg e u (Sum.elim i iB c) :=
        Sum.forall.2 ⟨hdeg, hdegB⟩
      exact stored_arcGateTwo φ s E hζ hP₂ hT d hdiff₂
        (fun a => based_arcMon_of_rampDeg (hi' a) hr₀ (hr' a) x _)
        (fun v σ a => bill_arcMon_nat x σ e (s.h_nonneg v σ) (hi' a) u (hb' a)) hρ h1 ht
        (fun v σ a => rootCost_ge_of_rampSlope hr₀ (hr' a) (hd' a)
          (arcCentreBound_one N c₂ ρ v σ) (arcCentreBound_nonneg N c₂ ρ v σ) (hu v σ))
        (fun v σ a => rootCost_ge_of_rampSlope hr₀ (hr' a) (hd' a)
          (arcCentreBound_mid N c₂ ρ v σ) (arcCentreBound_nonneg N c₂ ρ v σ) (hu v σ)) hbo₂ hbo₂')

end
end SectionConjecture.LogBound.ArcGates
