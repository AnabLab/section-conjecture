import SectionConjecture.LogBound.ScalarGates.PureRoots
import SectionConjecture.LogBound.ArcGates.Eval

/-!
# The pure step between `1` and `1 + θ − t`

manuscript/trchoice.tex §23.1 item 3 and `lem:cost4` (`fxgrid.tex` l.129–171): the pure step
of `F_tr` from the constant centre `1` to the series centre `w_mid = 1 + θ − t`, with root
`ρ (1 − t/(1+θ))^{1/N}` (`midCentre`), and the step back. There are no marked monomials.

* `pureMidBudget`: one budget for both directions. It has no pole, the slope
  `10 · wild v N + |log ‖σ (1+θ)‖_v|` in `t` alone (which pays for the binomial series of the
  root, `bill_wMidRoot`), and the offset `pureMidCost v N D (log ‖σ (ρ^N)‖_v)` of
  `PureRoots.lean`.
* `rate_pureMidBudget_b`, `rate_pureMidBudget_h`: the summed bounds over the places, through
  the heights of `ρ^N` and `1 + θ`.
* `stored_pureMidGate`, `stored_pureMidGate_back`: the step `1 → 1 + θ − t` and the step back
  are `FullRows.Stored` over every number field `K` containing `ζ_N`, `θ` and `ρ`, with this
  budget (`stored_pureArcGate`, `arcGateCost_pure_le`). The unit stored covers the gate and the
  gate back, so one theorem is enough for both directions.
* `pureMidBudget_eq_zero`: at the chosen odd prime `p ∤ N`, where `1 + θ` and `ρ` are units,
  the budget has offset and slopes zero (`arcGateCost_two_eq_zero` gives the same for the two
  gate costs themselves).
* `arcRootsConverge_midCentre`, `arcRootsConverge_oneCentre`, `arcRootsConverge_pureMid`: at
  every place, the roots of the frames at both centres converge at every tuple strictly inside
  the polydisc of the slopes (`absoluteM_of_lt` on the two Bills of `bill_wMidRoot`, then
  `arcRootsConverge_iff_absolute`).

None of these needs `ρ^N = 1 + θ`. That equality is needed only to identify the centre with
the endpoint `w_mid = 1 + θ − t` (`midCentre_pow`), and it turns the height of `ρ^N` in
`rate_pureMidBudget_b` into the height of `1 + θ`.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real ArcGates
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate rate_infinity rate_wild
  rate_abs_log)
open Equiv (Perm)

variable {L : Type} [Fintype L] [DecidableEq L] {N : ℕ} [NeZero N]

/-! ### Convergence of the roots at a strict tuple -/

section Converge

variable {K : Type} [Field K] [CharZero K] {e : L → ℕ+} {t : L} {θ ρ : K} (hρ : ρ ≠ 0)
  (h1 : 1 + θ ≠ 0) {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : L → ℝ}
  {z : L → completedAt v} {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A] {ζ : K}
  {mon : A → Puiseux L K} {deg : A → ℕ}

include h1 in
/-- **The roots at `1 + θ − t` converge** at every tuple strictly inside the polydisc of
slopes `h` whose value at `t` pays for the root of `w_mid`. -/
theorem arcRootsConverge_midCentre (ht : 10 * wild v N + log ‖σ (1 + θ)⁻¹‖ ≤ h t)
    (hz : ∀ j, ‖z j‖ < rad e h j) :
    ArcRootsConverge σ z N ζ (midCentre e t N θ ρ hρ).root mon deg :=
  (arcRootsConverge_iff_absolute σ z).2
    ⟨absoluteM_of_lt (bill_wMidRoot N θ ρ hρ h1 ht).1.quote hz () (),
      absoluteM_of_lt (bill_wMidRoot N θ ρ hρ h1 ht).2.quote hz () ()⟩

omit [DecidableEq L] in
/-- The roots at the constant centre `1` converge at every tuple. -/
theorem arcRootsConverge_oneCentre :
    ArcRootsConverge σ z N ζ (oneCentre (L := L) (K := K)).root mon deg :=
  (arcRootsConverge_iff_absolute σ z).2 ⟨by simp [oneCentre], by simp [oneCentre]⟩

end Converge

/-! ### The budget -/

section Budget

variable (K : Type) [Field K] [NumberField K]

/-- The slope in `t` of the pure step between `1` and `1 + θ − t` is summable over the
places. -/
theorem rate_pureMidSlope (N : ℕ) (θ : K) :
    Rate K (fun v σ => 10 * wild v N + |log ‖σ (1 + θ)‖|)
      (10 * (1 + log N) + 2 * height (1 + θ)) :=
  ((rate_wild K N).scale (by norm_num)).add (rate_abs_log (1 + θ))

/-- **The budget of the pure step between `1` and `1 + θ − t`**, and of the step back: no
pole, the slope `10 · wild v N + |log ‖σ (1+θ)‖|` in `t` alone, and the offset
`pureMidCost v N D (log ‖σ (ρ^N)‖)`. -/
def pureMidBudget (e : L → ℕ+) (N D : ℕ) (t : L) (θ ρ : K) : GrowthBudget K e where
  m := 0
  b v σ := pureMidCost v N D (log ‖σ (ρ ^ N)‖)
  h v σ := Pi.single t (10 * wild v N + |log ‖σ (1 + θ)‖|)
  m_nonneg := le_rfl
  b_nonneg v σ := pureMidCost_nonneg ..
  h_nonneg v σ := Pi.single_nonneg.2 (by have := wild_nonneg v N; positivity)
  b_summable := (rate_pureMidCost K N D (ρ ^ N)).summable
  h_summable j := by
    by_cases hj : j = t
    · subst hj
      simpa using (rate_pureMidSlope K N θ).summable
    · simp [Pi.single_eq_of_ne hj]

variable {K}

omit [Fintype L] in
/-- **The summed offset** of `pureMidBudget`. With `ρ^N = 1 + θ`, the height is that of
`1 + θ`. -/
theorem rate_pureMidBudget_b (e : L → ℕ+) (N D : ℕ) (t : L) (θ ρ : K) :
    Rate K (pureMidBudget K e N D t θ ρ).b
      ((2 + 20 * D) * (1 + log N) + (1 + 2 * D) * (2 * height (ρ ^ N)) +
        (3 + 2 * log N + (9 + log 2) * D) * 1) :=
  rate_pureMidCost K N D (ρ ^ N)

omit [Fintype L] in
/-- **The summed slope in `t`** of `pureMidBudget`; the slopes in the other coordinates are
zero. -/
theorem rate_pureMidBudget_h (e : L → ℕ+) (N D : ℕ) (t : L) (θ ρ : K) :
    Rate K (fun v σ => (pureMidBudget K e N D t θ ρ).h v σ t)
      (10 * (1 + log N) + 2 * height (1 + θ)) := by
  simpa [pureMidBudget] using rate_pureMidSlope K N θ

omit [Fintype L] in
theorem pureMidBudget_h_ne (e : L → ℕ+) (N D : ℕ) {t j : L} (hj : j ≠ t) (θ ρ : K)
    (v : Option Nat.Primes) (σ : K →+* completedAt v) :
    (pureMidBudget K e N D t θ ρ).h v σ j = 0 := by
  simp [pureMidBudget, Pi.single_eq_of_ne hj]

omit [Fintype L] in
/-- The slope of `pureMidBudget` in `t` pays for the root of `w_mid` (`bill_wMidRoot`). -/
theorem slope_le_pureMidBudget (e : L → ℕ+) (N D : ℕ) (t : L) (θ ρ : K)
    (v : Option Nat.Primes) (σ : K →+* completedAt v) :
    10 * wild v N + log ‖σ (1 + θ)⁻¹‖ ≤ (pureMidBudget K e N D t θ ρ).h v σ t := by
  simp only [pureMidBudget, Pi.single_eq_same, map_inv₀, norm_inv, log_inv]
  linarith [neg_le_abs (log ‖σ (1 + θ)‖)]

omit [Fintype L] [NeZero N] in
/-- **Zero at the chosen prime.** At a finite place `p ∤ N` where `1 + θ` and `ρ` are units,
`pureMidBudget` has offset zero and slopes zero. -/
theorem pureMidBudget_eq_zero (e : L → ℕ+) (D : ℕ) (t : L) {θ ρ : K} {p : Nat.Primes}
    (hN : ¬ p.val ∣ N) {σ : K →+* completedAt (some p)} (hθ : ‖σ (1 + θ)‖ = 1)
    (hρ : ‖σ ρ‖ = 1) :
    (pureMidBudget K e N D t θ ρ).b (some p) σ = 0 ∧
      (pureMidBudget K e N D t θ ρ).h (some p) σ = 0 := by
  have hw : wild (some p) N = 0 := LocalEstimates.Facet.wild_coprime hN
  have hinf : infinity (some p) = 0 := by simp [infinity]
  refine ⟨?_, ?_⟩
  · simp [pureMidBudget, pureMidCost, hw, hinf, map_pow, norm_pow, hρ]
  · have hθ' : ‖1 + σ θ‖ = 1 := by simpa using hθ
    simp [pureMidBudget, hw, hθ']

end Budget

/-! ### Stored -/

section Stored

variable {K : Type} [Field K] [NumberField K] (φ : K →+* qbar) (e : L → ℕ+) (D : ℕ) {ζ : K}
  (hζ : IsPrimitiveRoot ζ N) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {P : (PEmpty × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
  {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d')
  (t : L) {θ ρ : K} (hρ : ρ ≠ 0) (h1 : 1 + θ ≠ 0)

omit [DecidableEq L] [NumberField K] in
/-- The constant centre `1` and its inverse cost nothing, at every place and for all slopes. -/
theorem bill_oneCentre {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : L → ℝ} :
    Bill e v σ h 0 0 ((oneCentre (L := L) (K := K)).root : Puiseux L K) ∧
      Bill e v σ h 0 0 (((oneCentre (L := L) (K := K)).root⁻¹ : (Puiseux L K)ˣ) :
        Puiseux L K) :=
  ⟨by simpa [oneCentre] using (bill_one (e := e) (v := v) (σ := σ) (h := h)),
    by simpa [oneCentre] using (bill_one (e := e) (v := v) (σ := σ) (h := h))⟩

include h1 in
/-- **The pure step from `1` to `1 + θ − t` is stored** over `K`, with `pureMidBudget`, in
both directions. -/
theorem stored_pureMidGate :
    FullRows.Stored φ (pureMidBudget K e N D t θ ρ)
      (upU φ (arcGateUnit D hζ hP hT (fun a => a.elim) (fun a => a.elim) oneCentre
        (midCentre e t N θ ρ hρ))) :=
  stored_pureArcGate φ (pureMidBudget K e N D t θ ρ) D hζ hP hT _ _
    (bp := fun _ _ => 0) (bp' := fun _ _ => 0)
    (bq := fun v σ => log ‖σ ρ‖ + infinity v / N)
    (bq' := fun v σ => log ‖σ ρ⁻¹‖ + infinity v / N)
    (fun _ _ => (bill_oneCentre e).1) (fun _ _ => (bill_oneCentre e).2)
    (fun v σ => (bill_wMidRoot N θ ρ hρ h1 (slope_le_pureMidBudget e N D t θ ρ v σ)).1)
    (fun v σ => (bill_wMidRoot N θ ρ hρ h1 (slope_le_pureMidBudget e N D t θ ρ v σ)).2)
    (fun v _ => (arcGateCost_pure_le v D (abs_offset_root_sub rfl)).1)
    (fun v _ => (arcGateCost_pure_le v D (abs_offset_root_inv_sub rfl)).2)

include h1 in
/-- **The step back from `1 + θ − t` to `1` is stored** with the same budget. -/
theorem stored_pureMidGate_back :
    FullRows.Stored φ (pureMidBudget K e N D t θ ρ)
      (upU φ (arcGateUnit D hζ hP hT (fun a => a.elim) (fun a => a.elim)
        (midCentre e t N θ ρ hρ) oneCentre)) :=
  stored_pureArcGate φ (pureMidBudget K e N D t θ ρ) D hζ hP hT _ _
    (bp := fun v σ => log ‖σ ρ‖ + infinity v / N)
    (bp' := fun v σ => log ‖σ ρ⁻¹‖ + infinity v / N)
    (bq := fun _ _ => 0) (bq' := fun _ _ => 0)
    (fun v σ => (bill_wMidRoot N θ ρ hρ h1 (slope_le_pureMidBudget e N D t θ ρ v σ)).1)
    (fun v σ => (bill_wMidRoot N θ ρ hρ h1 (slope_le_pureMidBudget e N D t θ ρ v σ)).2)
    (fun _ _ => (bill_oneCentre e).1) (fun _ _ => (bill_oneCentre e).2)
    (fun v _ => (arcGateCost_pure_le v D (abs_offset_root_inv_sub rfl)).2)
    (fun v _ => (arcGateCost_pure_le v D (abs_offset_root_sub rfl)).1)

end Stored

/-! ### Convergence for the budget -/

variable {K : Type} [Field K] [NumberField K] (e : L → ℕ+) (D : ℕ) (t : L) {θ ρ : K}
  (hρ : ρ ≠ 0) (h1 : 1 + θ ≠ 0)

include h1 in
/-- **Both centres converge strictly inside the polydisc of `pureMidBudget`**, at every
place. -/
theorem arcRootsConverge_pureMid {v : Option Nat.Primes} (σ : K →+* completedAt v)
    {z : L → completedAt v} (hz : ∀ j, ‖z j‖ < rad e ((pureMidBudget K e N D t θ ρ).h v σ) j)
    {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A] {ζ : K} {mon : A → Puiseux L K}
    {deg : A → ℕ} :
    ArcRootsConverge σ z N ζ (oneCentre (L := L) (K := K)).root mon deg ∧
      ArcRootsConverge σ z N ζ (midCentre e t N θ ρ hρ).root mon deg :=
  ⟨arcRootsConverge_oneCentre,
    arcRootsConverge_midCentre hρ h1 (slope_le_pureMidBudget e N D t θ ρ v σ) hz⟩

end

end SectionConjecture.LogBound.ScalarGates
