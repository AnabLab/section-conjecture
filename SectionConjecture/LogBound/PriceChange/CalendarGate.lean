import SectionConjecture.LogBound.PriceChange.PlayedScalar
import SectionConjecture.LogBound.ScalarSteps.CalendarPlays

/-!
# Scalar Taylor gates from measured flags

The disk exponent and the source fraction in trcal 449–495 are chosen
before the width, the recentering cap and the boundary error. Once a
calendar is measured, use the four menus of the chosen flags. Each
pair of prescribed plays gives the same gate for the displacement and
both operator estimates, with the original dual action on the endpoints
(pojunction 146–201).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit CAT MovingFlags Growth
open PeriodBounds HodgeBounds HodgeBounds.DiagramBounds RecoveryOrders Matrix
open ShiftedLattice Leakage
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames
open ScalarSteps PriceBounds
open scoped Alphabet Topology

attribute [local instance] binaryDigit registerAlphabet

section

variable {s : Shape} {b : ℕ} {A : Schanuel.StateSpace}

/-- Comparison for every compatible price system, perturbation and choice
of plays of these two measured flags. The register, endpoints and their
action are fixed before the choice of replica and endpoint markings. -/
def PaidCalendarStep (k ε M : ℝ) (w : s.Code) (i : s.Q) (u : Bool → s.Q → ℂ)
    (x : Bool → A (ComplexDigits b s.Wire)) : Prop :=
  ∀ [OriginalSpaceLaws] (g : GateScale k) [g.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws g.fuel.C)] [(binaryArena A).Fold]
    (p : g.fuel.SynchronizedShift (binaryArena A)),
    ∀ {J : ℝ}, 0 ≤ J → 1 + J ≤ M →
    ∀ v : Bool → ℕ → s.Q → ℂ, (∀ a, Tendsto (v a) g.pod.W.thermalScale.U (𝓝 (u a))) →
    (∀ a a', ∀ᶠ j in g.pod.W.thermalScale.U, EqOutside i (v a j) (v a' j)) →
    ∀ y : Bool → ∀ c : Visor.Window p, Dome g.fuel.C g.fuel.Bin
      (g.fuel.page c.n (ComplexDigits b s.Wire)),
    (∀ a, p.season.Plays (thaw p.G J (x a)) (y a)) →
    ∀ {P : ℕ} (orders : SharedOrders k P) (μ : AbsoluteValue ℂ ℝ), (∀ z, μ z = ‖z‖) →
    ∀ᶠ c : Visor.Window p in p.season.L,
      ScalarPayment g ε w i ComplexDigits.dual v orders μ c.n (fun a => y a c)

/-- The good sets and the neighbourhoods of the logarithm disks are
those of the measured labels. Only the choice of plays occurs after
the menus. -/
theorem pay_calendar {D H k ε ρ M τ ζ B : ℝ} {C E : ℕ} {w : s.Code} {i : s.Q}
    {u : Bool → s.Q → ℂ} {x : Bool → A (ComplexDigits b s.Wire)}
    (supply : DiskEstimates s C E τ H) (hH : 100 ≤ H) (hscale : H = 2 * ρ * k ^ 9)
    (fee : ∀ m : ℕ, 3 * 10 ^ 6 * (signal k (m + 3) * ρ) ≤ ε * signal k m)
    (budget : ErrorBudget ρ (stripDepth (40 * M * √D) ρ) (stripDepth (40 * M * √D) ζ)
      (B * 2) ζ τ τ)
    (order : H ^ E ≤ ((2 ^ b : ℕ) : ℝ)) (code : s.CodeBounds w (H ^ C))
    (ends : ∀ a, s.AdmissibleEndpoint w H (u a)) (off : ∀ a b, EqOutside i (u a) (u b))
    (menu : Bool → Bool → Finset (s.Label w i (2 ^ b)))
    (labels : ∀ a b, ReturnLabels τ H E (menu a b) (u a) (u b))
    (plays : CalendarPlays k D B ρ τ x menu) :
    PaidCalendarStep k ε M w i u x := by
  intro _ g _ _ _ p J hJ hM v drift fixed y hy P orders μ hμ
  have fetch (a b) : ∃ B', ∀ᶠ j in g.pod.W.thermalScale.U,
      HasLogDisks H B' (menu a b) (v a j) (v b j) := by
    obtain ⟨B', hb⟩ := (labels a b).fetch
    refine ⟨B', ?_⟩
    filter_upwards [((drift a).prodMk_nhds (drift b)).eventually hb, fixed a b] with j hj fix
    exact hj fix
  filter_upwards [plays p rfl hJ hM budget.zeta_pos y hy] with c hc
  exact scalar_payment_of_menu g c.n supply hH hscale fee budget order code ends off drift fixed
    (fun a => y a c) orders μ hμ menu (fun a b => (labels a b).test) fetch hc

end

/-- Keep the common scale and the two graded flag bounds with the gate.
They allow the endpoint of one code to be compared with the start of
another code before the representatives are chosen. -/
theorem calendar_gate_bounds (s : Shape) (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (ρ : ℝ) (E : ℕ), 0 < ρ ∧ ∀ [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
      {K S : LogScale B.U} {N R : ℕ} {η M L : ℝ} (F : Measurement B K S N R η),
      MatrixModels.Fits B K N R → 10 * E + 10 * s.R ≤ N → 0 ≤ M →
      ∀ (c : ι → s.Code) (j : ι → s.Q) (u : ι → Bool → s.Q → ℂ),
      (∀ᶠ i in B.U, s.CodeBounds (c i) (K.height i ^ C)) →
      (∀ᶠ i in B.U, ∀ t q, ‖u i t q‖ ≤ L * K.height i ^ 4) →
      (∀ᶠ i in B.U, ∀ t, ∀ d ∈ s.support (c i), ‖spin (dot d (u i t))‖ ≤ 1 / 2) →
      (∀ᶠ i in B.U, ∀ a b, EqOutside (j i) (u i a) (u i b)) →
      ∀ᶠ i in B.U, PaidCalendarStep (K.height i) ε M (c i) (j i) (u i)
        (fun a => calendarFlag F E c (fun i => u i a) i) ∧
        ∀ a, s.GradedGLBounds (2 * ρ * K.height i ^ 9) E (s.flag (c i) (u i a)) := by
  obtain ⟨ρ, E, hr, fee, first⟩ := strip_schedule s C he
  refine ⟨ρ, E, hr, ?_⟩
  intro _ ι B K S N R η M L F fit room hm c j u code size letters off
  obtain ⟨D, P, hd, hp, radius, width⟩ := calendar_parameters s R
  obtain ⟨ζ, _, later⟩ := first D M hd hm
  obtain ⟨τ, budget, last⟩ := later P hp
  have supply : ∀ᶠ i in B.U, DiskEstimates s C E τ (2 * ρ * K.height i ^ 9) :=
    (K.grows.eventually last).mono fun _ h => h.2.2.1
  have offers := calendar_offers F fit room hr budget.tau_pos hd radius width
    supply code j size letters off
  have wide : 5 * E ≤ R := by
    have := fit.big
    omega
  filter_upwards [offers, K.grows.eventually last, K.grows.eventually (height_range hr L),
    calendar_order (K := K) wide, code, size, letters, off] with i hi h range order hc hs hl ho
  obtain ⟨menu, ends, labels, plays⟩ := hi
  have inputs := height_inputs (zero_le_two.trans h.1) range hc (hs false) (hl false) order
  refine ⟨?_, fun a => h.2.2.1.port inputs.1 (ends a)⟩
  intro _ g
  exact pay_calendar h.2.2.1 h.2.1 rfl (fee _ h.1) budget inputs.2.2 inputs.1 ends ho
    menu labels plays g
/-- The measured scalar gate at height `2 * ρ * k ^ 9` (trcal 449–495,
pojunction 146–201). Only the disk exponent is needed before choosing
the measurement. The code, angle and endpoints may all move with the
index. The final bound is uniform over all recenterings within the
prescribed cap and all endpoint markings. -/
theorem calendar_gate (s : Shape) (C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ E : ℕ, ∀ [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
      {K S : LogScale B.U} {N R : ℕ} {η M L : ℝ} (F : Measurement B K S N R η),
      MatrixModels.Fits B K N R → 10 * E + 10 * s.R ≤ N → 0 ≤ M →
      ∀ (c : ι → s.Code) (j : ι → s.Q) (u : ι → Bool → s.Q → ℂ),
      (∀ᶠ i in B.U, s.CodeBounds (c i) (K.height i ^ C)) →
      (∀ᶠ i in B.U, ∀ t q, ‖u i t q‖ ≤ L * K.height i ^ 4) →
      (∀ᶠ i in B.U, ∀ t, ∀ d ∈ s.support (c i), ‖spin (dot d (u i t))‖ ≤ 1 / 2) →
      (∀ᶠ i in B.U, ∀ a b, EqOutside (j i) (u i a) (u i b)) →
      ∀ᶠ i in B.U, PaidCalendarStep (K.height i) ε M (c i) (j i) (u i)
        (fun a => calendarFlag F E c (fun i => u i a) i) := by
  obtain ⟨_, E, _, step⟩ := calendar_gate_bounds s C he
  refine ⟨E, ?_⟩
  intro _ ι B K S N R η M L F fit room hm c j u code size letters off
  exact (step F fit room hm c j u code size letters off).mono fun _ h => h.1

end

end SectionConjecture.LogBound.PriceChange
