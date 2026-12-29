import SectionConjecture.LogBound.TraceCharts.ComplexWindow
import SectionConjecture.LogBound.TraceCharts.LineRadii

/-!
# The bounds of the complex window from bounds on regular functions

Lemma 22.4, trmark 437–483, for `hb` of `SignedSamples.fibre_of_gates`. The chain is
step → moving gate → leaf gate → window:

* `op_step_le`: if the inverse hole functions, the line coordinate and the frame functions are
  bounded by `E ≥ 1`, resp. `M`, near both ends, a step has operator norm at most
  `stepBound d m W M E = c · (2 E ²) ^ (d + m)` (`stepBound_eq`), with `c` depending only on the
  orders, the frame weight `W` and `M` (`op_step_of_bounds`, `max_le_of_bounds`).
* `op_gate_of_steps`: if every step of a route of length `n`, in both directions, is bounded by
  `Γ ≥ 1`, the moving gate and its inverse are bounded by `8 Γ ^ (3 n)`.
* `op_leafUnit_sampled`: the complex leaf gate of moving gates tensored with seed gates is bounded
  by the product of their bounds, with no factor for samples, branches or labels.
* `bounds_leafWindow`: hence `InternalSheets.Bounds` of the complex window.

So `log Γ = O(n (d + m) log E)` beyond the fixed constants, and `log E = O(1 + L + k)`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel.ThermalPrice VolumeComparison Groups
open PeriodBounds MarkedSystems HodgeBounds FourierGates
open Tensor Schanuel Schanuel.Presentation Scored Stack Pivot InternalSheets FullRows
open scoped Classical

/-! ## Steps -/

section Step

variable {A G U : Type} [CommRing A] [Group G] [Fintype G] [Fintype U] [DecidableEq U]
  {D : PuncturedLineData A} {F : Torsor D.B G}

omit [Fintype U] [DecidableEq U] in
theorem frameWeight_nonneg (σ : qbar →+* ℂ) {I : Type} [Fintype I]
    (E : I → G → List (qbar × F)) : 0 ≤ frameWeight D F σ E :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    List.sum_nonneg fun _ hx => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      exact norm_nonneg _

/-- The uniform bound of a step with orders `d`, `m`, frame weight `W`, bound `M` on the frame
functions and bound `E` on the regular functions. -/
def stepBound (d m : ℕ) (W M E : ℝ) : ℝ :=
  (d + m) * 2 ^ m * (m * (W * M) * (2 * E ^ 2) ^ m *
    ((m + d) * 2 ^ d * (d * (W * M) * (2 * E ^ 2) ^ d)))

theorem stepBound_eq (d m : ℕ) (W M E : ℝ) :
    stepBound d m W M E =
      ((d + m) ^ 2 * 2 ^ (d + m) * (d * m) * (W * M) ^ 2) * (2 * E ^ 2) ^ (d + m) := by
  rw [stepBound]
  ring

theorem stepBound_nonneg (d m : ℕ) (W M E : ℝ) : 0 ≤ stepBound d m W M E := by
  rw [stepBound_eq]
  positivity

/-- **A step between points with bounded regular functions**, uniformly: if the inverse hole
functions and the line coordinate are bounded by `E ≥ 1` at both ends, and the frame functions by
`M` near both ends, the step has operator norm at most `stepBound d m W M E`. -/
theorem op_step_le [IsDomain A] (fr : Jet.Kit D F) (σ : qbar →+* ℂ) (ρ : G → Equiv.Perm U)
    (p q : F →+* ℂ) (d m : ℕ) {E W M : ℝ} (hE : 1 ≤ E) (hW : frameWeight D F σ fr.F ≤ W)
    (hW' : frameWeight D F σ fr.F' ≤ W) (hM : 0 ≤ M)
    (hpi : ∀ i (hi : i ∈ D.holes), ‖p (holeInv (F := F) i hi)‖ ≤ E)
    (hqi : ∀ i (hi : i ∈ D.holes), ‖q (holeInv (F := F) i hi)‖ ≤ E)
    (hpw : ‖p (Jet.coord D F)‖ ≤ E) (hqw : ‖q (Jet.coord D F)‖ ≤ E)
    (hMp : ∀ φ : F →+* ℂ, (∀ a, φ (Jet.origin D F a) = p (Jet.origin D F a)) →
      ‖φ (Jet.coord D F) - p (Jet.coord D F)‖ < E⁻¹ → ∀ i g, ∀ c ∈ fr.F' i g, ‖φ c.2‖ ≤ M)
    (hMq : ∀ φ : F →+* ℂ, (∀ a, φ (Jet.origin D F a) = q (Jet.origin D F a)) →
      ‖φ (Jet.coord D F) - q (Jet.coord D F)‖ < E⁻¹ → ∀ i g, ∀ c ∈ fr.F i g, ‖φ c.2‖ ≤ M) :
    Op (Jet.step D F fr σ ρ p q true d m) (stepBound d m W M E) := by
  have h := op_step_of_bounds fr σ ρ p q d m (by linarith) hM hM hpi hqi hMp hMq
  have hH := max_le_of_bounds (D := D) p q hE hpw hqw
  have h0 := frameWeight_nonneg (D := D) σ fr.F
  have h0' := frameWeight_nonneg (D := D) σ fr.F'
  have hW0 : 0 ≤ W := h0.trans hW
  refine h.mono ?_
  rw [stepBound]
  gcongr

end Step

/-! ## Moving gates -/

section Moving

open MovingGates MarkedCharts

variable {S : Bottom} {M : MarkedChart S} {L : Type} [Fintype L] [DecidableEq L]
  (C : qbar →+* ℂ) (ρ : M.G → Equiv.Perm L) (D m : ℕ) {n : ℕ}
  (shear : Fin (n + 1) → Equiv.Perm L) (γ : Fin (n + 1) → (M.F.A →+* ℂ))

/-- **The moving gate from step bounds.** If every step of the route, in both directions, has
operator norm at most `Γ ≥ 1`, the moving gate and its inverse have operator norm at most
`8 Γ ^ (3 n)`. -/
theorem op_gate_of_steps {Γ : ℝ} (hΓ : 1 ≤ Γ)
    (hf : ∀ i : Fin n, Op (step C ρ D m (γ i.castSucc) (γ i.succ)) Γ)
    (hb : ∀ i : Fin n, Op (step C ρ D m (γ i.succ) (γ i.castSucc)) Γ) :
    Op (gate C ρ D m shear γ).val (8 * Γ ^ (3 * n)) ∧
      Op (gate C ρ D m shear γ)⁻¹.val (8 * Γ ^ (3 * n)) := by
  have hA := op_forward C ρ D m shear γ (by linarith) hf
  have hB := op_backward C ρ D m shear γ (by linarith) hb
  have ha : 1 ≤ Γ ^ n := one_le_pow₀ hΓ
  have hk : Γ ^ (3 * n) = (Γ ^ n) ^ 3 := by rw [← pow_mul, mul_comm]
  have h2 : Γ ^ n ≤ (Γ ^ n) ^ 2 := by nlinarith
  have h3 : (Γ ^ n) ^ 2 ≤ (Γ ^ n) ^ 3 := by nlinarith
  rw [hk]
  exact ⟨(op_gate C ρ D m shear γ hA hB).mono (by nlinarith),
    (op_gate_inv C ρ D m shear γ hA hB).mono (by nlinarith)⟩

end Moving

/-! ## Leaf gates and the window -/

section Leaf

variable {XM XS A P : Type} [Fintype XM] [DecidableEq XM] [Fintype XS] [DecidableEq XS]
  [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P] {n d : ℕ}

/-- **The complex leaf gate of sampled operators** is bounded, with its inverse, by the product
of the bounds of the moving gates and the seed gates. -/
theorem op_leafUnit_sampled (eM : Pump.Hub n d (XM × XS) × A ≃ P) (τ : Equiv.Perm P)
    {gM : Fin n → Fin d → (Matrix XM XM ℂ)ˣ} {gS : Fin n → Fin d → (Matrix XS XS ℂ)ˣ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : ∀ l c, Op (gM l c).val a ∧ Op (gM l c)⁻¹.val a)
    (hS : ∀ l c, Op (gS l c).val b ∧ Op (gS l c)⁻¹.val b) :
    Op (leafUnit eM τ fun l c => glTens (gM l c, gS l c)).val (a * b) ∧
      Op (leafUnit eM τ fun l c => glTens (gM l c, gS l c))⁻¹.val (a * b) :=
  ⟨op_leafUnit eM τ (mul_nonneg ha hb) fun l c =>
      op_sampled (gM l c) (gS l c) (hM l c).1 (hS l c).1,
    op_leafUnit_inv eM τ (mul_nonneg ha hb) fun l c =>
      op_sampled_inv (gM l c) (gS l c) (hM l c).2 (hS l c).2⟩

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X} {t : ℝ} {I J : Type}
  {Ac Cc : Branch (Atom I J)}

/-- **The bounds of the complex window with leaf gates.** If the moving gates and the seed gates
of every point atom are bounded, with their inverses, by `a` and `b` with `1 ≤ a b`, the complex
window has `InternalSheets.Bounds` with `Γ = a b`. -/
theorem bounds_leafWindow (eM : I → Pump.Hub n d (XM × XS) × A ≃ B.Leg)
    (τ : I → Equiv.Perm B.Leg) (gM : I → Fin n → Fin d → (Matrix XM XM ℂ)ˣ)
    (gS : I → Fin n → Fin d → (Matrix XS XS ℂ)ˣ) (perm : J → Equiv.Perm B.Leg)
    (r : X ≃ B.Leg) (present future : Set B.Leg) (C₁ C₂ q : ℝ) {a b ω σ : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : 1 ≤ a * b)
    (hM : ∀ i l c, Op (gM i l c).val a ∧ Op (gM i l c)⁻¹.val a)
    (hS : ∀ i l c, Op (gS i l c).val b ∧ Op (gS i l c)⁻¹.val b) (hw : Op B.W.gen.mat ω)
    (hl : ∀ l, |(Window.labels Ac Cc l).2 / t| ≤ σ) (h₁ : |C₁ / t| ≤ σ)
    (h₂ : |(C₂ - q) / t| ≤ σ) :
    Bounds (complexWindow (t := t) (A := Ac) (C := Cc)
      (fun i => leafUnit (eM i) (τ i) fun l c => glTens (gM i l c, gS i l c)) perm r present
      future C₁ C₂ q) (a * b) ω σ :=
  bounds_complexWindow _ perm r present future C₁ C₂ q hab
    (fun i => (op_leafUnit_sampled (eM i) (τ i) ha hb (hM i) (hS i)).1)
    (fun i => (op_leafUnit_sampled (eM i) (τ i) ha hb (hM i) (hS i)).2) hw hl h₁ h₂

end Leaf

end

end SectionConjecture.LogBound.TraceCharts
