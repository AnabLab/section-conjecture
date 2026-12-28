import SectionConjecture.LogBound.PriceChange.RoleSlots
import SectionConjecture.LogBound.PriceChange.TerminalOffsets
import SectionConjecture.LogBound.SharedRamp.Price

/-!
# The ordinary ramp on the common mesh

Proof-OrdinaryRun §§3 and 6 and Proof-UniversalPrices §3. Marked
roots with the same powers give identical local charges. The same
fare thus works in both directions at every such marking. Away
from the two ramp slots only the input displacements are charged.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Arith
open PadicSchanuel Encoding EncodingParameters OutputJets Groups
open Scales PriceBounds JointPlan.Centres FactorialColumns Equations.Jet
open Components Polynomials Brackets MovingGates.Radial RegisterMatch MarkedWindows
open ShutterMonomials ShutterRoots ShutterPairs ScalarGates FullRows
open PriceChange.TerminalBudget (axes rampPrice price_swap relative_axes rampPrice_axes)
open scoped Classical BigOperators

variable {V T W : FI} {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    {p : Nat.Primes} {θ : F} {R h d a m b₀ : ℕ} {ι : F →+* K} {q : Pair V p θ R}
    {b : Polynomials V q.β R} {hR : 1 < R} {sel v : Fin h → V.α} {anchor : Fin h}
    {B : Band} {c k : ℝ} {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
    {x : V.α → PowerSeries F} (A : Table ι q b T W d hR sel v anchor a B m c k E x)
    (U : ShutterRoots.Marking (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
      (code B true R R k) (ι q.β) (ι θ))
    {L : Type} [Fintype L] [DecidableEq L]
    (D : ℕ) (P : V.α → K) {e : L → ℕ+}
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Bρ : L → ℝ}
    (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Bρ i))
    (hk : 0 ≤ k) (arc : Bool) (l r : L) {j : ℕ} (hj : 0 < (j : ℤ))

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

local notation "w₀" => A.ordinaryBudget U D P hρ hk arc l r e hj

omit [Fintype L] in
/-- Only the displacement rate is needed on other coordinates,
including the time variable on the corrected arc. -/
theorem ordinaryBudget_off (z : L) (hl : z ≠ l) (hr : z ≠ r) :
    (w₀).slope z ≤ Bρ z := by
  unfold GrowthBudget.slope
  simp only [ordinaryBudget, pertBudget, rampBudget, pertSlope, rootSlope, Pi.add_apply,
    Pi.smul_apply, Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hr, add_zero, zero_add, smul_zero]
  exact (hρ z).total

variable (U' : ShutterRoots.Marking (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
    (code B true R R k) (ι q.β) (ι θ)) (P' : V.α → K)

omit [NumberField K] in
private theorem roots_norm {J : Type} [NormedField J] (σ : K →+* J)
    {u t : K} {R : ℕ} [NeZero R] (h : u ^ R = t ^ R) : ‖σ u‖ = ‖σ t‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne R)).mp
  rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, h]

private theorem budget_from_rate {L : Type} [DecidableEq L] (e : L → ℕ+)
    (N : ℕ) [NeZero N] (A : Type) [Fintype A] (D : ℕ) (a b : L) (j : ℤ)
    (hj : 0 ≤ j) {f f' : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ}
    {h : ∀ v σ, 0 ≤ f v σ} {h' : ∀ v σ, 0 ≤ f' v σ}
    {s : ∀ z, Summable fun v => 𝔼 σ, f v σ z} {s' : ∀ z, Summable fun v => 𝔼 σ, f' v σ z}
    (heq : f' = f) :
    rampBudget (N := N) K e f' h' s' A D a b j j hj hj =
      rampBudget (N := N) K e f h s A D a b j j hj hj := by
  subst f'
  rfl

private theorem base_price {L : Type} [DecidableEq L] {e : L → ℕ+}
    {S : Polylogarithm.Shape} (code : S.Code) (i : S.Q) {B : S.Q → ℝ} (hB : 0 ≤ B)
    (u u' : S.Q → K) {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ}
    {Rρ : L → ℝ} (hρ : ∀ z, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ z) (Rρ z))
    (D R : ℕ) [NeZero R] (l r : L) {j : ℤ} (hj : 0 < j)
    (hp : ∀ z, u' z ^ R = u z ^ R) :
    pertBudget (c := code) e D l r hj i hB u' R hρ =
      pertBudget (c := code) e D l r hj i hB u R hρ := by
  unfold pertBudget
  apply budget_from_rate
  funext v σ
  have he : envelope i B u' σ = envelope i B u σ := by
    refine Finset.sum_congr rfl fun m _ => ?_
    exact congrArg (fun t => B m * |Real.log t|) (roots_norm σ (hp m))
  let d (C : ℝ) : L → ℝ :=
    (rootSlope e l j R S.R v (C + radEnvelope i B v R) +
      rootSlope e r j R S.R v (C + radEnvelope i B v R) + ρ v σ)
  exact congrArg d he

omit [Fintype L] in
/-- Equality of the point powers suffices for equality of the entire
budget at every place, even with different shutter markings. -/
theorem ordinaryBudget_same (hp : ∀ i, P' i ^ (2 ^ b₀) = P i ^ (2 ^ b₀)) :
    A.ordinaryBudget U' D P' hρ hk arc l r e hj = w₀ := by
  refine base_price (e := e) A.physical.commonCode A.physical.rampIndex
    (A.sharedRates_nonneg hk) (A.rampCoeffs U P arc) (A.rampCoeffs U' P' arc)
    hρ D (2 ^ b₀) l r hj ?_
  exact fun i => (A.rampCoeffs_pow U' P' arc _ hp i).trans
    (A.rampCoeffs_pow U P arc (fun j => P j ^ (2 ^ b₀)) (fun _ => rfl) i).symm

omit [Fintype L] in
/-- Switching direction and marking preserves the whole additive
price including the two monomial diagonals. -/
theorem ordinary_ramp_same (hp : ∀ i, P' i ^ (2 ^ b₀) = P i ^ (2 ^ b₀)) :
    let t := rampPrice D l r j (2 ^ b₀) w₀
    rampPrice D l r j (2 ^ b₀) (A.ordinaryBudget U' D P' hρ hk arc l r e hj) = t ∧
    rampPrice D r l j (2 ^ b₀) (A.ordinaryBudget U' D P' hρ hk arc r l e hj) = t := by
  intro t
  have hs : A.ordinaryBudget U D P hρ hk arc r l e hj = w₀ := by
    refine GrowthBudget.ext ?_ ?_ ?_
    · exact add_comm _ _
    · funext v σ
      simp only [ordinaryBudget, pertBudget, rampBudget, unitCost,
        add_comm (wild v (e r)) (wild v (e l))]
      ring
    · funext v σ
      exact A.ordinaryBudget_swap U D P hρ hk arc l r hj v σ
  rw [A.ordinaryBudget_same U D P hρ hk arc l r hj U' P' hp,
    A.ordinaryBudget_same U D P hρ hk arc r l hj U' P' hp, hs]
  exact ⟨rfl, price_swap ..⟩

/-- The only finite type needed by the fixed offset estimate. -/
abbrev ordinaryFrame := (S₀).active A.physical.commonCode A.physical.rampIndex

omit [Fintype L] in
/-- Use the same arithmetic mesh on the common alphabet and on
its copy inside the arc. For either choice of endpoints the root
orders and local offset here are precisely those of `ramp_charges`. -/
theorem roleRamp (o : PriceChange.RoleSlots.Orders) (ho : b₀ ≤ o.level)
    (hl : e l = o.mesh) (hr : e r = o.mesh) :
    let w := A.ordinaryBudget U D P hρ hk arc l r e (o.step_pos b₀)
    2 ^ b₀ * o.step b₀ = (e l : ℕ) ∧ 2 ^ b₀ * o.step b₀ = (e r : ℕ) ∧
    (∀ v σ, w.b v σ =
      unitCost v (2 ^ b₀) A.ordinaryFrame D (e l) (e r) (o.step b₀) (o.step b₀)) ∧
    (rampPrice D l r (o.step b₀) (2 ^ b₀) w).m = axes e l r (1 + 3 * D) ∧
    (∀ z, z ≠ l → z ≠ r → w.slope z ≤ Bρ z) := by
  intro w
  have hx := (o.step_spec ho).trans (congrArg PNat.val hl.symm)
  have hy := (o.step_spec ho).trans (congrArg PNat.val hr.symm)
  exact ⟨hx, hy, fun _ _ => rfl,
    rampPrice_axes D l r (o.step b₀) hx hy (relative_axes D l r (o.step b₀) hx hy),
    A.ordinaryBudget_off U D P hρ hk arc l r (o.step_pos b₀)⟩

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
