import SectionConjecture.LogBound.SeedEstimates.PaidHorizontal
import SectionConjecture.LogBound.PointRoots.Rename
import SectionConjecture.LogBound.PriceChange.PointSlope
import SectionConjecture.LogBound.PriceChange.SlopeSup

/-!
# The displacement on the registered wire

Trchoice 34–72 and trmark 386–425. Use the moving wire's price on
the original variables, extend it by zero along the two injections of
the receiver, and charge only the original axes in the shared ramp.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts.LevelFactors PointEndpoint LocalSplitting PriceChange
open CompositeHeights (Airy)
open scoped Grid Alphabet Classical

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (p : Wire b ℓ σ) {K : Type} [Field K] [NumberField K]
    (ψ : K →+* qbar) (D : ℕ)
    {J L : Type} (j : p.A ↪ J) (t : J ↪ L) (e : L → ℕ+)

/-- The local rate used in the ordinary ramp, including the unused axes. -/
theorem displacement_rate (i : L) :
    LocalEstimates.Facet.Rate K (fun v τ => ((p.wireBudget ψ D).rename (j.trans t) e).h v τ i) (((p.wireBudget ψ D).rename (j.trans t) e).slope i) :=
  ⟨fun v τ => ((p.wireBudget ψ D).rename (j.trans t) e).h_nonneg v τ i, ((p.wireBudget ψ D).rename (j.trans t) e).h_summable i, le_rfl⟩

/-- Compare all the axes of the ramp against one majorant. An original
axis pays only at those places where it is used. -/
theorem displacement_sum [Fintype L] (A : Airy qbar)
    (h : ∀ x : p.A, ∀ v : Emb qbar, x ∉ p.zeroSlots v.base → p.v.s v ≤ A v) :
    ∑ i, ((p.wireBudget ψ D).rename (j.trans t) e).slope i ≤ Fintype.card p.A * Emb.mean qbar A.val := by
  have sum := Fintype.sum_of_injective (j.trans t) (j.trans t).injective (p.wireBudget ψ D).slope ((p.wireBudget ψ D).rename (j.trans t) e).slope
    (fun _ hi => slope_rename_off (p.wireBudget ψ D) (j.trans t) e hi)
    (fun i => (slope_rename (p.wireBudget ψ D) (j.trans t) e i).symm)
  rw [← sum]
  calc
    _ ≤ ∑ _ : p.A, Emb.mean qbar A.val := by
      apply Finset.sum_le_sum
      intro i _
      have hn := slope_sup_le_airy (fun _ : Unit => (p.wireBudget ψ D)) i ψ (fun _ => A.press ψ) A
        (fun _ => p.wireBudget_h_le ψ D i A (h i)) (fun _ ξ => A.press_le ψ ξ)
      simpa using hn
    _ = _ := by simp

/-- In the finite table it suffices to multiply the point charge by
the number of available slots of the common wire. The bound is
independent of the second coordinate inclusion. -/
theorem displacement_charge [Fintype J] [Fintype L] (A : Airy qbar)
    (h : ∀ x : p.A, ∀ v : Emb qbar, x ∉ p.zeroSlots v.base → p.v.s v ≤ A v)
    {H C k : ℝ} {d : ℕ} (hH : 1 ≤ H) (hk : 1 ≤ k) (hC : 0 ≤ C)
    (bound : (Emb.mean qbar A.val + 1) / H ≤ C * (1 + Real.log k) ^ d) :
    ∑ i, ((p.wireBudget ψ D).rename (j.trans t) e).slope i ≤ (Fintype.card J * C * (1 + Real.log k) ^ d) * H := by
  have hl := Real.log_nonneg hk
  have hh := zero_le_one.trans hH
  have size : (Fintype.card p.A : ℝ) ≤ Fintype.card J :=
    Nat.cast_le.mpr (Fintype.card_le_of_embedding j)
  have ha := (div_le_iff₀ (zero_lt_one.trans_le hH)).mp bound
  calc
    _ ≤ Fintype.card p.A * Emb.mean qbar A.val := p.displacement_sum ψ D j t e A h
    _ ≤ Fintype.card p.A * (C * (1 + Real.log k) ^ d * H) :=
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans ha) (Nat.cast_nonneg _)
    _ ≤ Fintype.card J * (C * (1 + Real.log k) ^ d * H) :=
      mul_le_mul_of_nonneg_right size (by positivity)
    _ = _ := by ring

variable {R I : Type} [CommRing R] (φ : R →+* p.S.A) (u : I → Rˣ)
    {N : ℕ} (paid : PaidUnits p.U p.M N (fun i => Units.map φ.toMonoidHom (u i)) p.w)
    (cover : ↑p.routeTest ⊆ Set.range ψ) (inputs : p.InputsOver ψ)

include paid cover inputs in
/-- This rate pays for the same twice-renamed displacement series as in
the receiver comparison, at every embedding of the issued field. -/
theorem displacement_bill [Fintype J] [Fintype L]
    (he : (e ∘ t) ∘ j = p.e) (v : Option Nat.Primes) (τ : K →+* completedAt v) (i : I) :
    Bill e v τ (((p.wireBudget ψ D).rename (j.trans t) e).h v τ) 0 (-10 * wild v N)
      (rename t (rename j (p.motion φ u ψ i))) := by
  apply PointRoots.bill_rename
  apply PointRoots.bill_rename
  have hh : (((p.wireBudget ψ D).rename (j.trans t) e).h v τ ∘ t) ∘ j = (p.wireBudget ψ D).h v τ := by
    funext x
    change ((p.wireBudget ψ D).rename (j.trans t) e).h v τ (j.trans t x) = _
    rw [GrowthBudget.rename_h, pad_apply]
  rw [he, hh]
  exact p.motion_bill φ u paid ψ cover inputs D v τ i

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
