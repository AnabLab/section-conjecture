import SectionConjecture.LogBound.ScalarSteps.Scale

/-!
# Active Taylor modes on the old scalar labels

Trcal 449–495. The Taylor register carries the mode as well as the
scalar labels. On the original thermal cloud this extra factor has
zero rate, and the shared calendar makes it dyadic on every day.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PriceBounds
open Schanuel Presentation Circuit Leakage
open PadicSchanuel FlagConstruction

variable {ι : Type} {w : ThermalScale ι} {D : ι → ℕ} [∀ i, NeZero (D i)]
  {η H : ℝ}

/-- The mode needs active space but contributes zero to the rate. -/
theorem mode_hasRate (tune : Tuned w D η H) (he : ∀ᶠ i in w.U, w.temp i = w.eps i) :
    (mode w D).HasRate 0 := by
  have t := w.eps_lim.mul tune.tendsto_log
  rw [mul_zero] at t
  refine t.congr' ?_
  filter_upwards [he] with i hi
  have hd : (mode w D).dim i = (D i : ℝ) := by
    change (Fintype.card (Fin (D i)) : ℝ) = _
    rw [Fintype.card_fin]
  rw [hd, hi, sq, mul_assoc]

namespace Calendar

variable {k ρ : ℝ} {N : ℕ} (a : SharedOrders k N) (m : ℕ)
  (j : ι → ℕ) [∀ i, NeZero (width a m (j i))]

/-- This includes the days before the retained calendar starts. -/
theorem dyadic : (mode w (fun i => width a m (j i))).Dyadic := by
  intro i
  change ∃ n : ℕ, Fintype.card (Fin (width a m (j i))) = 2 ^ n
  rw [Fintype.card_fin, width]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨0, (pow_zero _).symm⟩

theorem warm_jet (hk : 2 ≤ k) (hp : 0 < ρ) (hj : Tendsto j w.U atTop)
    (ht : ∀ᶠ i in w.U, w.temp i = VolumeComparison.tick (j i))
    (he : ∀ᶠ i in w.U, w.temp i = w.eps i) {V : ThermalReg w} (hv : V.Warm) :
    let Y := JetRegister V (fun i => width a m (j i))
    Y.Warm ∧ Y.rate = V.rate := by
  have hm := mode_hasRate (tuned a hk hp m j hj ht) he
  exact ⟨(hm.warm (dyadic a m j)).pair hv, (hm.pair hv.hasRate).rate.trans (zero_add _)⟩

end Calendar

end

end SectionConjecture.LogBound.ScalarSteps
