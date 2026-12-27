import SectionConjecture.LogBound.SeedEstimates.Horizontal
import SectionConjecture.LogBound.PriceChange.RoleSlots
import SectionConjecture.LogBound.PointRoots.Slots

/-!
# Comparing receiver variables on one corrected tuple

Trmark 386–425. Project to the wire coordinates, specializing time
and errors only on the arc. Extend the priced displacements to the
whole common alphabet, without changing their values on the wire.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors.ChartEnd

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PriceChange.RoleSlots Specialize

variable {Δ K R I : Type} [Fintype Δ] [Field K] [CommRing R]
    {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {u : I → Rˣ} {a c : R →+* K}
    (E : ChartEnd u a σ (Bool ⊕ Δ)) (E' : ChartEnd u c σ (Option Δ ⊕ Bool ⊕ Δ))
    (τ : completedAt v →+* ℂ) (z : Arc Δ → completedAt v)
    (hw : E.w = z ∘ shared ∘ wire) (hw' : E'.w = z ∘ arcWire)

include hw hw' in
/-- Time and errors are precisely the additional arguments of the arc
wire. Its remaining arguments are those of the common wire. -/
theorem match_wire
    (hs : ∀ i, spec σ (z ∘ Sum.inl) (E'.ρ (u i)).val = up σ (E.ρ (u i)).val) (i : I) :
    E'.point τ (u i) = E.point τ (u i) := by
  apply E.match_of_spec E' τ (z ∘ Sum.inl) _ hs i
  rw [hw, hw']
  funext j
  cases j <;> rfl

variable {D : Type} [Field D] (φ : D →+* K) {l : ℕ}
    (P : I → D) (f : I → Puiseux (Bool ⊕ Δ) D)

include hw in
/-- Read the same coordinate in the smaller field after adding the
unused slots of the common scalar calculation. -/
theorem priced_wire (hp : ∀ i, φ (P i) ^ (2 ^ l : ℕ) = a (u i))
    (hg : ∀ i, E.g i = up φ (f i)) (i : I) :
    τ (((σ.comp φ) (P i)) ^ (2 ^ l : ℕ) *
      (1 + eval (σ.comp φ) (z ∘ shared) (rename wire (f i)))) = E.point τ (u i) := by
  rw [eval_rename, RingHom.comp_apply, ← map_pow, hp, map_mul, map_add, map_one]
  apply Eq.trans _ (E.value τ i)
  rw [change, hw, hg]
  rfl

end SectionConjecture.LogBound.MarkedCharts.LevelFactors.ChartEnd
