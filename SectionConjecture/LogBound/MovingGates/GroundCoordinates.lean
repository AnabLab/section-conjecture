import SectionConjecture.LogBound.MovingGates.GroundRadial

/-!
# Three estimates for the coordinates over the chosen field

Trperiod 815–921. One integer clears the constant coordinates.
The digit terms have integral numerators, exponential growth and
the prescribed jets. Only the last assertion uses interpolation.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Real Filter
open scoped Topology

theorem Clears.add {p : Nat.Primes} {b : ℕ} {f g : PowerSeries qbar}
    (hf : Clears p b f) (hg : Clears p b g) : Clears p b (f + g) := by
  intro i
  rw [map_add, mul_add]
  exact (hf i).add (hg i)

namespace Ground

variable {F ι κ : Type} [Field F] [Fintype ι] (φ : F →+* qbar)
  (w : ℕ) {u : (j : ℕ) → (Fin j → ι) → F} {d : κ → F} (r : ι → ℕ → κ)
  (p : Nat.Primes) (c : ℕ) {a : F}

/-- The group entries use no power of the clearing multiplier. -/
theorem clears {z : ℕ} (hz : IsIntegral ℤ ((z : qbar) * φ a))
    (hu : ∀ j s, IsIntegral ℤ (φ (u j s))) (hd : ∀ i, IsIntegral ℤ (φ (d i))) :
    Clears p w (PowerSeries.C (z : qbar) * PowerSeries.map φ (coordinate w u d r p c a)) := by
  rw [coordinate_map, mul_add, ← map_mul]
  refine Clears.add ((Clears.constant hz).mono (Nat.zero_le w)) ?_
  have h : Clears p w (series p c (grouped (lifted φ w u) (φ ∘ d) r)) := by
    by_cases hw : w = 0
    · subst w
      have hg := clears_group (fun j s => φ (u j s)) (φ ∘ d) r p c hu hd
      rw [groupSeries_eq] at hg
      have he : lifted φ 0 u = fun (j : ℕ) s => (j : qbar) * φ (u j s) := by
        funext j s
        simp [lifted, numerator]
      rw [he]
      exact hg
    · exact (clears_integrated _ _ r p c (lifted_integral φ w hu) hd).mono (by omega)
  simpa only [zero_add] using (Clears.constant (isIntegral_natCast z)).mul h

/-- A separate constant term contributes only at degree zero. -/
theorem arch {A L D : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (ha : ∀ v : Emb qbar, v.base = none → v.abv (φ a) ≤ exp A)
    (hu : ∀ (v : Emb qbar) (j : ℕ), 0 < j → ∀ s, v.abv (φ (u j s)) ≤ exp (v.arch (L * j)))
    (hd : ∀ (v : Emb qbar) i, v.abv (φ (d i)) ≤ exp (v.arch D)) :
    Arch A (archRate p c (log (Fintype.card ι) + (L + 1) + D + 1))
      (PowerSeries.map φ (coordinate w u d r p c a)) := by
  rw [coordinate_map]
  intro v hv i
  rw [map_add]
  cases i with
  | zero => simpa [series] using ha v hv
  | succ i =>
    rw [PowerSeries.coeff_C, ite_eq_right (by omega), zero_add]
    exact (Arch.integrated p c (lifted φ w u) (φ ∘ d) r (by positivity : 0 ≤ L + 1)
      hD (lifted_bound φ w hu) hd v hv _).trans (exp_le_exp.mpr (add_le_add_left hA _))

variable {p}

/-- Recover the full constant jet from the value of the homogeneous expansion. -/
theorem jet (a : F) {v : Emb qbar} {θ : F} {R : ℕ} (hv : v.base = some p)
    (ht : v.abv (φ θ) < 1) (hu : ∀ j s, IsIntegral ℤ (φ (u j s)))
    (hd : ∀ i, IsIntegral ℤ (φ (d i))) {y : ι → completedAt v.base} {z : completedAt v.base}
    (h : ∀ i, Jet.Constant (φ θ) v.cHom R (PowerSeries.X * PowerSeries.mk
      (fun l => φ (d (r i l)))) (y i))
    (hz : Tendsto (radialValue (lifted φ w u) c p v.cHom y) atTop (𝓝 z)) :
    Jet.Constant (φ θ) v.cHom R (PowerSeries.map φ (coordinate w u d r p c a))
      (v.cHom (φ a) + z) := by
  rw [coordinate_map]
  exact (Jet.Constant.C _).add (integrated_jet _ (φ ∘ d) r c hv ht
    (lifted_integral φ w hu) hd h hz)

end Ground
end
end SectionConjecture.LogBound.MovingGates.Radial
