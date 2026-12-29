import SectionConjecture.LogBound.MovingGates.DigitBoundary

/-!
# Interpolating a constant jet with the chosen digit alphabet

Trperiod 824–848. The target lies in the chosen local ring.
Each digit lies in the original number field, here represented
by its image in the algebraic closure. The same digits are used
at every embedding compatible with the local ring.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Digit

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Filter Finset PowerSeries
open scoped Topology

variable {A I : Type} [CommRing A] {t x : A} {b : ℕ} {d : I → A}
  {v : Emb qbar} {θ : qbar} {p : Nat.Primes}

/-- A digit word representing an unscaled coordinate, with the
leading time variable making its constant term zero. -/
def word (u : I → qbar) (r : ℕ → I) : PowerSeries qbar :=
  X * mk (fun n => u (r n))

theorem word_integral {u : I → qbar} (hu : ∀ i, IsIntegral ℤ (u i)) (r : ℕ → I) :
    Clears p 0 (word u r) := by
  refine Clears.of_integral ?_
  rintro (_ | n)
  · rw [word, coeff_zero_X_mul]
    exact isIntegral_zero
  · rw [word, coeff_succ_X_mul, coeff_mk]
    exact hu _

/-- One digit word gives the desired Taylor jet at every compatible
place. Its choice uses just the ring of the chosen completion. -/
theorem prescribe (hb : 0 < b) (hd : Represents d t b) (hx : (-t) ^ b ∣ x)
    {u : I → qbar} (hu : ∀ i, IsIntegral ℤ (u i)) :
    ∃ r : ℕ → I, ∀ (v : Emb qbar) (σ : A →+* completedAt v.base),
      v.base = some p → σ t = v.cHom θ → v.abv θ < 1 →
      (∀ i, σ (d i) = v.cHom (u i)) → (∀ i, ‖σ i‖ ≤ 1) →
      Jet.Constant θ v.cHom b (word u r) (σ x) := by
  obtain ⟨r, w, h0, h⟩ := expansion hb hd hx
  refine ⟨r, ?_⟩
  intro v σ hp ht hθ hm hσ
  have hi := word_integral (p := p) hu r
  have hc : Clears p 0 (C (1 : qbar) * word u r) := by simpa using hi
  refine Jet.constant_of_limit hp hθ one_ne_zero hc ?_
  intro j hj
  have he (n) : v.cHom (Jet.partialSum θ (word u r) j n) =
      (if j = 0 then σ x else 0) - PowerSeries.coeff j (residual σ t w n) := by
    rw [← residual_sum σ h0 h n j hj, add_sub_cancel_right, Jet.partialSum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, ht, power_coeff]
    cases i with
    | zero => simp [word]
    | succ i => rw [word, coeff_succ_X_mul, coeff_mk, ite_eq_right (Nat.succ_ne_zero _),
        Nat.succ_sub_one, hm]
  simp_rw [he]
  have hlim := residual_limit σ ht (by simp [hp]) hθ hσ w j
  simpa using (tendsto_const_nhds (x := if j = 0 then σ x else 0)).sub hlim

end
end SectionConjecture.LogBound.MovingGates.Radial.Digit
