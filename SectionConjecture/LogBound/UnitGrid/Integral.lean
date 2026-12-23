import SectionConjecture.LogBound.UnitGrid.Directions
import SectionConjecture.LogBound.UnitGrid.Taylor

/-!
# Taylor recovery with integral coefficients

Lemma 23.3 (`lem:mass`), (23.6). The first application recovers
at a prescribed point. The second one takes m = 1 on a full
product grid to recover one coefficient from unit evaluations.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

open scoped NormedField Valued
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n L : ℕ}

/-- Integral interpolation at arbitrary centres in the unit ball. -/
theorem integral (u : Fin n → Fin L → K) (hu : ∀ i j, ‖u i j‖ ≤ 1)
    (he : ∀ i j k, j ≠ k → ‖u i j - u i k‖ = 1) (s : Finset (Fin n → Fin L))
    (m D : ℕ) (hn : 0 < n) (hL : 0 < L) (hs : D * L ^ (n - 1) < s.card * m)
    (x : Fin n → K) (hx : ∀ i, ‖x i‖ ≤ 1) (b : Fin n →₀ ℕ) :
    ∃ (z : Power n D → Fin n → Fin L) (a : Power n D → Fin n →₀ ℕ) (c : Power n D → K),
      (∀ j, z j ∈ s) ∧ (∀ j, order (a j) < m) ∧ (∀ j, ‖c j‖ ≤ 1) ∧
      ∀ P : MvPolynomial (Fin n) K, P.totalDegree ≤ D →
        (shift x P).coeff b =
          ∑ j, c j * (shift (fun i => u i (z j i)) P).coeff (a j) := by
  let w (i : Fin n) (j : Fin L) : 𝒪[K] := ⟨u i j, Valued.integer.mem_iff.mpr (hu i j)⟩
  let y (i : Fin n) : 𝒪[K] := ⟨x i, Valued.integer.mem_iff.mpr (hx i)⟩
  obtain ⟨z, a, hz, ha, h⟩ := taylor_recovery 𝒪[K].subtype w
    (fun i => residue_injective (w i) (he i)) s m D hn hL hs
  obtain ⟨c, hc⟩ := h y b
  exact ⟨z, a, fun j => c j, hz, ha, fun j => Valued.integer.norm_le_one (c j), hc⟩

omit [IsUltrametricDist K] in
theorem shift_zero (P : MvPolynomial (Fin n) K) : shift 0 P = P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact shift_C _ _
  | add p q hp hq => rw [map_add, hp, hq]
  | mul_X p i hp => simp [shift_X, hp]

/-- Interpolate a coefficient on an ordinary grid of units. -/
theorem unit_coeff [IsAlgClosed K] (hn : 0 < n) (D : ℕ) (b : Fin n →₀ ℕ) :
    ∃ (y : Power n D → Fin n → K) (c : Power n D → K),
      (∀ j i, ‖y j i‖ = 1) ∧ (∀ j, ‖c j‖ ≤ 1) ∧
      ∀ P : MvPolynomial (Fin n) K, P.totalDegree ≤ D →
        P.coeff b = ∑ j, c j * eval (y j) P := by
  obtain ⟨u, hu, he⟩ := directions K (D+1)
  have hs : D * (D+1) ^ (n-1) < (Finset.univ : Finset (Fin n → Fin (D+1))).card * 1 := by
    simp only [mul_one, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    calc
      _ < (D+1) * (D+1) ^ (n-1) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (Nat.succ_pos _) _)
      _ = _ := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  obtain ⟨z, a, c, -, ha, hc, h⟩ := integral (fun _ => u) (fun _ i => (hu i).le)
    (fun _ => he) Finset.univ 1 D hn (Nat.succ_pos D) hs 0 (by simp) b
  have hz (j) : a j = 0 := (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ (ha j)))
  refine ⟨fun j i => u (z j i), c, fun _ _ => hu _, hc, fun P hP => ?_⟩
  simpa only [shift_zero, hz, shift_coeff_zero] using h P hP

end
end SectionConjecture.LogBound.UnitGrid
