import SectionConjecture.LogBound.MarkedPivots.Test

/-!
# The ordinary test after reserving all equation slots

Trperiod Lemma 12.2, §17.3 and Proof-Bands §4. The minor list can
grow when extra zero rows are reserved for all possible choices of
free coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedPivots

/-- D4. Insert any number of zero rows into the price test.
In particular the new list may admit larger square minors. -/
def PaddedReadGoal : Prop :=
  ∀ {k σ τ ι : Type} [Field k] [Finite σ] [Finite τ] [Finite ι]
    (z : σ → k) (p : τ → MvPolynomial σ k) (q : ι → MvPolynomial σ k)
    (w : k →+* ℂ) (R : ℕ) (T : ℝ),
    0 < T → (∀ i, q i = 0 ∨ ∃ j, q i = p j) → Read z p w R T → Read z q w R T

/-- The ordinary test transfers to zero-padded and repeated rows, including all minors,
as required by D4 of #2098, trperiod Lemma 12.2 and §17.3. -/
theorem paddedRead : PaddedReadGoal := by
  classical
  intro k σ τ ι _ _ _ _ z p q w R T hT hq hp
  have zero_entry (d : ℕ) (i : ι) (hi : q i = 0) (c : JetHeight.Column σ d) :
      JetHeight.matrix d (algebraMap k k) z q i c = 0 := by
    simp [JetHeight.matrix, hi]
  refine ⟨hp.centre, ?_⟩
  rintro ⟨a, j⟩
  rcases j with ⟨i, c⟩ | ⟨n, r, c⟩
  · change |Real.log ‖w (JetHeight.matrix _ (algebraMap k k) z q i c)‖| < T
    rcases hq i with hi | ⟨j, hj⟩
    · simpa only [zero_entry _ _ hi, map_zero, norm_zero, Real.log_zero, abs_zero] using hT
    · have h := hp.logs ⟨a, .inl (j, c)⟩
      simpa only [catalog, JetHeight.joint, Sum.elim_inl, JetHeight.entries,
        JetHeight.matrix, Matrix.of_apply, hj] using h
  · change |Real.log ‖w ((JetHeight.matrix _ (algebraMap k k) z q).submatrix r c).det‖| < T
    by_cases hd : ((JetHeight.matrix _ (algebraMap k k) z q).submatrix r c).det = 0
    · simpa only [hd, map_zero, norm_zero, Real.log_zero, abs_zero] using hT
    · have rows (i : Fin n.val) : ∃ j, q (r i) = p j := by
        rcases hq (r i) with hi | hi
        · exact False.elim (hd (Matrix.det_eq_zero_of_row_eq_zero i
            (fun j ↦ zero_entry _ _ hi (c j))))
        · exact hi
      choose f hf using rows
      have inj : Function.Injective f := by
        intro i j hij
        by_contra hne
        apply hd
        apply Matrix.det_zero_of_row_eq hne
        funext b
        change JetHeight.matrix _ (algebraMap k k) z q (r i) (c b) =
          JetHeight.matrix _ (algebraMap k k) z q (r j) (c b)
        simp only [JetHeight.matrix, Matrix.of_apply, hf i, hf j, hij]
      have hn : n.val ≤ Nat.card τ := by
        simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f inj
      have hm : (JetHeight.matrix (a.val + 1) (algebraMap k k) z q).submatrix r c =
          (JetHeight.matrix (a.val + 1) (algebraMap k k) z p).submatrix f c := by
        ext i j
        simp only [Matrix.submatrix_apply, JetHeight.matrix, Matrix.of_apply, hf i]
      have h := hp.logs ⟨a, .inr ⟨⟨n.val, Nat.lt_succ_of_le hn⟩, f, c⟩⟩
      change |Real.log ‖w ((JetHeight.matrix _ (algebraMap k k) z p).submatrix f c).det‖|
        < T at h
      simpa only [hm] using h

end SectionConjecture.LogBound.MarkedPivots
