import SectionConjecture.LogBound.PlaneAnchor.PlaneLimit

/-!
# Construct the mixed Hodge structure of the plane limit from the central cone

For #3672, Prefix II of #2920. The central inclusion identifies the two lower
weight steps, so opposition there follows from the mixed Hodge structure of
the central curve. The statement and proof sketch are due to oai-miner in #5225.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitWeight

open Matrix OAI.NumberTheory.Transcendence.Groups

variable {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]

/-- Keep the given marked inclusion of the central curve while adjoining
the weight-two quotient. The flag on the kernel is specified only at its
potentially nontrivial step. -/
theorem collapse_hodge (X : MHS c) (wb : X.W (-1) = ⊥) (wt : X.W 1 = ⊤)
    (ft : X.F 0 = ⊤) (fb : X.F 2 = ⊥)
    (A : Matrix n n ℂ) (ha : IsRationalPoint ℚ A) (sq : A.mulVecLin ^ 2 = 0)
    (B : Matrix n c ℂ) (hb : IsRationalPoint ℚ B) (inj : Function.Injective B.mulVecLin)
    (im : LinearMap.range B.mulVecLin = LinearMap.ker A.mulVecLin)
    (graph : (X.W 0).map B.mulVecLin = LinearMap.range A.mulVecLin)
    (F : ℤ → Submodule ℂ (n → ℂ)) (hf : Antitone F) (h0 : F 0 = ⊤) (h2 : F 2 = ⊥)
    (cover : LinearMap.ker A.mulVecLin ⊔ F 1 = ⊤)
    (hol : (X.F 1).map B.mulVecLin = LinearMap.ker A.mulVecLin ⊓ F 1) :
    ∃ M : MHS n, M.W = weight A.mulVecLin ∧ M.F = F ∧
      (∀ i, (M.W i).map A.mulVecLin ≤ M.W (i - 1)) ∧ X.IsHom M B := by
  have hRK : LinearMap.range A.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    apply LinearMap.range_le_ker_iff.mpr
    rw [pow_two] at sq
    exact sq
  have mono : Monotone (weight A.mulVecLin) := by
    intro i j hij
    unfold weight
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | exact hRK | omega
  have w0 : weight A.mulVecLin 0 = LinearMap.range A.mulVecLin := by simp [weight]
  have w1 : weight A.mulVecLin 1 = LinearMap.ker A.mulVecLin := by simp [weight]
  have cR := ha.definedOver_range.conjSub_eq
  have cK := ha.definedOver_ker.conjSub_eq
  have hol' := congrArg conjSub hol
  rw [hb.conjSub_map, map_inf, cK] at hol'

  -- In weight zero the central Hodge step misses the graph part.
  have bot : X.W 0 ⊓ X.F 1 = ⊥ := by
    have d := X.opposed.disjoint 0 1 0 rfl
    simpa only [zero_sub, wb, ft, map_top, bot_sup_eq, inf_top_eq,
      inf_of_le_left inf_le_left, le_bot_iff] using d
  have hbot : LinearMap.range A.mulVecLin ⊓ F 1 = ⊥ := by
    calc
      _ = LinearMap.range A.mulVecLin ⊓ (LinearMap.ker A.mulVecLin ⊓ F 1) := by
        rw [← inf_assoc, inf_of_le_left hRK]
      _ = ⊥ := by rw [← graph, ← hol, ← Submodule.map_inf _ inj, bot, Submodule.map_bot]

  -- Transport both conditions on the middle grade along the given injection.
  have d := X.opposed.disjoint 1 1 1 rfl
  have s := X.opposed.spanning 1 1 1 rfl
  simp only [sub_self, wt, top_inf_eq] at d s
  have md := Submodule.map_mono (f := B.mulVecLin) d
  have ms := Submodule.map_mono (f := B.mulVecLin) s
  simp only [Submodule.map_inf _ inj, Submodule.map_sup, Submodule.map_top,
    graph, hol, hol', im] at md ms

  have short : IsOpposed (fun k => weight A.mulVecLin (k + 2))
      (fun p => F (p + 1)) (fun q => conjSub (F (q + 1))) := by
    refine opposed_of_short (fun _ _ h => mono (by omega)) (by simp [weight]) (by simp [weight])
      (fun _ _ h => hf (by omega)) h2 h0 (fun _ _ h => conjSub.monotone (hf (by omega)))
      ?_ ?_ (disjoint_iff.mpr hbot) ?_ cover ?_ md ms
    · rw [show (1 : ℤ) + 1 = 2 by rfl, h2, map_bot]
    · rw [show (-1 : ℤ) + 1 = 0 by rfl, h0, map_top]
    · change Disjoint (LinearMap.range A.mulVecLin) (conjSub (F 1))
      rw [disjoint_iff, ← cR, ← map_inf, hbot, map_bot]
    · change LinearMap.ker A.mulVecLin ⊔ conjSub (F 1) = ⊤
      rw [← cK, ← map_sup, cover, map_top]

  refine ⟨{ W := weight A.mulVecLin, F := F, defined_W := fun w => ?_, opposed := ?_ },
    rfl, rfl, fun i => ?_, ⟨hb, fun i => ?_, fun p => ?_⟩⟩
  · unfold weight
    split_ifs
    exacts [definedOver_sub_bot, ha.definedOver_range, ha.definedOver_ker, definedOver_sub_top]
  · simpa using short.shift 1 1
  · change (weight A.mulVecLin i).map A.mulVecLin ≤ weight A.mulVecLin (i - 1)
    rcases le_or_gt i 1 with hi | hi
    · exact (LinearMap.le_ker_iff_map.mp ((mono hi).trans w1.le)).le.trans bot_le
    · exact LinearMap.map_le_range.trans (w0.ge.trans (mono (by omega)))
  · change (X.W i).map B.mulVecLin ≤ weight A.mulVecLin i
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have h := bot_unique ((X.opposed.monoW (show i ≤ -1 by omega)).trans wb.le)
      rw [h, Submodule.map_bot]
      exact bot_le
    · exact graph.le.trans w0.ge
    · exact LinearMap.map_le_range.trans (im.le.trans (w1.ge.trans (mono (by omega))))
  · change (X.F p).map B.mulVecLin ≤ F p
    rcases lt_trichotomy p 1 with hp | rfl | hp
    · exact le_top.trans (h0.ge.trans (hf (by omega)))
    · exact hol.le.trans inf_le_right
    · have h := bot_unique ((X.opposed.antiF (show 2 ≤ p by omega)).trans fb.le)
      rw [h, Submodule.map_bot]
      exact bot_le

end SectionConjecture.LogBound.PlaneAnchor.LimitWeight
