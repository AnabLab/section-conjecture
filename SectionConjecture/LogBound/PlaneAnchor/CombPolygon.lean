import SectionConjecture.LogBound.PlaneAnchor.SlitTeeth

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open scoped unitInterval

/-- One continuous parametrization for the entire family of polygons,
including both traversals of the access path. -/
theorem comb_polygon :
    ∃ f : ℝ → ℝ → ℂ → I → ℂ,
      Continuous (fun p : ℝ × ℝ × ℂ × I => f p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ∀ (R r : ℝ) (z : ℂ),
        f R r z 0 = -(↑(R + 2) : ℂ) * Complex.I ∧
        f R r z 1 = -(↑(R + 2) : ℂ) * Complex.I ∧
        (∀ (k : Fin 7) (t : I) (u : ℝ), u ∈ Set.Icc 0 1 →
          9 * (t : ℝ) = k.val + u → f R r z t = leg R r z k u) ∧
        (∀ (k : Fin 2) (t : I) (u : ℝ), u ∈ Set.Icc 0 1 →
          9 * (t : ℝ) = 9 - (k.val + u) →
            f R r z t = leg R r z (Fin.castLE (by decide) k : Fin 7) u) ∧
        ∀ t, ∃ (k : Fin 7) (u : ℝ), u ∈ Set.Icc 0 1 ∧ f R r z t = leg R r z k u := by
  -- the vertices of the closed polygon, in the order in which they are visited
  obtain ⟨idx, hi, hi7, hi8, hi9⟩ : ∃ idx : ℕ → Fin 8,
      (∀ k : Fin 7, idx k.val = k.castSucc ∧ idx (k.val + 1) = k.succ) ∧
      idx 7 = 7 ∧ idx 8 = 1 ∧ idx 9 = 0 :=
    ⟨fun j => if h : j < 8 then ⟨j, h⟩ else ⟨9 - j, by omega⟩, by decide⟩
  -- the ramp `max 0 (min 1 x)` is `0` left of `0`, `1` right of `1` and `x` in between
  have ramp0 : ∀ x : ℝ, x ≤ 0 → max 0 (min 1 x) = 0 := fun x hx =>
    max_eq_left ((min_le_right 1 x).trans hx)
  have ramp1 : ∀ x : ℝ, 1 ≤ x → max 0 (min 1 x) = 1 := fun x hx => by
    rw [min_eq_left hx, max_eq_right zero_le_one]
  have rampId : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → max 0 (min 1 x) = x := fun x h0 h1 => by
    rw [min_eq_right h1, max_eq_right h0]
  -- the ramps add up the differences of the vertices visited so far
  have gen : ∀ (g : ℕ → ℂ) (k : ℕ) (u : ℝ), 0 ≤ u → u ≤ 1 → ∀ N, k < N →
      ∑ j ∈ Finset.range N, (g (j + 1) - g j) * ((max 0 (min 1 (k + u - j)) : ℝ) : ℂ) =
        (1 - (u : ℂ)) * g k + u * g (k + 1) - g 0 := by
    intro g k u hu0 hu1 N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rw [Finset.sum_range_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hN with h | h
      · have hN' : (k : ℝ) + 1 ≤ N := by exact_mod_cast h
        rw [ih h, ramp0 ((k : ℝ) + u - N) (by linarith), Complex.ofReal_zero, mul_zero,
          add_zero]
      · subst h
        have h1 : ∀ j ∈ Finset.range k,
            (g (j + 1) - g j) * ((max 0 (min 1 (k + u - j)) : ℝ) : ℂ) = g (j + 1) - g j := by
          intro j hj
          have : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hj
          rw [ramp1 ((k : ℝ) + u - j) (by linarith), Complex.ofReal_one, mul_one]
        rw [Finset.sum_congr rfl h1, Finset.sum_range_sub g k, add_sub_cancel_left,
          rampId u hu0 hu1]
        ring
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℂ → I → ℂ, ∀ R r z t, f R r z t = vertex R r z (idx 0) +
      ∑ j ∈ Finset.range 9, (vertex R r z (idx (j + 1)) - vertex R r z (idx j)) *
        ((max 0 (min 1 (9 * (t : ℝ) - j)) : ℝ) : ℂ) := ⟨_, fun _ _ _ _ => rfl⟩
  -- on the `k`-th ninth, the path runs along the `k`-th side of the closed polygon
  have seg : ∀ (R r : ℝ) (z : ℂ) (t : I) (k : ℕ) (u : ℝ), k < 9 → 0 ≤ u → u ≤ 1 →
      9 * (t : ℝ) = k + u →
      f R r z t = (1 - (u : ℂ)) * vertex R r z (idx k) + u * vertex R r z (idx (k + 1)) := by
    intro R r z t k u hk hu0 hu1 ht
    rw [hf, ht, gen (fun j => vertex R r z (idx j)) k u hu0 hu1 9 hk]
    ring
  have hv (k : Fin 8) : Continuous (fun p : ℝ × ℝ × ℂ × I => vertex p.1 p.2.1 p.2.2.1 k) := by
    fin_cases k <;> simp [vertex] <;> fun_prop
  refine ⟨f, ?_, fun R r z => ?_⟩
  · simp only [hf]
    fun_prop
  have out : ∀ (k : Fin 7) (t : I) (u : ℝ), u ∈ Set.Icc 0 1 → 9 * (t : ℝ) = k.val + u →
      f R r z t = leg R r z k u := by
    intro k t u hu ht
    rw [seg R r z t k u (by omega) hu.1 hu.2 ht, (hi k).1, (hi k).2]
    rfl
  have ret : ∀ (k : Fin 2) (t : I) (u : ℝ), u ∈ Set.Icc 0 1 →
      9 * (t : ℝ) = 9 - (k.val + u) →
        f R r z t = leg R r z (Fin.castLE (by decide) k : Fin 7) u := by
    intro k t u hu ht
    have h72 : vertex R r z 7 = vertex R r z 2 := by simp [vertex]
    fin_cases k
    · have := seg R r z t 8 (1 - u) (by norm_num) (by linarith [hu.2]) (by linarith [hu.1])
        (by simp at ht; push_cast; linarith)
      rw [this, hi8, hi9]
      show _ = (1 - (u : ℂ)) * vertex R r z 0 + u * vertex R r z 1
      push_cast
      ring
    · have := seg R r z t 7 (1 - u) (by norm_num) (by linarith [hu.2]) (by linarith [hu.1])
        (by simp at ht; push_cast; linarith)
      rw [this, hi7, hi8, h72]
      show _ = (1 - (u : ℂ)) * vertex R r z 1 + u * vertex R r z 2
      push_cast
      ring
  refine ⟨?_, ?_, out, ret, ?_⟩
  · rw [out 0 0 0 ⟨le_rfl, zero_le_one⟩ (by simp)]
    simp [leg, vertex]
  · rw [ret 0 1 0 ⟨le_rfl, zero_le_one⟩ (by simp)]
    simp [leg, vertex]
  · -- every time lies in one of the nine segments
    intro t
    obtain ⟨k, -, hk, hu⟩ := SlitTeeth.exists_segment (m := 0) (l := 9) (by norm_num)
      (x := 9 * (t : ℝ)) (by push_cast; linarith [t.2.1]) (by push_cast; linarith [t.2.2])
    by_cases h7 : k < 7
    · exact ⟨⟨k, h7⟩, _, hu, out ⟨k, h7⟩ t _ hu (by simp)⟩
    · have hu' : 1 - (9 * (t : ℝ) - k) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
      obtain rfl | rfl : k = 7 ∨ k = 8 := by omega
      · exact ⟨Fin.castLE (by decide) (1 : Fin 2), _, hu', ret 1 t _ hu' (by simp; ring)⟩
      · exact ⟨Fin.castLE (by decide) (0 : Fin 2), _, hu', ret 0 t _ hu' (by simp; ring)⟩

end SectionConjecture.LogBound.PlaneAnchor.Comb
