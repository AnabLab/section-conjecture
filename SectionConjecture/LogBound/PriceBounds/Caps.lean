import SectionConjecture.LogBound.PriceBounds.Rates

/-!
# A simultaneous cap for the marked alternatives

(23.1)–(23.2) and Supplement 5, Proposition 44. Normalize the
unaveraged costs before imposing the two conditioning events.
-/

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux
open PriceRows RowTests RowCost Scales

variable {k q D T H G F C W : ℝ}

attribute [local instance] Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited

variable {hk : 2 ≤ k} {b j : ℕ} {L : ℝ} {a : Suite hk b j}

/-- Hypotheses on the coefficients and the variable depths, taken
before the cloud limit. C is the offset at the fixed scale k. -/
structure Growth (a : Suite hk b j) (H q G C : ℝ) : Prop where
  count : (Fintype.card a.J : ℝ) ≤ a.N
  expansion : ∃ D T : ℝ, Orders k b j D T G ∧
    a.s.offset ≤ C + G * (D * H + Real.log (2 * D)) + G * ((1 + T) * k)
  axes : ∀ i, Accepts G q (a.s.slope i) (a.S i)

/-- A single cap for the whole marked row. The common-place
density and the replica number do not multiply this cap. -/
theorem Growth.cap (h : Growth a H q G C) (hr : Rate k H q)
    (hf : tick b * C ≤ k⁻¹ * signal k j) :
    RowTests.Cap a.s (units hk b j) a.N a.S (charge G * q) := by
  obtain ⟨D, T, ho, hb⟩ := h.expansion
  have hG := ho.factor
  have hg : 1 ≤ charge G := by unfold charge; nlinarith
  have hq : 0 ≤ q := le_trans (by positivity) hr.step
  have ha := fun i => (h.axes i).bound hG hq
  refine ⟨h.count, fun i => (ha i).1, ?_, ho.offset hk hr.one hr.step hr.height hf hb,
    fun i => (ha i).2⟩
  change 1 / k ≤ _
  rw [one_div]
  exact hr.step.trans (le_mul_of_one_le_left hq hg)

/-- Going to the cloud limit pays for an arbitrary fixed offset,
including a maximum over the finitely many marked frames at k.
All of the other data may depend on both indices. -/
theorem cloud (hk : 2 ≤ k) (C : ℝ) :
    ∀ᶠ b in atTop, ∀ (j : ℕ) (a : Suite hk b j) (H q G L W : ℝ),
      Rate k H q → Growth a H q G C →
      L * (5 * a.Z) * (invoice a.N * (2 + a.N)) * charge G ≤ W →
      a.Limit L q W := by
  filter_upwards [fixed hk C] with b hb
  intro j a H q G L W hr h hW
  exact ⟨_, _, h.cap hr (hb j), le_rfl, hW⟩

end
end SectionConjecture.LogBound.PriceBounds
