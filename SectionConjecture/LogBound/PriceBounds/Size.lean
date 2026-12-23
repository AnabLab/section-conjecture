import SectionConjecture.LogBound.PriceBounds.Pointwise

/-!
# Size conditions before the loss is supplied

§23.5, §23.8 and addendum Proposition 44. The presentation
format and the polylogarithmic envelope are fixed first. The
bound on the offset can depend on the selected field at k.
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

variable {B : Band} {u N Z : ℝ}

variable {a₀ s M : ℝ} {m : ℕ}

/-- Direct size conditions at a fixed list depth. Neither the
prescribed loss nor the replica index enters these inequalities. -/
structure Size (k s F C : ℝ) (m : ℕ) (N Z G : ℝ) : Prop where
  count : 0 ≤ N
  bound : N ≤ F
  threshold : 0 ≤ Z
  windows : Z ≤ F * (k / k ^ s) ^ 2
  nonneg : 0 ≤ G
  logarithm : G ≤ C * (1 + Real.log k) ^ m

/-- A scale large enough for both places at the given loss.
The cutoff is required to work on the whole range of exponents. -/
def Large (B : Band) (k u F C : ℝ) (m : ℕ) :=
  ∀ a s N Z G : ℝ, B.admits a s → Size k s F C m N Z G →
    FormatBound B k u F N Z G ∧ 2 * tolerance B k a s G < 1

/-- The loss can be supplied after fixing F, C, and m. -/
theorem large (B : Band) (hF : 1 ≤ F) (hC : 0 ≤ C) (m : ℕ) (hu : 0 < u) :
    ∀ᶠ k : ℝ in atTop, Large B k u F C m := by
  filter_upwards [eventualFormat B hF m hC hu, small B m hC] with k h t
  intro a s N Z G ha z
  exact ⟨h a s N Z G ha z.count z.bound z.threshold z.windows z.nonneg z.logarithm,
    t a s G ha z.nonneg z.logarithm⟩

/-- The majorant M for the constant offset may be chosen after
k and the coefficient fields. -/
def Bounded (a : Suite hk b j) (s F C : ℝ) (m : ℕ) (M H q : ℝ) :=
  ∃ G, Size k s F C m a.N a.Z G ∧ Growth a H q G M

/-- Pay for a single marked comparison at its own exponents.
The same bound holds for a variable number of alternatives. -/
theorem Bounded.limit (h : Bounded a s F C m M H q)
    (hl : Large B k u F C m) (ha : B.admits a₀ s) (hr : Rate k H q)
    (hf : tick b * M ≤ k⁻¹ * signal k j) (hL : L ≤ F) :
    a.Limit L q (RowTests.factor B k u (constant F)) := by
  obtain ⟨G, hG, hg⟩ := h
  exact ⟨_, _, hg.cap hr hf, le_rfl, (hl _ _ _ _ _ ha hG).1.invoiced hk hL⟩

/-- The specialization needs the same loss as the matched rows
and the strict margin for the pointwise estimate. -/
theorem Size.pointwise (hk : 2 ≤ k) (h : Size k s F C m N Z G)
    (hl : Large B k u F C m) (ha : B.admits a₀ s) :
    2 * tolerance B k a₀ s G < 1 ∧
    Z * RowMean.factor N * charge G ≤ RowTests.factor B k u (constant F) := by
  obtain ⟨hf, ht⟩ := hl _ _ _ _ _ ha h
  exact ⟨ht, hf.localCharge hk⟩

end
end SectionConjecture.LogBound.PriceBounds
