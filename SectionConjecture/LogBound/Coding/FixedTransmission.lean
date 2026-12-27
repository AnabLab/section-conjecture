import SectionConjecture.LogBound.Coding.EndpointJets

/-!
# Fixing the switches before the level-dependent inputs

Proof-Bands §3, pocode 121–193. The integral representative of a
fixed switch has constant norm and degree. Rename the time, point
and basis variables to the input slots of the encoder. The output
retains its price and the same code works at every required jet order.
-/

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open MvPolynomial Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {V : FI} {R a : ℕ}

/-- The two fixed charges of the cleared switch. -/
def charge (R : ℕ) (U : MvPolynomial (Key (arity V)) ℚ)
    (s : MvPolynomial (Motion (arity V)) ℤ) : ℝ :=
  log (1 + ‖s‖) + (switchAt U (switchPoly R)).totalDegree

/-- The output estimates and identities for one of the two changes
using all the physical variables of the finite presentation. -/
def Transmits (B : Band) (k c : ℝ) (D a r R : ℕ) (U : MvPolynomial (Key (arity V)) ℚ)
    (f : Payload V) (u : IntegerEncodingPolynomial (arity V)) : Prop :=
  let g := code B true r R k
  ‖u‖ ≤ k ^ (5 + code.feeDegree (arity V) R) ∧
  (∀ m ∈ u.support, 0 < m .u ∧ m .u ≤ ⌈k ^ (4 * B.upper)⌉₊ ∧ 0 < m .w ∧ m .v = 0 ∧
    (m .b : ℝ) ≤ code.binaryFactor R c * ramp B k * m .u ∧
    m .c ≤ (R + 1) * m .u ∧ m .j ≤ R * m .u ∧
    m .w ≤ (switchAt U (switchPoly R)).totalDegree * m .u ∧
    (m .t : ℝ) ≤ c * ramp B k * m .u ∧ ∀ i, (m (.x i) : ℝ) ≤ c * ramp B k * m .u) ∧
  ∀ d : ℕ, Switched D g.H a r R g.K U f u d

/-- At each sufficiently large k, every cleared switch within the
fixed budget accepts all the varying inputs. The integral clearing
equation is in the original point and basis slots. -/
theorem fixed_transmission (V : FI) (B : Band) {r : ℕ} (hr : 0 < r) (hR : r ≤ R)
    {c W : ℝ} (hc : 0 ≤ c) (hW : 0 ≤ W) :
    ∀ᶠ k : ℝ in atTop,
      ∀ {a D : ℕ} {U : MvPolynomial (Key (arity V)) ℚ}
        {s : MvPolynomial (Motion (arity V)) ℤ} {f : Payload V}
        {p : MvPolynomial (Option (withBasis V).α) ℤ},
      map (algebraMap ℤ ℚ) s = C (a : ℚ) * -switchAt U (switchPoly R) →
      charge R U s ≤ W → 0 < D → map (algebraMap ℤ ℚ) p = C (D : ℚ) * f →
      (f.totalDegree : ℝ) ≤ c * ramp B k → log D ≤ c * ramp B k →
      D * ‖f‖ ≤ exp (c * ramp B k) →
      ∃ u, Transmits B k (W + c) D a r R U f u := by
  filter_upwards [eventually_ge_atTop 1, code.transmit_arc B r R (arity V) (W + c)
    hr hR (add_nonneg hW hc)] with k hk h
  intro a D U s f p hs hsw hD hp hd hden hnorm
  have hq : map (algebraMap ℤ ℚ) (rename (key V) p) =
      C (D : ℚ) * rename (key V) f := by rw [map_rename, hp, map_mul, rename_C]
  have hcost : D * ‖rename (key V) f‖ ≤ exp (c * ramp B k) :=
    (mul_le_mul_of_nonneg_left (norm_rename_le ..) (Nat.cast_nonneg _)).trans hnorm
  have h1 := code.ramp_one B hk
  have h2 := hsw.trans (le_mul_of_one_le_right hW h1)
  have h3 := log_nonneg (le_add_of_nonneg_right (norm_nonneg s) : 1 ≤ 1 + ‖s‖)
  have h4 := Nat.cast_nonneg (α := ℝ) (switchAt U (switchPoly R)).totalDegree
  have h5 := mul_nonneg hc (zero_le_one.trans h1)
  have h6 : c * ramp B k ≤ (W + c) * ramp B k :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hW) (zero_le_one.trans h1)
  have h7 : ((rename (key V) f).totalDegree : ℝ) ≤ c * ramp B k :=
    (Nat.cast_le.mpr (totalDegree_rename_le _ _)).trans hd
  unfold charge at h2
  obtain ⟨u, _, hu, hm, he⟩ := h hD hs hq hcost
    (by linarith only [h2, h4, h5]) (hden.trans h6) h6
    (by rw [Nat.cast_add]; linarith only [h2, h3, h7])
  exact ⟨u, hu, hm, fun _ _ => he _⟩

end
end SectionConjecture.LogBound.Coding.OutputJets
