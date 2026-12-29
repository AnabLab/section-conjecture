import SectionConjecture.LogBound.LocalSplitting.ReceiverNorm
import SectionConjecture.LogBound.LocalSplitting.ActualInputs

/-!
# Convergence at the internal tuple of the receiver

Proof-InternalSpecialization §1. The common centre can depend on the
record. Use the actual stored coefficient field and its price at the
receiver. This avoids a uniform local estimate on all common centres.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts MovingGates Specialize
open CompositeHeights (Airy)
open Real (exp)
open scoped Classical

variable {I J : Type} [Fintype J] [Fintype I]
  {S : Bottom} {W : Coords S} {M : MarkedChart S} {w : Ink W.Var}
  {Y : Type} {R : Route S Y} {γ : R.Markings M W} {d : Axes J}
  {v : Option Nat.Primes} {K : Type} [Field K] [NumberField K]


set_option maxHeartbeats 400000 in
/-- Test a lift at a field extension with small slope of the stored place. Both the series
of the marking and the moved coordinates are then transferred back using
their actual coefficients. At sigma the original marking may have
zero slope at every extension over the rational place. In that case
only positivity of the rounded depth is needed at that slot. -/
theorem common_on_receiver_sigma (E : IntermediateField ℚ qbar) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    {ω : qbar →+* completedAt v} {z : J → completedAt v} {e : J → ℕ+} {r : J → ℝ}
    (hσ : e d.sigma = 1) (hκ : e d.cusp = M.e) (hz : ∀ j, ‖z j‖ = rad e r j)
    (hδ : ∀ i, 2 * chartDepth I 0 1 ≤ r (δ i))
    (f : Axes.Increments W I) (hf : f.Feasible) (hγ : Lit w R γ)
    (φ : K →+* qbar) (b : Airy qbar)
    (hb : ∀ o, hf.lowest o + w.s o ≤ b o)
    (hpass : ∀ j, b.press φ (Emb.ofCompleted v (ω.comp φ)) < r j / 2 ∨
      (j = d.sigma ∧ 0 < r j ∧ ∀ o : Emb qbar, o.base = v → w.h o (some 0) = 0))
    (hF : ∀ i y a, ((γ i).1 y).coeff a ∈ Set.range φ)
    (hU : ∀ j ∈ ((Axes.common E e δ hd).plug f).moved, ∀ a,
      (((Axes.common E e δ hd).plug f).U j).coeff a ∈ Set.range φ) :
    ∀ i y, RunConv ((Axes.common E e δ hd).plug f) ω z ((γ i).1 y) := by
  let P := Finset.univ.filter fun j => b.press φ (Emb.ofCompleted v (ω.comp φ)) < r j / 2
  have hP (j : J) (hj : j ≠ d.sigma) : j ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpass j).resolve_right fun h => hj h.1⟩
  obtain ⟨j, hjP, hj⟩ := Finset.exists_min_image P r ⟨d.cusp, hP _ d.ne⟩
  obtain ⟨τ, hτ, he⟩ := exists_place_below (v := v) φ b ω (Finset.mem_filter.mp hjP).2
  let o := Emb.ofCompleted v τ
  have hcost (k : J) (hk : k ∈ P) : hf.lowest o + w.s o < r k / 2 :=
    ((hb o).trans_lt hτ).trans_le (div_le_div_of_nonneg_right (hj k hk) (by norm_num))
  have hs (k : J) (hk : k ∈ P) : w.s o < r k := by
    linarith only [hcost k hk, hf.lowest.nonneg o, w.s.nonneg o]
  have hw : Within o z (Axes.common E e δ hd)
      (chartDepth I (hf.lowest o) (w.s o + 1)) := by
    refine common_within (o := o) (z := z) E e δ hd (fun i => powered_at_depth hz (δ i) ?_)
    have hi := hδ i
    unfold chartDepth at hi ⊢
    linarith only [hi, hcost (δ i) (hP _ ((d.mem_free _).mp (hd i)).2)]
  have hu : ‖z d.sigma‖ = exp (-r d.sigma) := by simp [hz d.sigma, rad, hσ]
  have hv : ‖z d.cusp‖ = exp (-(r d.cusp / (M.e.val : ℝ))) := by rw [hz _, rad, hκ]
  have hsig : w.h o (some 0) < r d.sigma := by
    rcases hpass d.sigma with h | ⟨-, hr, h0⟩
    · exact (w.hs o (some 0)).trans_lt (hs _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · rw [h0 o rfl]
      exact hr
  have hc := (TraceCharts.marks_at_depth hw (lt_add_one (w.s o)) f (hf.bound o) hsig
    ((w.hs o none).trans_lt (hs d.cusp (hP _ d.ne))) hu hv hγ).2
  unfold o at hc
  rw [Emb.cHom_ofCompleted] at hc
  exact fun i y => RunConv.of_coeff_norm (τ := τ) (σ := ω) (s := (Axes.common E e δ hd).plug f)
    (fun j hj a => he _ (hU j hj a))
    (fun a => he _ (hF i y a)) (hc i y)

/-- Test a lift at a field extension with small slope of the stored place. Both the series
of the marking and the moved coordinates are then transferred back using
their actual coefficients. No movement of the tuple or its phases occurs. -/
theorem common_on_receiver (E : IntermediateField ℚ qbar) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    {ω : qbar →+* completedAt v} {z : J → completedAt v} {e : J → ℕ+} {r : J → ℝ}
    (hσ : e d.sigma = 1) (hκ : e d.cusp = M.e) (hz : ∀ j, ‖z j‖ = rad e r j)
    (hδ : ∀ i, 2 * chartDepth I 0 1 ≤ r (δ i))
    (f : Axes.Increments W I) (hf : f.Feasible) (hγ : Lit w R γ)
    (φ : K →+* qbar) (b : Airy qbar)
    (hb : ∀ o, hf.lowest o + w.s o ≤ b o)
    (hpass : ∀ j, b.press φ (Emb.ofCompleted v (ω.comp φ)) < r j / 2)
    (hF : ∀ i y a, ((γ i).1 y).coeff a ∈ Set.range φ)
    (hU : ∀ j ∈ ((Axes.common E e δ hd).plug f).moved, ∀ a,
      (((Axes.common E e δ hd).plug f).U j).coeff a ∈ Set.range φ) :
    ∀ i y, RunConv ((Axes.common E e δ hd).plug f) ω z ((γ i).1 y) :=
  common_on_receiver_sigma E δ hd hσ hκ hz hδ f hf hγ φ b hb (fun j => Or.inl (hpass j)) hF hU

end SectionConjecture.LogBound.LocalSplitting
end
