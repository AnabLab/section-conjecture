import SectionConjecture.LogBound.LocalSplitting.ChargedTuple

/-!
# Common convergence using only the coordinates read by the wire

At a zero slot hit by a designated increment, the substituted price
forces the whole new rate to vanish at this extension. At the sigma
axis it forces only the original sigma price to vanish. Take a minimum
over the strict tests, which always include the cusp.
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
/-- Convergence at the common tuple from the price of the issued wire.
Only the cusp, sigma and the coordinates hit by δ are read. The zero
slots are those certified across all extensions of the place. -/
theorem common_at_wire (E : IntermediateField ℚ qbar) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    {ω : qbar →+* completedAt v} {z : J → completedAt v} {e : J → ℕ+} {r : J → ℝ}
    (hσ : e d.sigma = 1) (hκ : e d.cusp = M.e) (hz : ∀ j, ‖z j‖ = rad e r j)
    (hδ : ∀ i, 2 * chartDepth I 0 1 ≤ r (δ i))
    (f : Axes.Increments W I) (hf : f.Feasible) (hγ : Lit w R γ)
    (φ : K →+* qbar) (C B : Airy qbar) (n : ℕ)
    (hC : ∀ o, hf.lowest o ≤ C o)
    (T : Option Nat.Primes → Finset J) (hT : ∀ i, δ i ∉ T v)
    (zeros : Finset J) (hc : d.cusp ∉ zeros)
    (hzero : ∀ o : Emb qbar, o.base = v → ∀ j ∈ zeros,
      (((Axes.common E e δ hd).plug f).after I w C B n T).h o j = 0)
    (hpaid : ∀ j, zeroOn zeros ((newRate I w C B n).press φ
      (Emb.ofCompleted v (ω.comp φ))) j < r j / 2)
    (hF : ∀ i y a, ((γ i).1 y).coeff a ∈ Set.range φ)
    (hU : ∀ j ∈ ((Axes.common E e δ hd).plug f).moved, ∀ a,
      (((Axes.common E e δ hd).plug f).U j).coeff a ∈ Set.range φ) :
    ∀ i y, RunConv ((Axes.common E e δ hd).plug f) ω z ((γ i).1 y) := by
  let b := newRate I w C B n
  let plug := (Axes.common E e δ hd).plug f
  have hb (o : Emb qbar) : hf.lowest o + w.s o ≤ b o :=
    (add_le_add (hC o) le_rfl).trans (add_le_newRate I w C B n o)
  let P := Finset.univ.filter fun j => b.press φ (Emb.ofCompleted v (ω.comp φ)) < r j / 2
  have outside (j : J) (hj : j ∉ zeros) : j ∈ P := by
    have pay := hpaid j
    rw [zeroOn_of_not_mem hj] at pay
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pay⟩
  have half_pos {j : J} (hj : j ∈ zeros) : 0 < r j / 2 := by
    have pay := hpaid j
    rw [zeroOn, if_pos hj] at pay
    exact pay
  have hcusp := outside d.cusp hc
  have hP (i : I) : δ i ∈ P := by
    by_cases h : δ i ∈ zeros
    · let o := Emb.ofCompleted v ω
      have h0 := hzero o rfl (δ i) h
      have fresh := plug.after_new I w C B n T o (δ i) (hd i)
      rw [if_neg (show δ i ∉ T o.base from hT i)] at fresh
      have rate : b o = 0 := fresh.symm.trans h0
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (b.press_le_comp (p := v) φ ω).trans_lt (rate.trans_lt (half_pos h))⟩
    · exact outside _ h
  obtain ⟨j, hjP, hj⟩ := Finset.exists_min_image P r ⟨d.cusp, hcusp⟩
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
    linarith only [hi, hcost (δ i) (hP i)]
  have hu : ‖z d.sigma‖ = exp (-r d.sigma) := by simp [hz d.sigma, rad, hσ]
  have hv : ‖z d.cusp‖ = exp (-(r d.cusp / (M.e.val : ℝ))) := by rw [hz _, rad, hκ]
  have hsig : w.h o (some 0) < r d.sigma := by
    by_cases h : d.sigma ∈ zeros
    · have keep : some 0 ∉ plug.moved := fun hh => ((Axes.mem_moved W _).mp hh).2 rfl
      have old := plug.after_kept I w C B n T o (some 0) keep
      have h0 : w.h o (some 0) = 0 := old.symm.trans (hzero o rfl d.sigma h)
      rw [h0]
      linarith only [half_pos h]
    · exact (w.hs o (some 0)).trans_lt (hs _ (outside _ h))
  have hc := (TraceCharts.marks_at_depth hw (lt_add_one (w.s o)) f (hf.bound o) hsig
    ((w.hs o none).trans_lt (hs d.cusp hcusp)) hu hv hγ).2
  unfold o at hc
  rw [Emb.cHom_ofCompleted] at hc
  exact fun i y => RunConv.of_coeff_norm (τ := τ) (σ := ω) (s := (Axes.common E e δ hd).plug f)
    (fun j hj a => he _ (hU j hj a))
    (fun a => he _ (hF i y a)) (hc i y)

end SectionConjecture.LogBound.LocalSplitting
end
