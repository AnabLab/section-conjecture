import SectionConjecture.LogBound.LocalSplitting.ReceiverAuxiliary

/-!
# Locating the specialization on the ordinary chart

Trperiod 982–1013. Estimate the change on all the generators to
distinguish the local sheet through the origin.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds HodgeBounds MarkedCharts MovingGates Specialize
open scoped Classical
open Real (exp)

variable {A J : Type} [Fintype A] [Fintype J]

private theorem residue_le {K : Type} [NormedField K] (σ : qbar →+* K)
    (a : A → K) (b : J → K) {f : Puiseux (A ⊕ J) qbar}
    (h : Absolute σ (Sum.elim a b) f) :
    ‖(spec σ a f).coeff 0‖ ≤ termNorm σ (Sum.elim a b) f := by
  have e := term_spec σ a b f 0
  simp only [term, RingHom.id_apply, mon_zero, mul_one] at e
  rw [e]
  refine (norm_tsum_le_tsum_norm (summable_norm_fiber h 0)).trans ?_
  exact (summable_norm_fiber h 0).tsum_le_tsum_of_inj (fun m : A → ℤ => Sum.elim m (0 : J → ℤ))
    (elim_injective_left 0)
    (fun _ _ => norm_nonneg _) (fun _ => le_rfl) h.summable

variable {k R I Z L : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Fintype I] [Fintype Z] {qa qb : R →+* qbar} {η : I → Option Z}
    (l : Lift k qa (some : I → Option I)) (l' : Lift k qb η)
    {E E' : IntermediateField ℚ qbar} {d : Axes J}
    (u : Axes.Inputs (d.right A) E I) (v : Axes.Inputs d E' Z)
    {a : L → R} (D : Control l.map a)

-- Use the same decidable equality on the expanded axes as in `Lift.read`.
local instance (priority := high) : DecidableEq (A ⊕ J) := Classical.typeDecidableEq _

/-- The estimate holds on any list included in the control, and
does not require the correction variables to be nonzero. -/
theorem Control.near (o : Emb qbar) (z : A → completedAt o.base)
    {b : J → completedAt o.base} (hb : ∀ i, b i ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hw : Within o (Sum.elim z b) u (chartDepth I (D.slope o) r))
    (h : ∀ x, spec o.cHom z (l.read u x) = up o.cHom (l'.read v x)) (j : L) :
    ‖o.cHom (qb (a j)) - o.cHom (qa (a j))‖ ≤ exp (-r) := by
  obtain ⟨i, hi⟩ := D.includes j
  let f := sew I qbar (D.w i)
  have hp : ∀ d ∈ f.support, 0 ≤ d := by
    intro d hd
    by_contra hn
    exact hd (coeff_sew_of_not_nonneg _ hn)
  obtain ⟨hc, ht⟩ := runConv_centred (s := u.subst) (σ := o.cHom) (z := Sum.elim z b)
    (C := D.slope o) hr hp ((coeff_zero_sew _).trans (D.zero i))
    (fun d _ => by rw [Emb.norm_cHom]; exact D.estimate o i d) (fun j _ => (hw j).1)
    (fun j => by
      rw [majPt, ite_eq_left (show j ∈ u.subst.moved from Finset.mem_univ j)]
      exact (hw j).2)
  have hc' := (hc.value (fun d hd i _ => hp d hd i)).1
  have he : u.subst.run f + HahnSeries.C (qa (a j)) = l.read u (a j) := by
    rw [← Subst.run_C u.subst, ← Subst.run_add]
    unfold f
    rw [hi, map_sub, sew_C, show MvPowerSeries.constantCoeff (l.map (a j)) = qa (a j)
      from RingHom.congr_fun l.through.2 _, sub_add_cancel]
    rfl
  have hh := h (a j)
  rw [← he, spec_add hb hc' (absolute_C _), spec_C] at hh
  have heq := congrArg (fun x : Puiseux J (completedAt o.base) => x.coeff 0) hh
  simp only [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_same,
    coeff_up, l'.read_constant] at heq
  rw [← heq, add_sub_cancel_right]
  exact (residue_le o.cHom z b hc').trans ht

end SectionConjecture.LogBound.LocalSplitting.Receiver
