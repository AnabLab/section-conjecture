import SectionConjecture.LogBound.LocalSplitting.ArcMajorant

/-!
# Convergence for both receiver substitutions

Trperiod 982–1013 and trmark 119–141. At a corrected arc point use
the actual time and error roots, with only an upper bound for the errors.
At the common point the inputs are just powers of the Δ roots.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MovingGates Specialize
open Real (exp)

open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open Radial Ground
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]
  {E : IntermediateField ℚ qbar} {d : Axes J} {o : Emb qbar}
  {u : Axes.Inputs d E I} {z : J → completedAt o.base} {R : ℝ}

/-- Room for a fixed tuple of chart arguments, measured before
evaluation by summing the norms of the terms. -/
def Within (o : Emb qbar) (z : J → completedAt o.base) (u : Axes.Inputs d E I) (R : ℝ) : Prop :=
  ∀ i, Absolute o.cHom z (u.val i) ∧ termNorm o.cHom z (u.val i) ≤ exp (-R)

omit [Fintype I] in
theorem common_within (E : IntermediateField ℚ qbar) (e : J → ℕ+)
    (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    (hδ : ∀ i, ‖z (δ i)‖ ^ (e (δ i) : ℕ) ≤ exp (-R)) :
    Within o z (Axes.common E e δ hd) R := by
  intro i
  obtain ⟨ha, hn⟩ := power_norm o.cHom z e (δ i)
  exact ⟨ha, hn.le.trans (hδ i)⟩

section Arc

variable {F V D : Type} [Field F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)
  [Fintype D] {a : ℕ} {H L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart φ V D a H L) (y : D → Small φ v U.t b)
  {A X : Type} [Fintype A] [Fintype X]

omit [Fintype I] [Fintype X] in
theorem arc_within (hE : ∀ x, φ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+)
    (t : A) (r : X → A) (n : ℕ) (slot : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    (hL : 0 ≤ L) (ho : o.base = some p) (z : A ⊕ J → completedAt o.base)
    (ht : ‖z (.inl t)‖ ^ (eA t : ℕ) < 1)
    (hc : exp (-(c * Real.log p.val)) * (1 - ‖z (.inl t)‖ ^ (eA t : ℕ))⁻¹ ≤ exp (-R) / 2)
    (hr : ∀ i, ‖z (.inl (r i))‖ ^ (eA (r i) : ℕ) ≤ exp (-R) / 2)
    (hδ : ∀ i, ‖z (.inr (δ i))‖ ^ (e (δ i) : ℕ) ≤ exp (-R)) :
    Within o z (Axes.arc U w c P y E eA e t r n slot δ hE hd) R := by
  rintro (i | i)
  · obtain ⟨ha, hn⟩ := corrected_norm o.cHom z (Sum.elim eA e) (.inl t) (.inl (r i)) n _
      (Real.exp_pos _).le (increment_bound U w c P y hL o ho (slot i)) ht
    exact ⟨ha, hn.trans ((add_le_add hc (hr i)).trans (add_halves _).le)⟩
  · obtain ⟨ha, hn⟩ := power_norm o.cHom z (Sum.elim eA e) (.inr (δ i))
    exact ⟨ha, hn.le.trans (hδ i)⟩

end Arc

variable {S : Bottom} {W : Coords S} {C D : ℝ}

/-- Convergence of the ordinary chart calculation, with an estimate
for its use as an argument of a marking. -/
theorem Within.increment (hw : Within o z u (chartDepth I C D)) (hD : 0 ≤ D)
    (f : Axes.Increments W I)
    (hf : ∀ j ∈ Axes.moved W, ∀ i ∈ (f.val j).support,
      o.abv ((f.val j).coeff i) ≤ exp (C * ∑ k, (i k : ℝ)))
    {j : W.Var} (hj : j ∈ Axes.moved W) :
    RunConv u.subst o.cHom z (f.val j) ∧ termNorm o.cHom z ((u.plug f).U j) ≤ exp (-D) := by
  refine runConv_centred (C := C) hD (f.nonneg j hj) (f.zero j hj) (fun i hi => ?_)
    (fun i _ => (hw i).1) (fun i => ?_)
  · rw [Emb.norm_cHom]
    exact hf j hj i hi
  · rw [majPt, ite_eq_left (show i ∈ u.subst.moved from Finset.mem_univ i)]
    exact (hw i).2

/-- Convergence of a marking, including the majorant required before
any phases are applied to the common variables. -/
theorem Within.marking (hw : Within o z u (chartDepth I C D)) (hD : 0 ≤ D)
    (f : Axes.Increments W I)
    (hf : ∀ j ∈ Axes.moved W, ∀ i ∈ (f.val j).support,
      o.abv ((f.val j).coeff i) ≤ exp (C * ∑ k, (i k : ℝ)))
    {e : W.Var → ℕ+} {h r : W.Var → ℝ} {m : W.Var → ℤ} {b : ℝ}
    (hm : ∀ j ∈ Axes.moved W, m j ≤ 0 ∧ exp (-D) ≤ rad e r j)
    (hk : ∀ j ∉ Axes.moved W, ‖z ((u.plug f).ι j)‖ ≤ rad e r j ∧
      (0 < m j → ‖z ((u.plug f).ι j)‖ = rad e r j))
    {g : Puiseux W.Var qbar} (hb : Bill e o.base o.cHom h m b g)
    (hg : g ∈ (u.plug f).Rooted) (hlt : ∀ j, h j < r j) :
    RunConv (u.plug f) o.cHom z g ∧
      termNorm o.cHom z ((u.plug f).run g) ≤ exp (b + depth e r m + geo e (r-h)) := by
  refine runConv_chart (C := C) u.subst (u.plug f) f.val hD f.nonneg f.zero
    (fun j hj i hi => ?_) (fun i _ => (hw i).1) (fun i => ?_)
    (fun j _ => u.plug_U f j) hm hk hb hg hlt
  · rw [Emb.norm_cHom]
    exact hf j hj i hi
  · rw [majPt, ite_eq_left (show i ∈ u.subst.moved from Finset.mem_univ i)]
    exact (hw i).2

end SectionConjecture.LogBound.LocalSplitting
