import SectionConjecture.LogBound.TraceCharts.RetainedDepth
import SectionConjecture.LogBound.TraceCharts.TransportReading
import SectionConjecture.LogBound.MovingGates.LeastSlope

/-!
# The actual corrected argument and the common radii

Proof-InternalSpecialization §1, trperiod 982–1013. The time and errors
already lie in the completion. On the shared axes keep the common tuple,
with all of its phases, and use its exact rounded depths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts MovingGates Specialize
open Radial Ground
open Real (exp)
open scoped Classical

variable {I J A : Type} [Fintype J] [Fintype A]
  {E : IntermediateField ℚ qbar} {d : Axes J} {u : Axes.Inputs d E I}
  {p : Nat.Primes} {R₀ : ℝ}

omit [Fintype J] in
/-- The powered ordinary argument is priced at its full depth, independent
of the order chosen on that axis. -/
theorem powered_at_depth {K : Type} [NormedField K] {e : J → ℕ+} {r : J → ℝ} {z : J → K}
    (hz : ∀ j, ‖z j‖ = rad e r j) (j : J) (hj : R₀ ≤ r j) :
    ‖z j‖ ^ (e j : ℕ) ≤ exp (-R₀) := by
  rw [hz j, rad, ← Real.exp_nat_mul, mul_neg,
    mul_div_cancel₀ _ (by exact_mod_cast (e j).pos.ne')]
  exact Real.exp_le_exp.mpr (neg_le_neg hj)

/-- The formal and analytic arguments are transported at the same place.
Only the power-series coefficients are conjugated. -/
theorem Within.at_packet {v : Option Nat.Primes} {z : J → completedAt v} {ω₀ ω : qbar →+* completedAt v}
    (g : qbar →+* qbar) (hω : ω₀ = ω.comp g)
    (h : Within (Emb.ofCompleted v ω₀) z u R₀) :
    Within (Emb.ofCompleted v ω) z (u.transport g) R₀ := by
  subst ω₀
  intro i
  have hi := h i
  rw [Emb.cHom_ofCompleted] at hi ⊢
  change Absolute ω z (up g (u.val i)) ∧ termNorm ω z (up g (u.val i)) ≤ _
  exact ⟨(absolute_up g ω z _).mpr hi.1, hi.2⟩

theorem Within.lower {o : Emb qbar} {z : J → completedAt o.base} {r : ℝ}
    (h : Within o z u R₀) (hr : r ≤ R₀) : Within o z u r :=
  fun i => ⟨(h i).1, (h i).2.trans (Real.exp_le_exp.mpr (neg_le_neg hr))⟩

section Arc

variable {F V D X : Type} [Field F] {φ : F →+* qbar} {v : Emb qbar} {b : ℕ}
  (U : Rule φ v p b) [Fintype D] {a : ℕ} {H L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Ground.Chart φ V D a H L) (y : D → Small φ v U.t b)

set_option maxHeartbeats 400000 in
/-- Put the actual roots in the left summand and the full internal receiver
tuple in the right summand. Zero errors are allowed. -/
theorem Receiver.Corrected.packet_within (hE : ∀ x, φ x ∈ E)
    (eA : A → ℕ+) (e : J → ℕ+) (t : A) (err : X → A) (n : ℕ) (slot : X → V)
    (δ : I → J) (hd : ∀ i, δ i ∈ d.free) (hL : 0 ≤ L)
    (g : qbar →+* qbar) {ω₀ ω : qbar →+* completedAt (some p)} (hω : ω₀ = ω.comp g)
    {κ ε : ℝ} {θ : completedAt (some p)} {x : X → completedAt (some p)}
    {a₀ : A → completedAt (some p)}
    (h : Receiver.Corrected p c n R₀ κ ε (ω₀.comp φ)
      (U.arc w c P y ∘ slot) t err eA θ x a₀)
    {z : J → completedAt (some p)} {r : J → ℝ} (hz : ∀ j, ‖z j‖ = rad e r j)
    (hδ : ∀ i, R₀ ≤ r (δ i)) :
    Within (Emb.ofCompleted (some p) ω) (Sum.elim a₀ z)
      ((Axes.arc U w c P y E eA e t err n slot δ hE hd).transport g) R₀ := by
  refine Within.at_packet (v := some p) (z := Sum.elim a₀ z) (R₀ := R₀)
     (u := Axes.arc U w c P y E eA e t err n slot δ hE hd) g hω ?_
  exact arc_within (o := Emb.ofCompleted (some p) ω₀) (d := d) (R := R₀)
    U w c P y hE eA e t err n slot δ hd hL rfl
    (Sum.elim a₀ z) h.small h.scale h.bound (fun i => powered_at_depth hz _ (hδ i))

end Arc

section Marks

variable {S : Bottom} {W : Coords S} [Fintype I]
  {M : MarkedChart S} {w : Ink W.Var} {Y : Type}
  {R : Route S Y} {γ : R.Markings M W}

/-- Every arc walk at the receiver. Only the shared arguments have exact
radii. The extra axes are already controlled by the corrected-tuple test. -/
theorem arc_on_receiver {ω : qbar →+* completedAt (some p)} {z : J → completedAt (some p)}
    {a₀ : A → completedAt (some p)}
    {e : J → ℕ+} {r : J → ℝ} {C D : ℝ} {U : Axes.Inputs (d.right A) E I}
    (hσ : e d.sigma = 1) (hκ : e d.cusp = M.e)
    (hz : ∀ j, ‖z j‖ = rad e r j)
    (hs : R₀ ≤ r d.sigma) (ht : R₀ ≤ r d.cusp)
    (hw : Within (Emb.ofCompleted (some p) ω) (Sum.elim a₀ z) U R₀)
    (hchart : chartDepth I C D ≤ R₀)
    (hD : w.s (Emb.ofCompleted (some p) ω) < D)
    (f : Axes.Increments W I)
    (hf : C ∈ f.costs (Emb.ofCompleted (some p) ω)) (hγ : Lit w R γ) :
    ∀ i y, RunConv (U.plug f) ω (Sum.elim a₀ z) ((γ i).1 y) := by
  have hgeo : 0 ≤ geo (fun _ : I => 1) (fun _ => 1) := geo_nonneg _ (fun _ => one_pos)
  have hDR : D ≤ R₀ := by
    unfold chartDepth at hchart
    linarith [hf.1]
  have hR := hD.trans_le hDR
  have hu : ‖(Sum.elim a₀ z) (d.right A).sigma‖ = exp (-r d.sigma) := by
    change ‖z d.sigma‖ = _
    simp [hz d.sigma, rad, hσ]
  have hv : ‖(Sum.elim a₀ z) (d.right A).cusp‖ = exp (-(r d.cusp / (M.e.val : ℝ))) := by
    change ‖z d.cusp‖ = _
    rw [hz _, rad, hκ]
  have hc := (TraceCharts.marks_at_depth (hw.lower hchart) hD f hf.2
    ((w.hs _ (some 0)).trans_lt (hR.trans_le hs))
    ((w.hs _ none).trans_lt (hR.trans_le ht)) hu hv hγ).2
  rw [Emb.cHom_ofCompleted] at hc
  exact hc

end Marks
end SectionConjecture.LogBound.LocalSplitting
end
