import SectionConjecture.LogBound.OperandCosts.IdleCover

/-!
# The constant cover for two distinct lists of unused H banks

The two lists retain their own issued axes, including the time and error
axes of the first operand. They have identical ordered instructions on
the same number of rows. All gates act by the identity.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows

open CostedLists Volume

namespace SignedSamples
variable {w P v R} {h : ℕ} {q : ℝ}
  (lead : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim))

open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot
open InternalSheets Scored Trace OperandSheets

attribute [local instance] TraceRows.Slots.outer_prob
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {I J : Type} (u v₀ : Term (FullRows.Atom I J)) (c₁ c₂ : ℝ)
    {ι : Type} [Fintype ι] (D₀ : Divisors f.π.A f.π.a ι)

attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

set_option maxHeartbeats 400000 in
omit [NumberField f.π.F] in
/-- Identical scores and fills on the constant row suffice for both
lists, even when their slots and coefficient fields differ. -/
theorem covered_idle_pair
    {cut strike : ℝ} (gates other : P.Label → GateBlock (P.two w) n j h
      (v.ordinary + v.privateDim) cut)
    (allow W₀ : ℝ) (hx : |strike| ≤ cut)
    (slots : Slots v f.π.a) (hU : U₀ ⊆ TraceRows.good D₀.M)
    {K L M N A : ℝ} (hr : (D₀.sections w.c).region.ContainsBoth K L)
    {m₀ : ℕ} (hm : u.size + v₀.size ≤ m₀) (hn : (m₀ : ℝ) + 2 ≤ N)
    (hA : ∀ a, (gates a).N ≤ A)
    (hcost : let b := rowControl N (rowRate m₀ A)
             3 * b + b ^ 3 ≤ M)
    (he : ∀ a l, (gates a).rows l = (Idle.sheet u v₀ c₁ c₂ (gates a).L (gates a).K).data)
    (ho : ∀ a l, (other a).rows l = (Idle.sheet u v₀ c₁ c₂ (other a).L (other a).K).data) :
    let rows := fun a => (gates a).marked allow W₀ hx
    Covered (R := R) (w := w) rows (fun a => (other a).marked allow W₀ hx)
      slots (D₀.sections w.c).region K L M := by
  intro rows
  let region := (D₀.sections w.c).region
  let d := units (P.two w) n j
  let F := Cover.constant h region L (Idle.window u v₀ c₁ c₂ d.lam (d.R * strike))
  let wind : Winding f.π.a := ⟨fun _ => 1, fun _ => 1⟩
  -- The score bound at one row of the first list controls the one common window.
  let a₀ : P.Label := Classical.arbitrary _
  have hA₀ : 0 ≤ A := zero_le_one.trans ((gates a₀).one.trans (hA a₀))
  have hb : Bounds (Idle.window u v₀ c₁ c₂ d.lam (d.R * strike)) 1 1 (A * d.R / d.lam) := by
    have hm₀ := (gates a₀).bound ⟨0, (gates a₀).pos⟩
    rw [he a₀] at hm₀
    have hw := Idle.bounds u v₀ c₁ c₂ hm₀ hx
    have hle := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hA a₀) d.R_pos.le) d.lam_pos.le
    exact { hw with scores := fun z => (hw.scores z).trans hle }
  have hN : 2 ≤ N := (le_add_of_nonneg_left (Nat.cast_nonneg m₀)).trans hn
  obtain ⟨ht, hX⟩ := Idle.heat_size (P.two w) n j hN
  have h₁ : 1 ≤ Real.exp (A * d.R / d.lam) :=
    Real.one_le_exp (div_nonneg (mul_nonneg hA₀ d.R_pos.le) d.lam_pos.le)
  refine Filter.Eventually.of_forall fun o₀ _ a ha => ?_
  obtain ⟨lift, hlift⟩ := exists_common_lifts w P D₀ hU a
  obtain ⟨hf, hs, hp, _⟩ := fit_of_heated region zero_lt_one zero_lt_one
    u v₀ (d.R * strike) (Cover.outerPrice (P.two w) j slots o₀) rfl ht hX (by simpa using hN)
    hm hn hA₀ zero_le_one zero_le_one h₁ h₁ le_rfl
  refine fibre_of_gates rows (fun a => (other a).marked allow W₀ hx) slots o₀ F rfl hr a ha
    lift wind (.of_forall fun z hz => ?_) _ _ 1 1 _ hf (fun _ _ _ _ => hb) hs hp hcost
  -- Each list supplies its own row equality on its own constant sheet.
  refine ⟨(hlift z.1 hz).1, ⟨region.nonempty.choose, region.nonempty.choose_spec, ?_⟩, ?_⟩
  · exact Idle.assigned u v₀ c₁ c₂ region L _ (he z.1) _ _
  · exact Idle.assigned u v₀ c₁ c₂ region L _ (ho z.1) _ _

end SignedSamples
end
end SectionConjecture.LogBound
