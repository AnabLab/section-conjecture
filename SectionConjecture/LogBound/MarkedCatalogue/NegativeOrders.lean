import SectionConjecture.LogBound.MarkedCatalogue.Display

/-!
# The inverse receiver matching at the H comparison

Trmark 137–151 and 257–267, trchoice 406–421, Proof-BranchPrograms §5.
The matching is determined at the receiver embedding. Keep the
positive arc reading in its original order. At arc index `i` the
negative receiver entry must come from the common row matched to
`i` at that draw. The complex internal order need not change.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Signed.Block

noncomputable section

variable {h : ℕ} (b : Signed.Block h) (e : Equiv.Perm (Fin h))

/-- The permutation goes from the common indices to the arc
indices. Only the receiver uses its inverse. -/
def matchReceiver : Signed.Block h :=
  { b with receiver := { b.receiver with minus := b.receiver.minus ∘ e.symm } }

theorem matched (i : Fin h) :
    (b.matchReceiver e).receiver.minus (e i) = b.receiver.minus i :=
  congrArg b.receiver.minus (e.symm_apply_apply i)

theorem same (R : ℝ) :
    SignedSamples.Same R R (b.matchReceiver e).receiver.minus b.receiver.minus :=
  ⟨e.symm, fun _ => rfl⟩

end
end SectionConjecture.LogBound.Signed.Block

namespace SectionConjecture.LogBound.MarkedCatalogue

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
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags SignedSamples RowAssembly
variable [HasFullValueGroup] {pool : Fountain p} {D₀ : ℕ}

open Scales RowExtension

variable {w P d v R} {e : Envelope} {M : ℝ}

variable {N h : ℕ} {a : Cloud w P d v R N} {T : Series w P d v R pool D₀}

omit [NumberField f.π.F] in
/-- The signed H reading is still checked by the same charged
program. This uses the individual numbering of the two marginals
in `Match.Reads`, before the mean estimate. -/
theorem Reads.matchReceiver
    {z : v.Point p P.Label (Request (2 * f.π.a) d) n} {Rp Rc W A : ℝ}
    {b : Signed.Block h} (hr : Reads (T n j) z .H Rp Rc W A b)
    (e : Equiv.Perm (Fin h)) :
    Reads (T n j) z .H Rp Rc W A (b.matchReceiver e) := by
  simp only [Reads, ite_true] at hr ⊢
  obtain ⟨y, hp, hl, ⟨hf, hs, hc⟩, hw⟩ := hr
  exact ⟨y, hp, hl, ⟨hf, (b.same e Rp).trans hs, hc⟩, hw⟩

namespace Reading

variable (u : Reading a T n j h)

/-- A matching may depend on the sample and hence on the selected
receiver embedding. It is needed only for a successful H draw. -/
abbrev Matching :=
  u.test = .H → ∀ z, Success a T j (n := n) z → Equiv.Perm (Fin h)

def matched (e : u.Matching) : Reading a T n j h :=
  { u with
    see := fun z hz =>
      if hh : u.test = .H then (u.see z hz).matchReceiver (e hh z hz) else u.see z hz
    checked := by
      intro z hz
      have hc := u.checked z hz
      split
      · next hh =>
        rw [hh] at hc ⊢
        exact hc.matchReceiver _
      · exact hc }

theorem matched_arc (e : u.Matching) (hh : u.test = .H) {z} (hz : Success a T j (n := n) z) :
    (u.matched e).observation.report.probe.read z =
      (u.see z hz).matchReceiver (e hh z hz) := by
  rw [report_eq _ hz]
  exact dite_eq_left hh

theorem matched_common (e : u.Matching) (hh : u.test ≠ .H) {z} (hz : Success a T j (n := n) z) :
    (u.matched e).observation.report.probe.read z = u.see z hz := by
  rw [report_eq _ hz]
  exact dite_eq_right hh

end Reading

namespace Table

variable (u : Table a T)

abbrev Matching := ∀ j n, ∀ i : u.I j n, (u.data j n i).Matching

/-- Change the reading at the same key. The set of positions,
reported scales, lengths, prices and allowances are unchanged. -/
def matched (e : u.Matching) : Table a T :=
  { u with data := fun j n i => (u.data j n i).matched (e j n i) }

theorem matched_key (e : u.Matching) (i : u.I j n) :
    let x := u.data j n i
    let y := (u.matched e).data j n i
    y.test = x.test ∧ y.strike = x.strike ∧ y.Rp = x.Rp ∧ y.Rc = x.Rc ∧
      y.weight = x.weight ∧ y.allowance = x.allowance :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Table
end
end SectionConjecture.LogBound.MarkedCatalogue
