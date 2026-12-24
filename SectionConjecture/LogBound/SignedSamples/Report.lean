import SectionConjecture.LogBound.SignedSamples.Four
import SectionConjecture.LogBound.SignedSamples.Five
import SectionConjecture.LogBound.RowAssembly.Cloud

/-!
# A catalogue of signed observations from the listed tests

Section 23.8. Pay at the underlying point before the selection argument.
-/

namespace SectionConjecture.LogBound.SignedSamples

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
open Flags
variable {N h : ℕ} (rows : Fin N → Entry (P.draw w d v R n))
  (z : v.Point p P.Label (Request (2 * f.π.a) d) n) {W₀ A : ℝ}

variable [HasFullValueGroup] (pool : Fountain p)

open RowAssembly
variable (O : Cloud w P d v R N)

/-- A reading is taken from four or five listed comparisons on
the draw in question. Several readings can reuse the same
comparisons. The choice of positions can depend on the draw. -/
def Listed (j : ℕ) (a : LogBound.Test) (Rp Rc W₀ A : ℝ) (b : Signed.Block h) : Prop :=
  if a = .H then
    ∃ α σ, ∃ T : Five w P d v R pool n j α σ,
      (∀ q, ∃ i, rows i = T.tests q) ∧ T.Reads z Rp Rc W₀ A b
  else
    ∃ T : Four w P d v pool n j,
      (∀ q, ∃ i, rows i = T.tests R q) ∧ T.Reads R z Rp Rc W₀ A b

variable {w P d v R rows z pool O}

/-- All registered readings of this point respect the intended
signs and the same allowance. -/
theorem Listed.paid {a : LogBound.Test} {Rp Rc : ℝ} {b : Signed.Block h}
    (h : Listed w P d v R rows z pool j a Rp Rc W₀ A b) :
    Planning.Entries b Rp Rc a (Paid rows z W₀ A) := by
  unfold Listed at h
  split at h
  next ha =>
    obtain ⟨_, _, T, hs, hr⟩ := h
    rw [ha]
    exact T.paid rows z hs hr
  next ha =>
    obtain ⟨T, hs, hr⟩ := h
    exact T.paid R rows z ha hs hr

/-- Numerical data for an arithmetic report. At successful
points it suffices to check the individual list matches,
the geometric observations and the restoring factors. -/
structure Observation (O : Cloud w P d v R N) (pool : Fountain p) (n j h : ℕ) where
  a : LogBound.Test
  strike : ℝ
  Rp : ℝ
  Rc : ℝ
  weight : ℝ
  allowance : ℝ
  read : v.Point p P.Label (Request (2 * f.π.a) d) n → Signed.Block h
  listed : ∀ z, v.Good R n (P.Valid w d) z → z ∉ O.exception n j →
    (∀ i, (O.rows n j i).cost z < 1) →
    Listed w P d v R (O.rows n j) z pool j a Rp Rc weight allowance (read z)

/-- Enter these raw functions of the joint point in the
catalogue without replacing them by almost-everywhere copies. -/
def Observation.report (T : Observation O pool n j h) : Report O.batch j n h :=
  ⟨T.a, T.strike, T.Rp, T.Rc, T.weight, T.allowance, T.read,
    fun z hx hy hz => (T.listed z hx hy hz).paid⟩

/-- A whole catalogue of readings on these same rows. Only
the indexing of observations needs to be finite at each pair
of indices. The number of distinct prices is bounded by N. -/
def catalogue (O : Cloud w P d v R N) (pool : Fountain p) (I : ℕ → ℕ → Type)
    [∀ j n, Finite (I j n)] (len : ∀ j n, I j n → ℕ)
    (data : ∀ j n, ∀ a : I j n, Observation O pool n j (len j n a)) : O.Catalogue where
  I := I
  length := len
  report j n a := (data j n a).report

end
end SectionConjecture.LogBound.SignedSamples
