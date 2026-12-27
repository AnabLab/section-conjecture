import SectionConjecture.LogBound.MarkedCatalogue.WindowCopies
import SectionConjecture.LogBound.ScoredTrace.Witness

/-!
# Repetition of the internal trace atlas

For the common length of Proof-PrescribedRows §§5 and 8 repeat the
sheets, including the overlap permutations and both endpoint readings
of Lemma 22.4. The marked embedding, tag and shift do not change.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScoredTrace

noncomputable section

open Filter Topology MeasureTheory Set
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open Scored Trace TraceRows

variable {g : ℕ} {r : Region g} {K L R M : ℝ} {N h : ℕ} (c : WindowCopies N h)

namespace Family

attribute [local instance] rows left right nx ni nj

/-- Repeat every sheet, transporting its continuation permutation
by leaving each copy number unchanged. -/
def pad (F : Family r L R M h) : Family r L R M N where
  X := F.X
  I := F.I
  J := F.J
  bank := F.bank
  T := {
    V := F.T.V
    nhds := F.T.nhds
    sub := F.T.sub
    F a i := F.T.F a (c.index i)
    perm a b x n ha hb := by
      obtain ⟨e, he⟩ := F.T.perm a b x n ha hb
      refine ⟨c.lift e, fun i => ?_⟩
      rw [c.index_lift]
      exact he _ }
  price := F.price
  radius := F.radius
  k := F.k
  E := F.E
  cost := F.cost
  ctrl x i := F.ctrl x (c.index i)

theorem Reads.pad {F : Family r L R M h} {x : Space g} {u : Fin h → ℝ}
    (hu : F.Reads x u) : (F.pad c).Reads x (u ∘ c.index) := by
  obtain ⟨a, e, ha, he⟩ := hu
  refine ⟨a, c.lift e, ha, fun i => ?_⟩
  change u (c.index i) = ((F.T.F a (c.index (c.lift e i))).P x).gen.vol F.price
  rw [c.index_lift]
  exact he _

end Family

open JointPlan

variable
  {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I]
  {p : I → UnitAddTorus (Fin (2 * g))}
  {d : Readings (I × UnitAddTorus (Fin g)) h}

/-- Both endpoint permutations lift, with the original sample point
and the same translation at the common endpoint. -/
def Aligned.pad (a : Aligned r K L R M p d) : Aligned r K L R M p (c.readings d) where
  F := a.F.pad c
  x := a.x
  w := a.w
  meets := by
    filter_upwards [a.meets] with z hz
    intro hw
    obtain ⟨hx, ⟨y, hy, ha⟩, hb⟩ := hz hw
    exact ⟨hx, ⟨y, hy, ha.pad c⟩, hb.pad c⟩

end
end SectionConjecture.LogBound.ScoredTrace

namespace SectionConjecture.LogBound.ScoredTrace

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

variable [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws

open PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows

attribute [local instance] Slots.outer_prob
variable {h : ℕ} {R₀ K L M : ℝ}
  (Y : Readings (Arch v n P.Label) h) (s₀ : Slots v f.π.a) (region : Region f.π.a)

variable {w P v R Y s₀ region} {N : ℕ}

/-- The same disjunction on each slice witnesses the repeated readings. -/
theorem Witness.pad (c : WindowCopies N h) (H : Witness w P v R Y s₀ region K L R₀ M) :
    Witness w P v R (c.readings Y) s₀ region K L R₀ M := by
  filter_upwards [H] with x hx
  rcases hx with h | ⟨a, ha, ⟨q⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, ha, ⟨q.pad c⟩⟩

end
end SectionConjecture.LogBound.ScoredTrace
