import SectionConjecture.LogBound.MarkedCatalogue.ReceiverBounds

/-!
# The shared internal cutoff of a successful H entry

Trmean 239–253 and trchoice 407–425. Use the fifth comparison,
including the original request, the receiver embedding and its label.
The cutoff is on the entire block and supplies both the moving and
the seed bounds.
-/

set_option autoImplicit false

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

variable {N h : ℕ} (a : Cloud w P d v R N) (T : Series w P d v R pool D₀)


variable {a T} {F m₀ : ℝ}
    {z : v.Point p P.Label (Request (2 * f.π.a) d) n}

namespace Prescribed

variable (ρ : Prescribed w P d v R D₀)
    (e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d) (hn : ρ.start j ≤ n)

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

set_option maxHeartbeats 400000 in
/-- At each successful observation use the assigned internal window.
No choice of a second evaluation or a second packet is required. -/
theorem internal_safe_at_H (he : e.test = .H)
    (hz : Success a (ρ.series pool) j (n := n) z) :
    let x := ρ.five n j hn e he
    let rows := x.internal z.1.1.2.1
    RowMean.safe (FullRows.blockBudget rows.s rows.t rows.R)
      (units (P.two w) n j) rows.S (v.weight x.u) (JointSampling.prime p)
      ((z.1.1.2.2.2 e.ν).comp rows.ι) := by
  let y : (ρ.series pool n j).J := ⟨e, hn, he⟩
  let t := ((ρ.series pool n j).arc y).internal
  obtain ⟨k₀, eq⟩ := (ρ.series pool n j).has_arc y 4
  have paid : (t.localRow R).cost z < 1 := by
    have h := hz.2.2 (Fin.natAdd N k₀)
    have hp : (augmented a (ρ.series pool)).rows n j (Fin.natAdd N k₀) =
        (ρ.series pool n j).rows k₀ :=
      right a (fun n j => (ρ.series pool n j).rows) n j k₀
    rw [hp, eq] at h
    exact h
  have hcost : (t.receiver z.1.1.2.1).test R (P.atReceiver w d v z t.ν) < 1 :=
    lt_of_eq_of_lt (P.local_cost w d v R t.forms pool t.u t.ν t.receiver z).symm paid
  have hsafe := (RowMean.passes.mp hcost).1
  exact hsafe

end Prescribed
end
end SectionConjecture.LogBound.MarkedCatalogue
