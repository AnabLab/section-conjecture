import SectionConjecture.LogBound.MarkedCatalogue.Prescribed
import SectionConjecture.LogBound.SignedSamples.Internal

/-!
# Bounded internal receiver values on successful prescribed readings

Trmean 239–253 and trchoice 407–425. The charged slot is the third
comparison for an ordinary test and the fifth for H. In particular,
the H bound uses the internal rows in their original enumeration.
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

variable (ρ : Prescribed w P d v R D₀) (hr : ρ.LossReads pool a)
    (e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d) (hn : ρ.start j ≤ n)

private theorem safe_row (hz : Success a T j (n := n) z) (k : Fin D₀) :
    ((T n j).rows k).cost z < 1 := by
  have h := hz.2.2 (Fin.natAdd N k)
  have eq : (augmented a T).rows n j (Fin.natAdd N k) = (T n j).rows k :=
    right a (fun n j => (T n j).rows) n j k
  rwa [eq] at h

set_option maxHeartbeats 400000 in
/-- The bound depends only on the signal, the common format and the
finite temperature list, so it survives selection of a row. -/
theorem receiver_bound
    (hz : Success a (ρ.series pool) j (n := n) z)
    (hc : ∀ he, ((ρ.four n j hn e he).rows z.1.1.2.1).N ≤ F)
    (ha : ∀ he, ((ρ.five n j hn e he).internal z.1.1.2.1).N ≤ F)
    (hw : ∀ t, v.weight t ≤ m₀)
    (l : Fin (ρ.len n j e.ν)) :
    |(((ρ.table pool a hr).data j n ⟨e, hn⟩).see z hz).receiver.minus l| ≤
      |PeriodBounds.signal (r.round.k i) j| * (m₀ + 4 * F ^ 3 * (Real.log F + 1)) := by
  have hp := (units (P.two w) n j).R_pos.ne'
  by_cases he : e.test = .H
  · let y : (ρ.series pool n j).J := ⟨e, hn, he⟩
    let t := ((ρ.series pool n j).arc y).internal
    obtain ⟨k₀, eq⟩ := (ρ.series pool n j).has_arc y 4
    have paid : (t.localRow R).cost z < 1 := by
      have h := safe_row hz k₀
      rw [eq] at h
      exact h
    rw [ρ.table_data_of_eq hr ⟨e, hn⟩ he]
    exact t.abs_receiver_le R z
      (t.reads_see R z (h := ρ.len n j e.ν) (fun _ => rfl) hp hp) paid hp
      (ha he) (hw _) l
  · let x : (ρ.series pool n j).I := ⟨e, hn, he⟩
    let t := ((ρ.series pool n j).common x).minus
    obtain ⟨k₀, eq⟩ := (ρ.series pool n j).has_common x 2
    have paid : (t.localRow R).cost z < 1 := by
      have h := safe_row hz k₀
      rw [eq] at h
      exact h
    rw [ρ.table_data_of_ne hr ⟨e, hn⟩ he]
    exact t.abs_receiver_le R z
      (t.reads_see R z (h := ρ.len n j e.ν) (fun _ => rfl) hp hp) paid hp
      (hc he) (hw _) l

end Prescribed
end
end SectionConjecture.LogBound.MarkedCatalogue
