import SectionConjecture.LogBound.TorusLevels.WindowPrograms
import SectionConjecture.LogBound.MarkedCatalogue.BlockCopies
import SectionConjecture.LogBound.RecoveredTables.FixedLengths

/-!
# Original signed observations in the prescribed table

Proof-PrescribedRows §§7–9. Compare at the original cloud sample.
The physical program before repetition need not itself be in the table.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability


variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance uncopiedLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace WindowPrograms

attribute [local instance] finite

variable {g P} (a : g.WindowPrograms P d Y)

open Volume

variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

variable {n : ℕ} (hn : a.start j ≤ n)
  (e : Presc (a.alts j) (g.mesh P j).mesh.Q (2 * f.π.a) d)
  (z : (g.params i P).Point p P.Label (Request (2 * f.π.a) d) n)

/-- Read the original program with the sample and units of the
issued calculation, before making any copies. -/
def original (pool : Fountain p) : Signed.Block (a.len n j e.ν e.alt) :=
  let R := (units (P.two w.w) n j).R
  let h := (a.three j).trans hn
  if he : e.test = .H then
    let x := a.five n j hn e he
    (x.five d pool e.ν h).see z (fun _ => rfl) (fun _ => rfl) x.loss_len R R
  else
    let x := a.four n j hn e he
    (x.four d pool e.ν h).see Y z (h := a.len n j e.ν e.alt) (fun _ => rfl) (fun _ => rfl) R R

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Recover the physical calculation in an arbitrary issued reading.
This also identifies the internal observation and both target means. -/
theorem table_block (hr : a.rows.LossReads pool cloud)
    (hz : Success cloud (a.rows.series pool) j (n := n) z) :
    ((a.rows.table pool cloud hr).data j n ⟨e, hn⟩).see z hz =
      (WindowCopies.common (a.positive n j hn e.ν) e.alt).block (a.original hn e z pool) := by
  let R := (units (P.two w.w) n j).R
  let h := (a.three j).trans hn
  let c := WindowCopies.common (a.positive n j hn e.ν) e.alt
  by_cases he : e.test = .H
  · rw [a.rows.table_data_of_eq hr ⟨e, hn⟩ he]
    simp only [original, dite_eq_left he]
    exact (a.five n j hn e he).block_pad pool e.ν h z R R c
  · rw [a.rows.table_data_of_ne hr ⟨e, hn⟩ he]
    simp only [original, dite_eq_right he]
    exact (a.four n j hn e he).block_pad (R := Y) pool e.ν h z R R c

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
