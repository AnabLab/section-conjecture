import SectionConjecture.LogBound.RowAssembly.Cloud
import SectionConjecture.LogBound.JointPlan.Retained

/-!
# Fixed prescriptions and eventual levels

Section 23.8. The working neighbourhoods and counts belong
to the finite list. At each eligible scale use a single packet
and a single parameter family for that whole list.
-/

namespace SectionConjecture.LogBound.RowAssembly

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

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling Construction
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection

/-- A fixed list size with its two open requirements. The
local requirement is imposed before choosing the closed point.
The complex box is fixed before choosing the division level. -/
structure Prescription (D : s.Ring c) where
  W : Set (D.S → ℂ_[p])
  near : W ∈ 𝓝 (D.localPoint : D.S → ℂ_[p])
  U : Set ((model f.π.A).pt (base f.π.F ℂ))
  w : Box f.π.A (2 * f.π.a) U
  count : ℕ
  C : ℝ
  nonneg : 0 ≤ C

/-- At each fixed list depth, all late scales admit an
appropriate point. The field and the increase in the Kummer
exponent are the same at every depth. -/
def Ready (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t : ℕ) (D : s.Ring c) :=
  ∀ W ∈ 𝓝 (D.localPoint : D.S → ℂ_[p]), ∀ q : ℕ,
    ∀ᶠ i in atTop, Nonempty (Packet r E D B W t i q)

/-- The original tests and reports at this closed point.
Their definition does not use an exponent loss. -/
structure Level (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t d : ℕ) (R : Roof qbar Set.univ)
    (F : Prescription D) (i : ℕ) where
  pkt : Packet r E D B F.W t i F.w.q
  params : Parameters
  cloud : Cloud F.w pkt d params R F.count
  reports : cloud.Catalogue

variable {F : Prescription D}

/-- One actual choice of packet at every late scale. This
uses no hypothesis on the availability of any cloud estimates. -/
def admissible (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t : ℕ) (F : Prescription D) (i : ℕ) :=
  Nonempty (Packet r E D B F.W t i F.w.q)

omit [NumberField f.π.F] in
/-- An arbitrary fixed prescription gives only an eventual
restriction. There is no common cutoff over all depths. -/
theorem Ready.late (h : Ready r E B t D) (F : Prescription D) :
    ∀ᶠ i in atTop, admissible r E B t F i :=
  h F.W F.near F.w.q

/-- A level gives the joint stage used by the sampling argument. -/
def Level.stage (e : Level r E B t d R F i) :
    Stage (2 * f.π.a) F.count F.w.q :=
  e.cloud.batch.stage

/-- The catalogue is the image of the actual finite list
with the pointwise checks, with no extension by new probes. -/
def Level.book (e : Level r E B t d R F i) : Catalogue e.stage.setup :=
  e.reports.book

/-- For each list, one choice of data wherever the scale is
declared admissible. This may include additional growth
conditions or divisibility requirements on the scale. -/
structure Lists (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (D : s.Ring c) (B : Disk l.T ℂ_[p]) (t d : ℕ) (R : Roof qbar Set.univ) where
  F : ℕ → Prescription D
  allowed : ℕ → ℕ → Prop
  late : ∀ m, ∀ᶠ i in atTop, allowed i m
  level : ∀ i m, allowed i m → Level r E B t d R (F m) i

end
end SectionConjecture.LogBound.RowAssembly
