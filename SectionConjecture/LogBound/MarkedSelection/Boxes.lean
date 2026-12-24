import SectionConjecture.LogBound.CostedLists.Lists
import SectionConjecture.LogBound.MarkedLimits.Shrink

/-!
# Fixing the working boxes before the closed points

Proposition 12.1, §23.8 and the order of limits in Theorem 19.1.
-/

namespace SectionConjecture.LogBound.MarkedSelection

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

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowAssembly RowLaws VolumeComparison.PriceSelection
open PadicSchanuel.LocalWeights Construction


open CostedLists MarkedLimits

/-- The two open requirements for this list depth, imposed
before choosing any scale or specializing the marked field. -/
structure Opens (D : s.Ring c) where
  W : Set (D.S → ℂ_[p])
  near : W ∈ 𝓝 (D.localPoint : D.S → ℂ_[p])
  V : Set ((model f.π.A).pt (base f.π.F ℂ))
  zero : V ∈ 𝓝 0

/-- Complex working conditions at one depth. The smaller set
is used in defining the event, so that its probability is paid
for before selecting a successful replica. -/
structure Working (x : Opens D) where
  U : Set ((model f.π.A).pt (base f.π.F ℂ))
  inside : U ⊆ x.V
  atZero : U ∈ 𝓝 0
  w : Box f.π.A (2 * f.π.a) U

omit [NumberField f.π.F] in
/-- Shrink the complex neighborhoods independently of the
sizes of the local neighborhoods. No uniform volume is needed. -/
theorem shrinking (v : ℕ → Opens D) :
    ∃ y : ∀ m, Working (v m),
      ∀ S ∈ 𝓝 (0 : (model f.π.A).pt (base f.π.F ℂ)), ∀ᶠ m in atTop, (y m).U ⊆ S := by
  obtain ⟨U, hU, h₀, h, ⟨w⟩⟩ := shrink f.π.dim (fun m => (v m).V) (fun m => (v m).zero)
  exact ⟨fun m => ⟨U m, hU m, h₀ m, w m⟩, h⟩

/-- The size, price bound and list of coordinates to control
for the later geometric realization. All are chosen before the
scale. -/
structure Format (D : s.Ring c) where
  count : ℕ
  env : Envelope
  degree : (Module.finrank ℚ f.π.F : ℝ) ≤ env.F
  watch : Finset D.S

/-- The prescription of §23.8, with the constant from the
coefficient estimates and the actual smaller box. -/
def prescribe {x : Opens D} (y : Working x) (h : Format D) : Prescription D :=
  ⟨x.W, x.near, y.U, y.w, h.count, h.env.cost, h.env.cost_nonneg⟩

/-- One list at a fixed depth, before the scale is specified. -/
structure Frame (D : s.Ring c) where
  want : Opens D
  work : Working want
  format : Format D

/-- The preceding data give an actual prescription. -/
def Frame.plan (g : Frame D) : Prescription D :=
  prescribe g.work g.format

/-- The complex condition becomes arbitrarily small as the
list depth grows. -/
def Narrows (g : ℕ → Frame D) : Prop :=
  ∀ S ∈ 𝓝 (0 : (model f.π.A).pt (base f.π.F ℂ)), ∀ᶠ m in atTop, (g m).work.U ⊆ S

/-- One stage at this prescribed depth, with a packet already
in place. A report is indexed by the same product law and the
same cloud as the tests. -/
structure Content (g : Frame D) (d : ℕ) (R : Roof qbar Set.univ)
    (P : Packet r E D B g.want.W t i g.work.w.q) where
  v : Parameters
  cloud : Cloud g.work.w P d v R g.format.count
  report : cloud.Catalogue

variable {g : Frame D} {P : Packet r E D B g.want.W t i g.work.w.q}

/-- No resampling of the closed point when adding the cloud
and the reports. -/
def Content.level (z : Content g d R P) : Level r E B t d R g.plan i :=
  ⟨P, z.v, z.cloud, z.report⟩

end
end SectionConjecture.LogBound.MarkedSelection
