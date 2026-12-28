import SectionConjecture.LogBound.TorusLevels.IssuedOrders
import SectionConjecture.LogBound.TorusLevels.ReceiverMatching

/-!
# The original keys in the matched receiver menu

Trchoice 406–425, trsync 100–164, Proof-PrescribedRows §7. Pin the
alternative, strike and sign at every position on the common live set.
The same position remains in use on each stabilized cell, without an
injectivity assumption on prices or on the values of the two operands.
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
local instance strikeOrderLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance strikeOrderDigit : Digit := ⟨2, Nat.prime_two⟩
local instance strikeOrderArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open SignedSamples Volume RecoveredTables

namespace PricePlan.WindowPrograms

attribute [local instance] finite

variable {U : Opens D} {w : Working U} {g : PricePlan r E B t w}
  {P : Packet r E D B U.W t i w.w.q} {a : g.WindowPrograms P d Y}
variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}
  {s₀ : a.rows.Strikes j η} {hr : a.rows.LossReads pool cloud}
  {sel : ℕ → ℕ}
  {u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
    ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}

local notation "Req" => Request (2 * f.π.a) d

variable {ψ : a.rows.Alignment pool cloud} {alt : Request (2 * f.π.a) d → a.alts j}

/-- Agreement with the entire key, before choosing a cell. -/
def OriginalKeys (s₀ : a.rows.Strikes j η) (hr : a.rows.LossReads pool cloud)
    (ψ : a.rows.Alignment pool cloud) (hsel : StrictMono sel) (hok : ∀ᶠ l in u.cloud, u.ok j l j₀)
    (hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1))
    (hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
      ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn)
    (alt : Req → a.alts j) : Prop :=
  let m := s₀.matchedMenu hr ψ hsel hok hsq hf
  ∀ l (hl : l ∈ m.live) ν b dir (x : (s₀.mesh ν b).mesh.Q),
    (m.entry l hl ν b dir x).key.val =
      (⟨ν, b, alt ν, ⟨x.val, s₀.listed ν b x.property⟩, dir⟩ :
        Presc (a.alts j) (a.rows.Q j) (2 * f.π.a) d)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Receiver matching changes the observation but preserves the actual
prescription at every live index and in both directions. -/
theorem originalKeys (same : ∀ ν b, s₀.alt ν b = alt ν) :
    OriginalKeys (a := a) s₀ hr ψ hsel hok hsq hf alt := by
  intro l hl ν b dir x
  rw [← same ν b]
  rfl

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Stabilization transports the lengths and prices only. In particular
every key used by the two trials of a cell has the original alternative. -/
theorem OriginalKeys.cell (orig : OriginalKeys (a := a) s₀ hr ψ hsel hok hsq hf alt)
    (c : (s₀.matchedMenu hr ψ hsel hok hsq hf).Cell) {l : ℕ} (hl : l ∈ c.S)
    (ν : Req) (b : LogBound.Test) (dir : Bool) (x : (s₀.mesh ν b).mesh.Q) :
    (c.key ν b dir l hl ((s₀.matchedMenu hr ψ hsel hok hsq hf).ok l (c.live hl)) x).key.val =
      (⟨ν, b, alt ν, ⟨x.val, s₀.listed ν b x.property⟩, dir⟩ :
        Presc (a.alts j) (a.rows.Q j) (2 * f.π.a) d) :=
  orig l (c.live hl) ν b dir x

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- At every live position of the cell the two trials are evaluated
at exactly the two orders of one prescription. The permutation is
fixed on this draw independently of the mesh point. -/
theorem matched_at_keys
    (same : ∀ ν b, s₀.alt ν b = alt ν)
    (c : (s₀.matchedMenu hr ψ hsel hok hsq hf).Cell) {l : ℕ} (hl : l ∈ c.S)
    (ν : Req) (b : LogBound.Test) :
    let e := unmatchedCell (a := a) c
    let p := Prescribed.Strikes.alignment e hl ν b ψ
    ∀ x : (s₀.mesh ν b).mesh.Q,
      (∀ dir, (c.key ν b dir l hl ((s₀.matchedMenu hr ψ hsel hok hsq hf).ok l
        (c.live hl)) x).key.val =
          (⟨ν, b, alt ν, ⟨x.val, s₀.listed ν b x.property⟩, dir⟩ :
            Presc (a.alts j) (a.rows.Q j) (2 * f.π.a) d)) ∧
      (c.pair ν b).forward.block x l =
        (Prescribed.Strikes.observed e hl ν b true x).matchReceiver p ∧
      (c.pair ν b).reverse.block x l =
        (Prescribed.Strikes.observed e hl ν b false x).matchReceiver p := by
  intro e p x
  have orig : OriginalKeys (a := a) s₀ hr ψ hsel hok hsq hf alt := originalKeys same
  exact ⟨fun dir => orig.cell c hl ν b dir x, Prescribed.Strikes.aligned_blocks e hl ν b ψ x⟩

end PricePlan.WindowPrograms
end
end SectionConjecture.LogBound.TorusLevels
