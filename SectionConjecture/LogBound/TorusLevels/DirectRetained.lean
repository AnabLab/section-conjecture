import SectionConjecture.LogBound.TorusLevels.DirectCommon

/-!
# Retained ordinary banks read in the table design

Doubt 13, `K.packetsTask`, ordinary blocks (trmean 190–222). The actual ordinary bank of a
day is compiled from that day's entries (`ResetEntry.banks`) in its own design and length.
`Banks.recast` reads it in the design and length of the common table, idle if they differ.
When they agree, a bank that fits with the common margin and passes the ordinary test at the
offsets fixed at issue is retained (`DirectCommon.retained_recast`), and the issued ordinary
bank of `DirectCommon.ordinaryOf` on that day is the compiled bank itself, up to the
identification of the two types (`DirectCommon.ordinaryOf_heq`). This is the form in which
`Framed.scheduled_reset_sources` compares the issued bank with the scheduled reset.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open PriceRows MarkedCatalogue CostedLists SignedSamples
open Scales PriceBounds OperandSheets OperandCosts

namespace OperandSheets.Banks

variable {D D' : Design} {h h' o : ℕ}

/-- **A bank read in another design and length**: the bank itself when both agree, and the
idle bank otherwise. -/
def recast (A : Banks D h o) (D' : Design) (h' : ℕ) : Banks D' h' o :=
  haveI := Classical.propDecidable
  if e : D = D' ∧ h = h' then e.2 ▸ e.1 ▸ A else Banks.idle D' h' o

/-- Read in its own design and length, a bank is unchanged. -/
@[simp] theorem recast_self (A : Banks D h o) : A.recast D h = A := by
  simp [recast]

/-- Read in an equal design and length, a bank is the same bank up to the identification of
the two types. -/
theorem recast_heq (A : Banks D h o) (eD : D = D') (eh : h = h') :
    HEq (A.recast D' h') A := by
  subst eD eh
  rw [recast_self]

/-- The fitting conditions only depend on the value of the scale, not on the proof that it is
at least two. -/
theorem Fits.of_scale {k k' M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k} (hk' : 2 ≤ k')
    (e : k = k') {A : Banks D h o} (a : A.Fits hk b j M E) : A.Fits hk' b j M E := by
  subst e
  exact a

/-- Fitting passes to the same bank read in an equal design and length. -/
theorem Fits.of_heq {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k} {A : Banks D h o}
    {A' : Banks D' h' o} (eD : D = D') (eh : h = h') (e : HEq A A')
    (a : A.Fits hk b j M E) : A'.Fits hk b j M E := by
  subst eD eh
  obtain rfl := eq_of_heq e
  exact a

end OperandSheets.Banks
end SectionConjecture.LogBound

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
local instance directRetainedLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance directRetainedDigit : Digit := ⟨2, Nat.prime_two⟩
local instance directRetainedArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric



namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres OperandCosts
open PriceChange.RoleSlots

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)


variable {a} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}

namespace DirectCommon

variable (c : a.DirectCommon U₁ lifts i hi P d)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- **A compiled bank is retained** once its design and length are those of the table, it fits
with the common margin, and it passes the ordinary test at the offsets `C₁`, `C₂` fixed at
issue. -/
theorem retained_recast {n j : ℕ} (hn : c.counts.start j ≤ n) (ν : Request (2 * f.π.a) d)
    (y : a.plan.Active) (τ : LogBound.Test) {D' : Design} {h' : ℕ}
    (A : Banks D' h' ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim))
    (eD : D' = c.table.design n j ν y τ) (eh : h' = c.counts.len n j ν y) {C₁ C₂ : ℝ}
    (fits : A.Fits (P.two w₁.w) n j (a.plan.cutoff + Placements.fixedMargin (r.round.k i) c.η j /
      (units (P.two w₁.w) n j).R) a.plan.env)
    (common : Common A a.plan.env.F (commonHeight w₁.w P) y.1.exponent c.cost.growth C₁ C₂
      (OperandPairs.orders hn y)) :
    c.Retained hn ν y τ (A.recast _ _) C₁ C₂ := by
  subst eD eh
  rw [Banks.recast_self]
  exact ⟨fits, common⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- **Retained from an observed bank.** If the bank observed at the sample is the compiled
bank up to identification and fits with the common margin, and the compiled bank passes the
ordinary test at the offsets fixed at issue, then the compiled bank is retained. -/
theorem retained_of_observed {n j : ℕ} (hn : c.counts.start j ≤ n)
    (ν : Request (2 * f.π.a) d) (y : a.plan.Active) (τ : LogBound.Test) {D' D'' : Design}
    {h' h'' : ℕ}
    {A : Banks D' h' ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim)}
    {A' : Banks D'' h'' ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim)}
    (eD : D' = c.table.design n j ν y τ) (eh : h' = c.counts.len n j ν y)
    (eD' : D'' = D') (eh' : h'' = h') (observed : HEq A' A) {C₁ C₂ : ℝ}
    (fits : A'.Fits (P.two w₁.w) n j (a.plan.cutoff + Placements.fixedMargin (r.round.k i) c.η j /
      (units (P.two w₁.w) n j).R) a.plan.env)
    (common : Common A a.plan.env.F (commonHeight w₁.w P) y.1.exponent c.cost.growth C₁ C₂
      (OperandPairs.orders hn y)) :
    c.Retained hn ν y τ (A.recast _ _) C₁ C₂ :=
  c.retained_recast hn ν y τ A eD eh (fits.of_heq eD' eh' observed) common

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- **On a retained day the issued ordinary bank is the compiled bank**, up to the
identification of the two types. -/
theorem ordinaryOf_heq {actual offsets hoff} {n j : ℕ} (hn : c.counts.start j ≤ n)
    (ν : Request (2 * f.π.a) d) (y : a.plan.Active) (τ : LogBound.Test)
    (hτ : τ ≠ LogBound.Test.H) (ℓ : P.Label)
    (h : c.Retained hn ν y τ (actual n j ν y τ hτ ℓ) (offsets j ν y τ ℓ).1
      (offsets j ν y τ ℓ).2) {D' : Design} {h' o' : ℕ} {A : Banks D' h' o'}
    (hA : HEq (actual n j ν y τ hτ ℓ) A) :
    HEq ((c.ordinaryOf actual offsets hoff).main n j hn ν y τ hτ ℓ).1 A := by
  rw [c.ordinaryOf_main hn ν y τ hτ ℓ h]
  exact hA

end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
