import SectionConjecture.LogBound.JointPlan.Centres.SpreadFrames
import SectionConjecture.LogBound.TorusLevels.FramedPackets

/-!
# Issue the fixed geometric covers without shrinking at each level

Only the degree of a cover is needed to issue the packets. Compute
that degree on the generic fibre, then number the sections on the two
actual fibres of the original spread. No map from the fraction field
to either special fibre is used.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.SpreadFrames

open OAI.NumberTheory.Transcendence PeriodBounds TorusLevels.PreparedPlan OperandLetters
open scoped TensorProduct

attribute [local instance] finite ring algebra finiteModule nonzero etale

variable {U : Type} [CommRing U] [IsDomain U] {h d : ℕ} {A : Type} [Fintype A]
    (B : SpreadFrames U h d A)

/-- A free presentation for computing the issue table only. -/
def generic : FramesAt (FractionRing U) h d A where
  J := B.J
  F ν a j := FractionRing U ⊗[U] B.F ν a j
  nonzero ν a j := by
    apply (Module.finrank_pos_iff_of_free (FractionRing U) _).mp
    rw [ReturnBounds.finrank_finite_flat]
    exact Module.finrank_pos
  five := B.five

/-- The numbers in the original, unsampled table are preserved. -/
theorem generic_table (lifts : ℕ+) :
    B.generic.table lifts = B.table lifts := by
  apply congrArg (FibreTable.mk B.five lifts)
  funext ν a
  apply Subtype.ext
  change (∏ j : B.J ν a, Module.finrank (FractionRing U) (FractionRing U ⊗[U] B.F ν a j)) =
    ∏ j : B.J ν a, Module.finrank U (B.F ν a j)
  exact Finset.prod_congr rfl fun j _ =>
    ReturnBounds.finrank_finite_flat U (FractionRing U) (B.F ν a j)

end SectionConjecture.LogBound.JointPlan.Centres.SpreadFrames

namespace SectionConjecture.LogBound.TorusLevels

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
local instance spreadTableLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance spreadTableDigit : Digit := ⟨2, Nat.prime_two⟩
local instance spreadTableArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PreparedPlan.Framed

open JointPlan.Centres JointPlan.Centres.LiftPairing LevelMarkings
open scoped TensorProduct

attribute [local instance] fibreFintype fibreNonempty
  SpreadFrames.finite SpreadFrames.ring SpreadFrames.algebra
  SpreadFrames.finiteModule SpreadFrames.nonzero SpreadFrames.etale

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime}
  {a : PreparedPlan r E B t w₁ z₀} {hi : a.plan.threshold ≤ i}
  {P : Packet r E D B U.W t i w₁.w.q}
  {U₁ S₁ E₁ K₁ L₁ : Type} [CommRing U₁] [IsDomain U₁]
  [CommRing S₁] [CommRing E₁] [Algebra S₁ E₁] [Nontrivial E₁] [Algebra U₁ E₁]
  [Module.Free S₁ E₁] [Module.Finite S₁ E₁] [Algebra.Etale S₁ E₁]
  [Field K₁] [IsAlgClosed K₁] [Field L₁] [IsAlgClosed L₁]
  (p₁ : LiftPairing (S := S₁) E₁ K₁) (r₁ : ℕ)
  (e : a.Framed (FractionRing U₁) ⟨Module.finrank S₁ E₁, degree_pos (p₁.common r₁)⟩ i hi P d Y)
  (b₁ : SpreadFrames U₁ (2 * f.π.a) d a.plan.Active) (hb : e.frame = b₁.generic)
  (ν : Request (2 * f.π.a) d) (alt : a.plan.Active)

include hb

omit [Algebra U₁ E₁] [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Recover the cardinal from the issued packet. -/
theorem spread_count {n : ℕ+}
    (hn : (n : ℕ) = (e.issue.terms.marks 0 ν alt : ℕ) / Fintype.card (p₁.Γ r₁)) :
    n = b₁.count p₁ e.delay e.scale r₁ ν alt := by
  apply Subtype.ext
  let l : ℕ+ := ⟨Module.finrank S₁ E₁, degree_pos (p₁.common r₁)⟩
  change (n : ℕ) = (((e.frame.table l).terms e.delay e.scale).marks 0 ν alt : ℕ) /
    Fintype.card (p₁.Γ r₁) at hn
  rw [hb, SpreadFrames.generic_table, Sol.card] at hn
  exact hn

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- The same two tuples of sections of the original covers serve
at every place. No success hypothesis appears in this assertion. -/
theorem spread_frames {n : ℕ+}
    (hn : (n : ℕ) = (e.issue.terms.marks 0 ν alt : ℕ) / Fintype.card (p₁.Γ r₁))
    (slot : p₁.Γ r₁ × Fin n) :
    let u := slot.1.toRingHom
    let w := (p₁.pair r₁ slot.1).toRingHom
    let j := finCongr (congrArg Subtype.val (spread_count p₁ r₁ e b₁ hb ν alt hn)) slot.2
    ∃ (b : Frames (b₁.F ν alt) (u.comp (algebraMap U₁ E₁)))
      (c : Frames (b₁.F ν alt) (w.comp (algebraMap U₁ E₁))),
      ∀ (v : K₁ →+* L₁) (l : b₁.J ν alt) (z : b₁.F ν alt l),
        b₁.send p₁ e.delay e.scale r₁ ν alt u v j l (1 ⊗ₜ[U₁] z) = v (b l z) ∧
        b₁.send p₁ e.delay e.scale r₁ ν alt w v j l (1 ⊗ₜ[U₁] z) = v (c l z) :=
  b₁.paired p₁ e.delay e.scale r₁ ν alt slot.1 _

end PreparedPlan.Framed
end SectionConjecture.LogBound.TorusLevels
