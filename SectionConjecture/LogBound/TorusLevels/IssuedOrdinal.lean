import SectionConjecture.LogBound.TorusLevels.IssuedSlots
import SectionConjecture.LogBound.JointPlan.Centres.SelectedOriginal

/-!
# The two nominated products at the issued ordinal

Trmark 7–31, 188–220 and trchoice 348–425. Read the format and both
geometric markings from the same retained packet. Keep the original
radius of the split products and the original order on every replica.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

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
local instance selectedOrdinalLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance selectedOrdinalDigit : Digit := ⟨2, Nat.prime_two⟩
local instance selectedOrdinalArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace GateSequence.Framed

open PriceSequence JointPlan.Centres JointPlan.Centres.LiftPairing LevelMarkings
open Groups MarkedWires MeasuredFlags Restriction
open ProbeProducts
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

attribute [local instance] fibreFintype fibreNonempty
  SpreadFrames.ring SpreadFrames.algebra StateSpace.CoreLaw.holds
  MarkedWires.Family.first MarkedWires.Family.second

variable {U₁ S₁ E₁ K₁ : Type} [CommRing U₁] [IsDomain U₁]
  [CommRing S₁] [CommRing E₁] [Algebra S₁ E₁] [Nontrivial E₁] [Algebra U₁ E₁]
  [Module.Free S₁ E₁] [Module.Finite S₁ E₁] [Algebra.Etale S₁ E₁]
  [Field K₁] [IsAlgClosed K₁] [CharZero K₁] [Algebra.IsAlgebraic ℚ K₁]
  (P : LiftPairing (S := S₁) E₁ K₁)
  {ha : r.Affine} {z₀ : Regime}
  (b₀ : Framed r E B t d Y H w z₀ (FractionRing U₁)
    ⟨Module.finrank S₁ E₁, degree_pos (P.common 0)⟩)
  (φ : b₀.issue.PhysicalMatching L hv place pair he)

variable (q : Selected (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)).data)
  {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)).modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  (book : ∀ i, (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)).Receipt q u₀ i (M i))
  (mode : ℕ → ℕ)
  (refineAtIndex : ∀ i, Request (2 * f.π.a) d →
    Fin ((b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)).plans (u₀.depth (i + 2))).extra)
  {Z : Type}

open scoped Classical
variable (raw : PriceSequence.Tags (ha := ha) (sel := sel)
    (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ))
    (b₀.issue.registers φ) q u₀ M book Z)

open HodgeBounds HodgeBounds.DiagramBounds
local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L ready a₁ s₁)
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  {entry : ∀ i ν (j : Test), P.Γ i → Fin (n i ν (decide (j = .H))) → Z}

local notation "keys₀" => termsAt
  (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)) (b₀.issue.registers φ) q u₀ M book
local notation "e₀" => b₀.received φ q u₀ M book i
local notation "addr₀" => slot
  (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)) (b₀.issue.registers φ)
  q u₀ M book v.α v.σ mode refineAtIndex P.Γ
local notation "scale₀" => Flags.Survey.Schedule.scale (Register.schedule u₀ r.round)
local notation "k₀" => Scales.Rounded.k (Register.retained u₀ r.round)
local notation "slope₀" => (fun j => (v.σ j : ℝ))

variable {W₁ I₁ X₁ O₁ : FI} {R₁ : ℕ} {band₀ : CentralBand}
  (c₁ a₂ : WireSide W₁ (2 * f.π.a) d R₁ band₀) (energy : ℝ)
  (T₁ : ∀ i, P.Γ i → Option (LiftMatrices W₁ I₁ X₁ O₁ (2 * f.π.a) d R₁))
  (extra : ∀ i, P.Γ i → (z : LiftMatrices W₁ I₁ X₁ O₁ (2 * f.π.a) d R₁) →
    z.Nomination c₁ a₂ r.window.toBand energy ((Register.schedule u₀ r.round).scale i)
      ((Register.retained u₀ r.round).k i) → Type*)
  {H₁ : Ranks.Hodge (2 * f.π.a) d R₁}
  (pick : ∀ i x z, T₁ i x = some z →
    P.SelectedCentres c₁ a₂ r.window.toBand energy (Register.schedule u₀ r.round).scale
      (Register.retained u₀ r.round).k T₁ extra H₁ i x z)
  (emb : ℕ → K₁ →+* ℂ) (C : ℝ) (n₁ : ℕ)
  (D₀ : ∀ i, P.Γ i → Reference (2 * f.π.a) d → ℝ)

local notation "blocks₀" => P.selectedBlocks c₁ a₂ r.window.toBand energy scale₀ k₀ T₁ extra pick
local notation "fr₀" => P.pairedFrame c₁ a₂ emb energy scale₀ k₀ slope₀ C n₁ T₁ D₀
local notation "shape₀" => MarkedWires.Systems.shape (systems W₁ (2 * f.π.a) d R₁ I₁ X₁ O₁)
local notation "here₀" => band₀.band (scale₀ i)

variable (Λ : SpreadFrames U₁ (2 * f.π.a) d
    ((b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)).plans (u₀.depth (i + 2))).Active)
  (hb : (b₀.received φ q u₀ M book i).frame = Λ.generic)
  {alt : Request (2 * f.π.a) d →
    ((b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ)).plans (u₀.depth (i + 2))).Active}
  (ho : PriceSequence.Layout (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ))
    (b₀.issue.registers φ) q u₀ M book v.α v.σ mode refineAtIndex raw P.Γ n entry i alt)
  (ν : Request (2 * f.π.a) d)

omit [Algebra U₁ E₁] [CharZero K₁] [Algebra.IsAlgebraic ℚ K₁] in
include hb in
/-- Pull the format and the frame degree from the very same order.
The inverse address has the same value on every replica. -/
theorem ordinal_format (j : Test) (l : Fin ((keys₀ i).marks 0 ν (alt ν))) :
    let z := addr₀ ho.choose ν j 0 l
    entry i ν j z.1 z.2 = raw i ν (alt ν) j l ∧
    (∀ rep, ((addr₀ ho.choose ν j rep).symm z).val = l.val) ∧
    n i ν (decide (j = .H)) = Λ.count P (e₀).delay (e₀).scale i ν (alt ν) := by
  intro z
  have inv : (addr₀ ho.choose ν j 0).symm z = l :=
    (addr₀ ho.choose ν j 0).symm_apply_apply l
  refine ⟨(ho.choose_spec ν j z.1 z.2).trans (congrArg (raw i ν (alt ν) j) inv), ?_, ?_⟩
  · intro rep
    exact (slot_replica (b₀.issue.priced L hv place pair he (b₀.issue.toMatching φ))
      (b₀.issue.registers φ) q u₀ M book v.α v.σ mode refineAtIndex P.Γ ho.choose ν j rep z).trans
      (congrArg Fin.val inv)
  · exact PreparedPlan.Framed.spread_count P i e₀ Λ hb ν (alt ν)
      (ho.choose.2.2.1 ν (decide (j = .H)))

/-- At one issued mark, read the format and the two original products
of the selected nomination. All replicas recover the same raw ordinal. -/
theorem selected_ordinal
    (mc : ∀ (x : P.Γ i) (z : LiftMatrices W₁ I₁ X₁ O₁ (2 * f.π.a) d R₁)
      (q₁ : z.Nomination c₁ a₂ r.window.toBand energy (scale₀ i) (k₀ i)), extra i x z q₁ →
      MarkedFibre (c₁.basis.ingress here₀ I₁ X₁ O₁ (c₁.polynomial (scale₀ i)))
        (Frames (Λ.F ν (alt ν)) (((emb i).comp x.toRingHom).comp (algebraMap U₁ E₁))))
    (ma : ∀ (x : P.Γ i) (z : LiftMatrices W₁ I₁ X₁ O₁ (2 * f.π.a) d R₁)
      (q₁ : z.Nomination c₁ a₂ r.window.toBand energy (scale₀ i) (k₀ i)), extra i x z q₁ →
      MarkedFibre (a₂.basis.ingress here₀ I₁ X₁ O₁ (a₂.polynomial (scale₀ i)))
        (Frames (Λ.F ν (alt ν)) (((emb i).comp (P.pair i x).toRingHom).comp (algebraMap U₁ E₁))))
    (full : ∀ x, ∃ z, T₁ i x = some z)
    (j : Test) (l : Fin ((keys₀ i).marks 0 ν (alt ν))) :
    let addr := addr₀ ho.choose ν j
    let z := addr 0 l
    let a₀ := e₀
    let fr := fr₀
    let blocks := blocks₀
    let k₁ := k₀
    let σ₀ := slope₀
    let x := z.1
    let hcount := PreparedPlan.Framed.spread_count P i a₀ Λ hb ν (alt ν)
      (ho.choose.2.2.1 ν (decide (j = .H)))
    let t₁ := finCongr (congrArg Subtype.val hcount) z.2
    let a := (full x).choose
    let p₁ := pick i x a (full x).choose_spec
    let lc := pullback (Λ.F ν (alt ν)) ((emb i).comp x.toRingHom)
      (Λ.send P a₀.delay a₀.scale i ν (alt ν) x.toRingHom (emb i) t₁)
    let la := pullback (Λ.F ν (alt ν)) ((emb i).comp (P.pair i x).toRingHom)
      (Λ.send P a₀.delay a₀.scale i ν (alt ν) (P.pair i x).toRingHom (emb i) t₁)
    let s := ((shape₀).format band₀.width).levels r.window.lambda₀
    entry i ν j x z.2 = raw i ν (alt ν) j l ∧
    (∀ rep, ((addr rep).symm z).val = l.val) ∧
    FullLift.Original y.g fr.common s band₀.radius k₁ σ₀ i (fr.mainFlags i x) (blocks i x).1
      (mc x a p₁.nomination p₁.witness) lc
      (fr.splitCommon y.g band₀.radius k₁ σ₀ band₀.width r.window.lambda₀
        (fun k r => (blocks k r).1) i x) ∧
    FullLift.Original y.g fr.arc s band₀.radius k₁ σ₀ i (fr.arcFlags i x) (blocks i x).2
      (ma x a p₁.nomination p₁.witness) la
      (fr.splitArc y.g band₀.radius k₁ σ₀ band₀.width r.window.lambda₀
        (fun k r => (blocks k r).2) i x) := by
  intro addr z a₀ fr blocks k₁ σ₀ x hcount t₁ a p₁ lc la s
  obtain ⟨htag, hrep, _⟩ := ordinal_format P b₀ φ q u₀ M y book mode refineAtIndex raw v
    Λ hb ho ν j l
  refine ⟨htag, hrep, ?_⟩
  exact P.selected_original c₁ a₂ r.window.toBand energy scale₀ k₀ T₁ extra pick
    emb slope₀ C n₁ D₀ y.g band₀.radius band₀.width r.window.lambda₀ Λ
    a₀.delay a₀.scale i ν (alt ν) mc ma full (x, t₁)

end GateSequence.Framed
end
end SectionConjecture.LogBound.TorusLevels
