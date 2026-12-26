import SectionConjecture.LogBound.TorusLevels.PhysicalReadings
import SectionConjecture.LogBound.RecoveredTables.FrozenReports

/-!
# Physical blocks at the two issued keys

Proof-PrescribedRows §§8–9. Use the actual sample on the successful
cell and one fixed numbering for both orders and all strikes.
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
local instance issuedCopiesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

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

open Flags RecoveredTables Prescribed.Strikes

variable {a}
  {s₀ : a.rows.Strikes j η} {hr : a.rows.LossReads pool cloud}
  {sel : ℕ → ℕ}
  {u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
    ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}
  (e : (s₀.menu hr hsel hok hsq hf).Cell)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The price check already bounds every physical length. This
works simultaneously, even over alternatives unused by the menu. -/
theorem fixed_lengths (s₀ : a.rows.Strikes j η) (hr : a.rows.LossReads pool cloud)
    (hsel : StrictMono sel) (hok : ∀ᶠ l in u.cloud, u.ok j l j₀)
    (hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1))
    (hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
      ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn) :
    ∃ L : Request (2 * f.π.a) d → a.alts j → ℕ, (∀ ν y, 0 < L ν y) ∧
      ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L := by
  refine WindowCopies.fixed_of_issued (fun l => a.len (sel (u.index l)) j) c₀ ?_
  filter_upwards [(s₀.menu hr hsel hok hsq hf).large] with l hl
  obtain ⟨hn, h⟩ := hl.2
  exact fun ν => ⟨a.positive _ _ hn ν, (h ν).1⟩

variable {L₀ : Request (2 * f.π.a) d → a.alts j → ℕ}
  (hp : ∀ ν y, 0 < L₀ ν y) (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀)
  (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Once the physical lengths are fixed, the issued lengths are forced. -/
theorem issued_length (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀)
    (ν : Request (2 * f.π.a) d) : WindowCopies.length (L₀ ν) = e.n ν :=
  (congrFun (e.fixed_length (len := fun l => a.len (sel (u.index l)) j) hL
    (Eventually.of_forall fun _ _ _ => rfl)) ν).symm

/-- One copy order for both signs, independent of the strike. -/
def copies (hp : ∀ ν y, 0 < L₀ ν y) (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀)
    (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test) :
    WindowCopies (e.n ν) (L₀ ν (s₀.alt ν k₀)) :=
  WindowCopies.issued (hp ν) (issued_length e hL ν) (s₀.alt ν k₀)

variable {l₁ : ℕ} (hl : l₁ ∈ e.S)
  (hfix : a.len (sel (u.index l₁)) j = L₀)

/-- The geometric calculation, observed on the sample for the two
issued keys. Transport only along equality of the original lengths. -/
def physical (dir : Bool) (x : (s₀.mesh ν k₀).mesh.Q) :
    Signed.Block (L₀ ν (s₀.alt ν k₀)) :=
  let hn : a.start j ≤ sel (u.index l₁) := (e.live hl).2.choose
  let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l₁ j₀
  let b := a.original hn (s₀.presc ν k₀ dir x) z pool
  congrFun (congrFun hfix ν) (s₀.alt ν k₀) ▸ b

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The selected prescribed reading is exactly the repeated
physical block, including the two target means. -/
theorem observed_eq (dir : Bool) (x : (s₀.mesh ν k₀).mesh.Q) :
    observed e hl ν k₀ dir x =
      (copies e hp hL ν k₀).block (physical e ν k₀ hl hfix dir x) := by
  let hn : a.start j ≤ sel (u.index l₁) := (e.live hl).2.choose
  let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l₁ j₀
  let b := a.original hn (s₀.presc ν k₀ dir x) z pool
  have he := a.table_block hn (s₀.presc ν k₀ dir x) z hr
    (success ((s₀.menu hr hsel hok hsq hf).ok l₁ (e.live hl)))
  exact (congrArg (fun t : Signed.Block (a.rows.len (sel (u.index l₁)) j ν) =>
    (e.length _ hl ν ▸ t : Signed.Block (e.n ν))) he).trans
      (WindowCopies.block_issued (congrFun hfix ν) (a.positive _ _ hn ν) (hp ν)
        (e.length _ hl ν) (issued_length e hL ν) (s₀.alt ν k₀) b)

/-- Extend the raw observations by zero outside the common cell.
Only the values on that cell are used. -/
def trial (L₀ : Request (2 * f.π.a) d → a.alts j → ℕ)
    (dir : Bool) (x : (s₀.mesh ν k₀).mesh.Q) (l₁ : ℕ) :
    Signed.Block (L₀ ν (s₀.alt ν k₀)) := by
  classical
  exact if h : l₁ ∈ e.S ∧ a.len (sel (u.index l₁)) j = L₀ then
    physical e ν k₀ h.1 h.2 dir x
  else ⟨⟨0, 0⟩, ⟨0, 0⟩, 0, 0, 0⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- All tests and strikes at once. At both orders the actual issued
blocks in the charged book are copies of the physical observations. -/
theorem trials (hp : ∀ ν y, 0 < L₀ ν y)
    (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀) :
    ∀ᶠ l in u.cloud, ∀ ν k₀ (x : (s₀.mesh ν k₀).mesh.Q),
      (e.pair ν k₀).forward.block x l =
        (copies e hp hL ν k₀).block (trial e ν k₀ L₀ true x l) ∧
      (e.pair ν k₀).reverse.block x l =
        (copies e hp hL ν k₀).block (trial e ν k₀ L₀ false x l) := by
  classical
  filter_upwards [show ∀ᶠ l in u.cloud, l ∈ e.S from e.mem, hL] with l hl hfix
  intro ν k₀ x
  have h : l ∈ e.S ∧ a.len (sel (u.index l)) j = L₀ := ⟨hl, hfix⟩
  simp only [trial, dite_eq_left h]
  have hb := Prescribed.Strikes.blocks e hl ν k₀ x
  exact ⟨hb.1.trans (observed_eq e hp hL ν k₀ hl hfix true x),
    hb.2.trans (observed_eq e hp hL ν k₀ hl hfix false x)⟩


open Schanuel Schanuel.Presentation Schanuel.Pairing

variable [ValuedLatticeLaws] [Presentation.Sound]
  {A₁ A₂ : Type} {f₁ f₂ : Term A₁} {x₁ x₂ : Term A₂} {p₁ p₂ t₁ t₂ : ℝ}
  {G₀ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j)}
  {w₀ : ∀ i ν, UnitGrid.Torus p (G₀.dim i ν)}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The input for either direction of the physical operand test.
It suffices to compare the original observations with their local
and complex programs. The table supplies the copy equality. -/
theorem copied (dir : Bool) (x : (s₀.mesh ν k₀).mesh.Q)
    {r₁ : Fin (L₀ ν (s₀.alt ν k₀)) → ValuedWindow.Reading f₁ f₂ p₁}
    {r₂ : Fin (L₀ ν (s₀.alt ν k₀)) → WindowPrice.Reading x₁ x₂ p₂}
    (h : Nonempty (ValuedWindow.Rows G₀ j₀ w₀ ν k₀
      (trial e ν k₀ L₀ dir x) r₁ r₂ t₁ t₂)) :
    ValuedWindow.Copied (copies e hp hL ν k₀) G₀ j₀ w₀ ν k₀
      (if dir then (e.pair ν k₀).forward.block x else (e.pair ν k₀).reverse.block x)
      r₁ r₂ t₁ t₂ := by
  refine ⟨_, h, ?_⟩
  filter_upwards [trials e hp hL] with l hl
  intro _
  have hb := hl ν k₀ x
  cases dir
  · simp only [Bool.false_eq_true, ite_false, hb.2]
    exact ⟨rfl, rfl⟩
  · simp only [ite_true, hb.1]
    exact ⟨rfl, rfl⟩

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
