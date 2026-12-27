import SectionConjecture.LogBound.MarkedWindows.LeafRows
import SectionConjecture.LogBound.EndpointFlags.ScalarRun
import SectionConjecture.LogBound.SmallSpaces.Reindex

/-!
# Assembling the marked rows at a leaf

Part of #2101 (package F of #2098). The contract `MarkedWindows.LeafRows` asks, for every marking
over every lift, for a row with paired paths, pages and aligned final corrections, a common
reset, and an internal array equal to the gated template `E false` (trmark.tex 163–336,
trwindow.tex 198–222 and 314–358; `blueprint/Proof-TemplateProducts.md` §§2 and 6).

Here the run of each marking is the cloud of its ordered scalar runs
(`EndpointFlags.ScalarRun.cloud`, trwindow.tex 314–358). The pages and the alignment then hold at
every index (`ScalarRun.pages`, `ScalarRun.cloud_aligned`). The seed is the common reset of the
gated template (one seed per marking, Proof-TemplateProducts §2), so `seed_eq` and `array_eq` hold
by definition. All rows are placed in one small space by the relabellings of Section 16
(`SmallSpaces.common`), which needs only equal register sizes.

* `MarkedWindows.LeafMarking`: the data of one marking before its seed and chart.
* `LeafMarking.row`: its row, with the gated template as seed.
* `LeafRows.ofMarkings`: the contract from the markings and charts into a common space.
* `LeafMarking.exists_charts`, `LeafRows.exists_charts`: charts into one space for registers of
  equal sizes.
* `LeafMarking.card_register`, `LeafMarking.card_register_eq`: the size of the register of a
  marking, and equal sizes for markings with the same frequency and cutoffs.
-/

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec Lifts.finite

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker

open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots

open Schanuel.Circuit ValuedAction
open ValuedScan (scan)
open PhysicalWindows
open Schanuel.Pairing

attribute [local instance] EndpointFlags.Paths.group

variable [OperatorBounds]

local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

omit [OperatorBounds] in
private theorem catAt (V : ValuedEnvironment ℕ) (Y : Reg ℕ) :
    CAT.Space (ValuedOriginComponent V Y) := inferInstance

/-- **One marking at a leaf, before its seed and chart** (#2101). The run is the cloud of the
ordered scalar runs `runs` on the pages of `τ` at the level `l` (trwindow.tex 314–358). The paths
split at the ingress `R` with `n` digit levels and one root (trmark.tex 163–186). The common reset,
the frozen leaf gates and the points of the leaves are on the full register of the marking
(trwindow.tex 114–116 and 209–213; Proof-TemplateProducts §§2 and 6). -/
structure LeafMarking (b : RegisterMatch.Layout Z S I d₀) (K : Region) (C : b.shape.Code)
    (i : S.Q) (P : ℕ) [NeZero P] (β : ChargeScale ℕ) (s : ℕ → Side)
    (p : ∀ j, NonarchimedeanPrice ℂ (β.t j)) (R : Ingress Z K h d) (n l : ℕ) (τ : ℕ → ℕ)
    (L : Type) where
  /-- The ordered scalar run at each index of the cloud. -/
  runs : ℕ → ScalarRun b K C i
  /-- The first cutoff of the terminal transport. -/
  first : ℕ → ℕ+
  /-- The second cutoff of the terminal transport. -/
  second : ℕ → ℕ+
  /-- The paired paths (trmark.tex 163–186). -/
  paths : ∀ k, Paths ((ScalarRun.cloud runs τ l first second).data k) h d
  /-- The paths split at the ingress `R` with `n` digit levels and one root. -/
  split : ∀ᶠ k in β.U, (paths k).R = R ∧ (paths k).s = n ∧
    (paths k).c.path.root = (paths k).r.path.root
  /-- The cost bound of the run, for instance from `ScalarRun.fits`. -/
  cost : OrderedBounds.Fits (β.envₚ s p) (ScalarRun.cloud runs τ l first second).cost
  /-- The retained frequency. -/
  m : ℕ → ℕ
  [ne : ∀ k, NeZero (m k)]
  /-- The common reset (trwindow.tex 114–116). -/
  reset : Gate (β.envₚ s p) (active (ScalarRun.cloud runs τ l first second))
  /-- The frozen leaf gates, on the full register (trwindow.tex 209–213). -/
  U : L → Gate (β.envₚ s p) ((belt P m).prod (active (ScalarRun.cloud runs τ l first second)))
  /-- One point for each leaf (Proof-TemplateProducts §6). -/
  point : L → ValuedOriginComponent (β.envₚ s p)
    ((belt P m).prod (active (ScalarRun.cloud runs τ l first second)))

namespace LeafMarking

attribute [local instance] ne

variable {P : ℕ} [NeZero P] {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {R : Ingress Z K h d} {n l : ℕ} {τ : ℕ → ℕ}
    {L : Type} (M : LeafMarking b K C i P β s p R n l τ L)

/-- The run of the marking: the cloud of its scalar runs. -/
abbrev run : Cloud b K C i ℕ := ScalarRun.cloud M.runs τ l M.first M.second

/-- The register of the marking with the retained frequency: the register of its charts. -/
abbrev register : Reg ℕ := (family M.run M.m).labels.prod (family M.run M.m).sweep.modes

/-- The internal array: the leaf tree `E false` at the gated points of the leaves
(W1 with `η₁ = 0`; Proof-TemplateProducts §6). -/
def array (E : Bool → SignalTerms.Tree L) :
    ValuedOriginComponent (β.envₚ s p) ((belt P M.m).prod (active M.run)) :=
  haveI := catAt (β.envₚ s p) ((belt P M.m).prod (active M.run))
  (E false).value fun ℓ => (M.U ℓ).act (M.point ℓ)

/-- **The row of the marking.** Its seed is the common reset of the internal array (one seed per
marking, Proof-TemplateProducts §2), and `chart` places it in the common space `X`. -/
def row (E : Bool → SignalTerms.Tree L) {X : Type} [PseudoMetricSpace X]
    (chart : Fin P → (family M.run M.m).space (β.envₚ s p) ≃ᵢ X) :
    Row b K C i h d P (β.envₚ s p) X where
  run := M.run
  paths := M.paths
  cost := M.cost
  m := M.m
  seed := (M.reset.passive (belt P M.m)).act (M.array E)
  chart := chart

omit [OperatorBounds] in
/-- **The size of the register of a marking**: the retained frequency, the step cutoffs of its
scalar run, the ambient register on the pages, and the two terminal cutoffs. -/
theorem card_register (k : ℕ) :
    Fintype.card (M.register k) =
      M.m k * ((∏ j ∈ Finset.range (M.runs k).n, ((M.runs k).D j : ℕ)) *
        Fintype.card (Ambient b (Fin (pageLen (fun y => (τ y).succ) l k)) K)) *
          ((M.second k : ℕ) * (M.first k : ℕ)) := by
  rw [Fintype.card_eq_nat_card]
  change Nat.card ((Fin (M.m k) × ((M.runs k).shared
    (FI.of (Fin (pageLen (fun y => (τ y).succ) l k)))).run.labels) ×
      (Fin (M.second k) × Fin (M.first k))) = _
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ScalarRun.card_shared]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]

omit [OperatorBounds] in
/-- Markings with the same retained frequency, the same product of step cutoffs and the same
terminal cutoffs at `k` have registers of the same size there: the hypothesis of
`exists_charts`. -/
theorem card_register_eq (M' : LeafMarking b K C i P β s p R n l τ L) (k : ℕ)
    (hm : M.m k = M'.m k)
    (hD : ∏ j ∈ Finset.range (M.runs k).n, ((M.runs k).D j : ℕ) =
      ∏ j ∈ Finset.range (M'.runs k).n, ((M'.runs k).D j : ℕ))
    (h₁ : M.first k = M'.first k) (h₂ : M.second k = M'.second k) :
    Fintype.card (M.register k) = Fintype.card (M'.register k) := by
  rw [card_register, card_register, hm, hD, h₁, h₂]

/-- **One small space for all markings** (Section 16, `SmallSpaces.common`): if the registers of
the markings have the same size at every index, their spaces are isometric to one metric
space. -/
theorem exists_charts {J : Type} [Nonempty J] (M : J → LeafMarking b K C i P β s p R n l τ L)
    (hM : ∀ j j' k, Fintype.card ((M j).register k) = Fintype.card ((M j').register k)) :
    ∃ (X : Type) (_ : MetricSpace X), CAT.Space X ∧
      Nonempty (∀ j, (family (M j).run (M j).m).space (β.envₚ s p) ≃ᵢ X) :=
  SmallSpaces.common s p (fun j => (M j).register) hM

end LeafMarking

namespace LeafRows

variable {D : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {R : Ingress Z K h d} {n l : ℕ} {τ : ℕ → ℕ}
    {L : Type}

attribute [local instance] LeafMarking.ne

/-- **The marked rows at a leaf from its markings** (#2101). There are `c` markings `M γ j` over
each lift `γ`, with the leaf tree `E` common to all (trmark.tex 299–301), and charts into one
space `X`. The pages and the alignment hold at every index (`ScalarRun.pages`,
`ScalarRun.cloud_aligned`), and the seed is the common reset of the gated template, so that
`seed_eq` and `array_eq` hold by definition. -/
def ofMarkings (c : ℕ) (pos : 0 < c)
    (M : D.Γ i₀ → Fin c → LeafMarking b K C i P β s p R n l τ L)
    (E : Bool → SignalTerms.Tree L) {X : Type} [PseudoMetricSpace X]
    (chart : ∀ γ j, Fin P → (family (M γ j).run (M γ j).m).space (β.envₚ s p) ≃ᵢ X) :
    LeafRows D i₀ b K C i P β s p X R n l τ L where
  c := c
  pos := pos
  row γ j := (M γ j).row E (chart γ j)
  split γ j := (M γ j).split
  pages γ j := .of_forall fun k => ScalarRun.pages (M γ j).runs τ l (M γ j).first (M γ j).second k
  aligned γ j := .of_forall fun k =>
    ScalarRun.cloud_aligned (M γ j).runs τ l (M γ j).first (M γ j).second k
  array γ j := (M γ j).array E
  reset γ j := (M γ j).reset
  seed_eq _ _ := rfl
  E := E
  U γ j := (M γ j).U
  point γ j := (M γ j).point
  array_eq _ _ := rfl

/-- The rows of `ofMarkings` are the rows of the markings. -/
@[simp]
theorem ofMarkings_row (c : ℕ) (pos : 0 < c)
    (M : D.Γ i₀ → Fin c → LeafMarking b K C i P β s p R n l τ L)
    (E : Bool → SignalTerms.Tree L) {X : Type} [PseudoMetricSpace X]
    (chart : ∀ γ j, Fin P → (family (M γ j).run (M γ j).m).space (β.envₚ s p) ≃ᵢ X)
    (γ : D.Γ i₀) (j : Fin c) :
    (ofMarkings c pos M E chart).row γ j = (M γ j).row E (chart γ j) :=
  rfl

/-- **Charts for the marked rows at a leaf in one small space** (#2101; Section 16). If the
registers of all markings have the same size at every index, there is a metric space `X` with
charts of all markings into it, the same in every window: the charts of `ofMarkings`. -/
theorem exists_charts (c : ℕ) (pos : 0 < c)
    (M : D.Γ i₀ → Fin c → LeafMarking b K C i P β s p R n l τ L)
    (hM : ∀ γ j γ' j' k,
      Fintype.card ((M γ j).register k) = Fintype.card ((M γ' j').register k)) :
    ∃ (X : Type) (_ : MetricSpace X), CAT.Space X ∧
      Nonempty (∀ γ j, Fin P → (family (M γ j).run (M γ j).m).space (β.envₚ s p) ≃ᵢ X) := by
  have : Nonempty (D.Γ i₀) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using D.law.total i₀
  have : Nonempty (Fin c) := ⟨⟨0, pos⟩⟩
  obtain ⟨X, mX, hX, ⟨g⟩⟩ := LeafMarking.exists_charts (fun z : D.Γ i₀ × Fin c => M z.1 z.2)
    fun z z' k => hM z.1 z.2 z'.1 z'.2 k
  exact ⟨X, mX, hX, ⟨fun γ j _ => g (γ, j)⟩⟩

end LeafRows

end

end SectionConjecture.LogBound.MarkedWindows
