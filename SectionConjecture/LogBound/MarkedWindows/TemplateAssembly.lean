import SectionConjecture.LogBound.MarkedWindows.LeafRows
import SectionConjecture.LogBound.MarkedWindows.TemplateTransport

/-!
# The receiver programs of a leaf are paid for by the common template product

Lemma 22.1 (`lem:compile5`, trmean.tex 37–109) at the receiver: the assembly of P6 and P7 of
#2100 for the marked rows of the contract `MarkedWindows.LeafRows` (#2101), in the form of
`blueprint/Proof-TemplateProducts.md` §§5–6. The product of each marking is the common product
`both X 0 τ n` of the template bridge, carried to the register of its row by one port bijection
`π`, tensored by the identity on the belt and fixed before the receiver tuple (§5, last paragraph;
trmean.tex 74–81 and 86–88; Addendum, lines 1217 and 1221).

* `MarkedWindows.paid_of_templates`: `LeafRows.paid` for the products
  `G z := (both X 0 τ n).reindex π`. Its hypothesis `hT` comes from
  `ValuedProducts.templates_pair_reindex`, once the point of each leaf is the relabeled product of
  templates of that leaf (§6), and its hypothesis `hG` from `ValuedProducts.templates_rate` and
  `WireDecay.Rate.reindex`. The placement error is `√(e₁² / 2ⁿ)` for a common bound
  `X.rate τ² ≤ e₁²` (§5, "Uniform choices").

The right half of W1 (`hy`, Proof-TemplateProducts §1), the letter gates with their facts (`hV`,
`hv`, `ho`), the pair `B` with its trees (`hB`) and the template data remain hypotheses. The pair
`GatedTrees.Pair.ofTemplates` with the leaf trees `chords (θ ℓ)` (`PassiveWindows/TemplatePair`)
is such a `B`, with `hB` from `GatedTrees.Pair.ofTemplates_tree`.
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
open FlagTests PlacementMean ValuedProducts
open TapTemplates (row)

attribute [local instance] Row.ne EndpointFlags.Paths.group

variable [OperatorBounds]

local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

omit [OperatorBounds] in
private theorem catAt (V : ValuedEnvironment ℕ) (Y : Reg ℕ) :
    CAT.Space (ValuedOriginComponent V Y) := inferInstance

local instance {β : ChargeScale ℕ} {s : ℕ → Side} {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {Xc : Type} [PseudoMetricSpace Xc] {P : ℕ} [NeZero P]
    (a : Row b K C i h d P (β.envₚ s p) Xc) :
    CAT.Space (ValuedOriginComponent (β.envₚ s p) ((belt P a.m).prod (active a.run))) :=
  catAt _ _

variable {Lf : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {Xc : Type} [PseudoMetricSpace Xc]
    {Rg : Ingress Z K h d} {nr lp : ℕ} {τp : ℕ → ℕ} {L : Type} {kd : DenseValueField}

local notation "C₀" => PriceSystem.frost β kd s p

/-- **The receiver programs of a leaf are paid for by the common template product** (P6 and P7
of the assembly of `lem:compile5`, trmean.tex 37–109; Addendum W1, W3–W4, lines 1198–1201, 1213
and 1217; `blueprint/Proof-TemplateProducts.md` §§5–6; the accounting of §23, trchoice.tex
425–438). Let the pair `B` be the expansions of the chord trees `chords (θ ℓ)` grafted at the
leaves `ℓ` of the leaf tree `F.E` of the rows. At each marking `z`, split the binary register
`X z` into the digit registers `D z ℓ` of each leaf by `φ z ℓ`, and fix one bijection `π z` of the
ports of `X z ◇ ampR (X z) n` onto the register of the row. Suppose the point of each leaf is the
product of the templates `R_{D z ℓ j}(0, θ ℓ j τ)` of that leaf, carried to `X z` by `φ z ℓ` and
relabeled by `π z`, with the belt and the padding at the origin (`hpoint`, §6), and each letter
gate acts as its leaf gate after the permutation of the ports of its label carried by `π z`
(`hV`). Then the programs whose codes are compiled from `B` on the products
`(both (X z) 0 τ n).reindex (π z)` (`hA`) are paid for with every `σ ≥ ζ + η₁ + √(e₁² / 2ⁿ) / ρ`,
given the right half of W1 (`hy`) in root mean square.

This is `LeafRows.paid` with `G z := (both (X z) 0 τ n).reindex (π z)`: its hypothesis `hT` is
`ValuedProducts.templates_pair_reindex` with the error `√((X z).rate τ² / 2ⁿ) ≤ √(e₁² / 2ⁿ)`,
and its hypothesis `hG` is `ValuedProducts.templates_rate` carried by `WireDecay.Rate.reindex`.
For the other order apply this to the rows of `B.flip` and `F.E ∘ not`. -/
theorem paid_of_templates (lc : Laced C₀) (w : FlagTemplateLaws C₀)
    (F : LeafRows Lf i₀ b K C i P β s p Xc Rg nr lp τp L)
    {c₀ κ ζ ρ η₁ σ τ d₁ e₁ : ℝ} {hc : 0 < c₀} {n : ℕ}
    (B : GatedTrees.Pair (L × Option (Slot n × List Bool)) hc κ ζ) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    {g : L → ℕ} (θ : ∀ ℓ, Fin (g ℓ) → unitInterval) (hθ : ∀ ℓ j, (θ ℓ j : ℝ) ≤ 1 / 2)
    (hB : ∀ e, B.tree e = graft (F.E e) fun ℓ => expansion (chords (θ ℓ)) n)
    (X : Fin F.M → Safe (β.frost kd)) (hx : ∀ z, (X z).Warm)
    (D : Fin F.M → ∀ ℓ, Fin (g ℓ) → Safe (β.frost kd)) (hD : ∀ z ℓ j, (D z ℓ j).Warm)
    (c : ∀ z ℓ j i, AddCommGroup (D z ℓ j i)) (φ : ∀ z ℓ i, X z i ≃ ∀ j, D z ℓ j i)
    (π : ∀ z i, (X z ◇ ampR (X z) n).toReg i ≃ active (F.rows z).run i)
    (hd : 0 < d₁) (he : 0 < e₁) (ht : ∀ z, (X z).rate * τ ^ 2 ≤ e₁ ^ 2)
    (hC : d₁ + e₁ ≤ ρ * c₀)
    (hpoint : ∀ z ℓ, F.points z ℓ = SmallSpaces.reindex s p
      ((belt P (F.rows z).m).prod (X z ◇ ampR (X z) n).toReg)
      ((belt P (F.rows z).m).prod (active (F.rows z).run))
      (fun i => (Equiv.refl _).prodCongr (π z i))
      (hallO C₀ ((belt P (F.rows z).m).safe (β.frost kd)) ⊠
        (run (AdmissibleGate.perm (X := row (D z ℓ)) (Y := X z) fun i => (φ z ℓ i).symm)
          (templates C₀ (D z ℓ) fun j => (θ ℓ j : ℝ) * τ) ⊠ amp (hallO C₀ (X z)) n)).point)
    (j : Test) (δ : EndpointFlags.Profile (β.envₚ s p))
    (A : ∀ z, (F.rows z).Program (B.term ρ false) (B.term ρ true))
    (hreset : ∀ z, (A z).reset = F.resets z)
    (V : ∀ z, L × Option (Slot n × List Bool) →
      Gate (β.envₚ s p) ((belt P (F.rows z).m).prod (active (F.rows z).run)))
    (hV : ∀ z ci y, (V z ci).act y = (F.gates z ci.1).act
      (((ValuedAction.Gate.perm (β.envₚ s p) (active (F.rows z).run) fun i =>
        (π z i).permCongr (expansionPorts (shearPorts (φ z ci.1) (c z ci.1)) n ci.2 i)).passive
          (belt P (F.rows z).m)).act y))
    (ho : ∀ z, V z B.o = Gate.identity _ _) (hv : ∀ z a, WireDecay.Within (V z a) (ρ * κ))
    (hA : ∀ z, (A z).code = GatedTrees.localCode B hρ
      ((templates_rate s p w (hx z) hd he (ht z) hC n).reindex s p (π z)) (V z) (ho z))
    (hη₁ : 0 ≤ η₁)
    (hy : ∑ z, dist ((A z).right ((F.rows z).target j δ))
        ((F.E true).value fun ℓ => (F.gates z ℓ).act (F.points z ℓ)) ^ 2 ≤
      F.M * (η₁ * ρ) ^ 2)
    (hσ : ζ + (η₁ + √(e₁ ^ 2 / 2 ^ n) / ρ) ≤ σ) :
    Paid F.rows j A δ ρ σ := by
  have hG (z : Fin F.M) :=
    (templates_rate s p w (hx z) hd he (ht z) hC n).reindex s p (π z)
  refine F.paid B hρ j δ A hreset _ hG V ho hv hA (fun z e => ?_) hη₁ hy hσ
  have key := templates_pair_reindex s p lc w (hx z) hτ B F.E θ hθ hB (D z) (hD z) (c z) (φ z)
    (π z) (F.gates z) (V z) (hV z) (hG z).plays e
  simp only [← hpoint] at key
  exact key.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (ht z) (by positivity)))

end
end SectionConjecture.LogBound.MarkedWindows
