import SectionConjecture.LogBound.MarkedWindows.Costs
import SectionConjecture.LogBound.PassiveWindows.Costs
import SectionConjecture.LogBound.PlacementMean.Ports
import SectionConjecture.LogBound.ValuedProducts.Template

/-!
# The receiver programs are paid for by gated templates

Lemma 22.1 (`lem:compile5`, trmean.tex 37–109) at the receiver, piece P6 of its assembly. By W1 of
the Addendum (Addendum-Sections-covers-and-abelian-logarithms.tex, §`ss:L221`, lines 1198 and 1213)
each full operand is a geodesic expression `E e` whose leaves are gated templates, and by W3–W4
(lines 1200–1201 and 1217; trmean.tex 67–77) the tree of the compiled pair on its gated leaves is
within the placement error of the same expression.

* `ValuedProducts.template_pair`: on the register `(belt P m).prod (X ◇ ampR X n).toReg`, with
  the product `both` and letter gates acting as the leaf gates after the port permutations, the
  tree of either order of the pair is within `√(X.rate / 2 * ((2t-a)² + t²) / 2ⁿ)` of `E e` at
  the padded template.
* `MarkedWindows.paid_of_template`: if the tree on the leaves is within `ε` of `E e` at points
  `x₀`, one for each leaf, and the operands `Program.left` and `Program.right` are within
  `η₁ R` of `E e` at `x₀` in root mean square (trchoice.tex 430–434), then
  `MarkedWindows.Paid` holds for every `σ ≥ ζ + η₁ + ε / R`.

The register of a row is `(belt P a.m).prod (active a.run)`, which is not the padded register
`(belt P m).prod (X ◇ ampR X n).toReg`. So the first statement gives the hypothesis `hT` of the
second only after the template is carried to the row register.
-/

namespace SectionConjecture.LogBound.ValuedProducts

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open PeriodBounds Schanuel.Circuit FlagTests
open ValuedReading ValuedCenter PlacementMean
open Schanuel.Window (belt)

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X : Safe (b.frost k)}

local notation "C₀" => PriceSystem.frost b k s p
local notation "W₀" => b.envₚ s p

variable (c : ∀ i, AddCommGroup (X i))
    {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)] {γ : Type}

local instance (n : ℕ) :
    Schanuel.CAT.Space (ValuedOriginComponent W₀ ((belt P m).prod (X ◇ ampR X n).toReg)) :=
  Presentation.instSpaceValuedOriginComponent

/-- **The template bound for a pair, in either order** (P6 of the assembly of `lem:compile5`;
Addendum W3–W4, lines 1200–1201 and 1217; trmean.tex 67–77). Suppose the trees of the pair are
the placement products of the geodesic expressions `E e`, and each letter gate acts as its leaf
gate after the permutation of the ports of its label (`operatorPorts`, which is the shear by
`PlacementMean.operators_shear`). Then on the repeated point of `both`, either tree is within
`√(X.rate / 2 * ((2t-a)² + t²) / 2ⁿ)` of `E e` at the padded template. For the other order apply
this to `B.flip` and `E ∘ not`. -/
theorem template_pair (l : Laced C₀) (w : FlagTemplateLaws C₀) (hx : X.Warm) {a t : ℝ}
    (h : a ≤ t) {n : ℕ} {C K ζ : ℝ} {hC : 0 < C} (B : GatedTrees.Pair (γ × Label n) hC K ζ)
    (E : Bool → SignalTerms.Tree γ) (hB : ∀ e, B.tree e = product (E e) (program n))
    (U : γ → ValuedAction.Gate W₀ ((belt P m).prod (X ◇ ampR X n).toReg))
    (V : γ × Label n → ValuedAction.Gate W₀ ((belt P m).prod (X ◇ ampR X n).toReg))
    (hV : ∀ ci y, (V ci).act y = (U ci.1).act (((ValuedAction.Gate.perm W₀ _
      (operatorPorts (A := X) (B := X) (fun i => FlagTests.skew (c i)) n ci.2)).passive
        (belt P m)).act y))
    (kG : (both s p X a (2*t-a) n).Plays) (e : Bool) :
    dist ((B.tree e).value fun ci => (V ci).act (Product.repeatOn (belt P m) kG))
      ((E e).value fun l => (U l).act
        (hallO C₀ ((belt P m).safe (b.frost k)) ⊠ ((C₀).ghz X a t ⊠ amp (hallO C₀ X) n)).point) ≤
      √(X.rate / 2 * ((2*t-a) ^ 2 + t ^ 2) / 2 ^ n) := by
  rw [hB e]
  exact template_tree s p c l w hx h n
    (fun i => operatorPorts (A := X) (B := X) (fun i => FlagTests.skew (c i)) n i)
    (PlacementMean.operators_shear X c n) (E e) U V hV kG

end
end SectionConjecture.LogBound.ValuedProducts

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
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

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

variable [OperatorBounds] {ι : Type} {β : ChargeScale ι} {s : ι → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

local notation "W" => β.envₚ s p

open FlagReceivers Volume WindowErrors
attribute [local instance] Row.ne Operands.lattice Operands.book Operands.metric Operands.priced

local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

omit [OperatorBounds] in
private theorem catAt (V : ValuedEnvironment ι) (Y : Reg ι) :
    CAT.Space (ValuedOriginComponent V Y) := inferInstance

local instance (a : Row b K C i h d P (β.envₚ s p) X) :
    CAT.Space (ValuedOriginComponent (β.envₚ s p) ((belt P a.m).prod (active a.run))) :=
  catAt _ _

variable {r : ℕ} {α : Type}

/-- **The receiver programs are paid for by gated templates** (P6 of the assembly of
`lem:compile5`, trmean.tex 37–109; Addendum W1, lines 1198 and 1213; the accounting of §23,
trchoice.tex 425–438). Take the codes of `paid_of_trees`. Let `E` be one geodesic expression for
both orders, with leaf gates `U t` and one point `x₀ t l` for each leaf `l` on each row. Suppose
the tree of the pair on the gated leaves is within `ε` of `E e` (`hT`), and the operands
`Program.left` and `Program.right` of the target are within `η₁ R` of `E e` in root mean square
(W1, `hx` and `hy`). Then the programs are paid for with every `σ ≥ ζ + η₁ + ε / R`.

The points depend on the leaf because the leaves of `E` can be templates of different widths
(W1). One common point, as after W3–W4, is the case of a constant `x₀ t`. -/
theorem paid_of_template {c κ ζ R η₁ ε σ : ℝ} {hc : 0 < c} (B : GatedTrees.Pair α hc κ ζ)
    (hR : 0 < R) (a : Fin r → Row b K C i h d P (β.envₚ s p) X) (j : Test)
    (δ : EndpointFlags.Profile (β.envₚ s p))
    (A : ∀ t, (a t).Program (B.term R false) (B.term R true))
    (G : ∀ t, ValuedReading.Product W (active (a t).run))
    (hG : ∀ t, WireDecay.Rate (G t) (R * c))
    (V : ∀ t, α → Gate W ((belt P (a t).m).prod (active (a t).run)))
    (ho : ∀ t, V t B.o = Gate.identity _ _) (hv : ∀ t l, WireDecay.Within (V t l) (R * κ))
    (hA : ∀ t, (A t).code = GatedTrees.localCode B hR (hG t) (V t) (ho t))
    {γ : Type} (E : Bool → SignalTerms.Tree γ)
    (U : ∀ t, γ → Gate W ((belt P (a t).m).prod (active (a t).run)))
    (x₀ : ∀ t, γ → (a t).full)
    (hT : ∀ t e, dist ((B.tree e).value fun l =>
        (V t l).act (ValuedReading.Product.repeatOn (belt P (a t).m) (hG t).plays))
      ((E e).value fun l => (U t l).act (x₀ t l)) ≤ ε)
    (hη₁ : 0 ≤ η₁)
    (hx : ∑ t, dist (A t).left ((E false).value fun l => (U t l).act (x₀ t l)) ^ 2 ≤
      r * (η₁ * R) ^ 2)
    (hy : ∑ t, dist ((A t).right ((a t).target j δ))
        ((E true).value fun l => (U t l).act (x₀ t l)) ^ 2 ≤ r * (η₁ * R) ^ 2)
    (hσ : ζ + (η₁ + ε / R) ≤ σ) :
    Paid a j A δ R σ := by
  have hl (t) : (A t).leaves = fun l =>
      (V t l).act (ValuedReading.Product.repeatOn (belt P (a t).m) (hG t).plays) := by
    unfold Row.Program.leaves
    rw [hA]
    rfl
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨t₀⟩⟩
  · unfold Paid
    constructor <;> simp [Finset.univ_eq_empty] <;> positivity
  have hε : 0 ≤ ε := dist_nonneg.trans (hT t₀ false)
  have key (e : Bool) (w : ∀ t, ValuedOriginComponent W ((belt P (a t).m).prod (active (a t).run)))
      (hw : ∑ t, dist (w t) ((E e).value fun l => (U t l).act (x₀ t l)) ^ 2 ≤ r * (η₁ * R) ^ 2) :
      ∑ t, dist ((B.tree e).value (A t).leaves) (w t) ^ 2 ≤ r * ((η₁ + ε / R) * R) ^ 2 := by
    have hT' : ∑ t, dist ((B.tree e).value (A t).leaves)
        ((E e).value fun l => (U t l).act (x₀ t l)) ^ 2 ≤ r * ε ^ 2 := by
      calc _ ≤ ∑ _t : Fin r, ε ^ 2 := Finset.sum_le_sum fun t _ => by
            rw [hl t]
            exact pow_le_pow_left₀ dist_nonneg (hT t e) 2
        _ = r * ε ^ 2 := by simp
    have hxyz (t) : dist ((B.tree e).value (A t).leaves) (w t) ≤
        dist ((B.tree e).value (A t).leaves) ((E e).value fun l => (U t l).act (x₀ t l)) +
          dist (w t) ((E e).value fun l => (U t l).act (x₀ t l)) :=
      dist_triangle_right _ _ _
    rw [add_mul, div_mul_cancel₀ ε hR.ne', add_comm (η₁ * R) ε]
    exact PassiveWindows.sum_sq_le_add hε (mul_nonneg hη₁ hR.le) (fun _ => dist_nonneg) hxyz
      hT' hw
  exact paid_of_trees B hR a j δ A G hG V ho hv hA (add_nonneg hη₁ (div_nonneg hε hR.le)) hσ
    (key false _ hx) (key true _ hy)

end
end SectionConjecture.LogBound.MarkedWindows
