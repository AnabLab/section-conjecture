import SectionConjecture.LogBound.MarkedWindows.LeafRows

/-!
# Reference leaves for each test at the receiver

Proof-TemplateProducts §§1–2 and #2100: at the receiver the internal array of a marking is the
gated template `E false` at the frozen leaf gates and points of the contract `LeafRows`. Its
reset is the seed of the marking and is common to all tests using it. The reference depends on
the test: after `Program.right` undoes the conversion `P_j` it is the product of the digit
templates of the flag of the test (the terminal flag for H, the source flag otherwise). So the
reference leaves are given for each test at the receiver statement and are not part of the
contract.

* `paid_of_template_ref`: `paid_of_template` with separate leaves for the two orders. The left
  operand is compared with the tree `E₀` at the gates `U₀` and points `x₀`, the right operand of
  the target with the tree `E₁` at its own gates `U₁` and points `x₁`.
* `LeafRows.paid_reference`: for the rows of the contract at the test `j`, the internal side
  uses the contract (`left_sum`) and the reference side takes the reference leaves of the test.
-/

set_option autoImplicit false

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

attribute [local instance] Row.ne EndpointFlags.Paths.group

variable [OperatorBounds]

local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

omit [OperatorBounds] in
private theorem catAt (V : ValuedEnvironment ℕ) (Y : Reg ℕ) :
    CAT.Space (ValuedOriginComponent V Y) := inferInstance

local instance {β : ChargeScale ℕ} {s : ℕ → Side} {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]
    (a : Row b K C i h d P (β.envₚ s p) X) :
    CAT.Space (ValuedOriginComponent (β.envₚ s p) ((belt P a.m).prod (active a.run))) :=
  catAt _ _


variable {r : ℕ} {α : Type} {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

/-- **The receiver programs are paid for by gated templates, with test-dependent reference
leaves.** As `paid_of_template`, except that the two orders have their own leaves: the tree of
the pair at the gated leaves is within `ε` of `E₀` at the gates `U₀` and points `x₀` for the left
order (`hT₀`), and of `E₁` at the gates `U₁` and points `x₁` for the right order (`hT₁`). The
left operand is within `η₁ R` of the first in root mean square (`hx`), and the right operand of
the target at the test `j` is within `η₁ R` of the second (`hy`). -/
theorem paid_of_template_ref {c κ ζ R η₁ ε σ : ℝ} {hc : 0 < c} (B : GatedTrees.Pair α hc κ ζ)
    (hR : 0 < R) (a : Fin r → Row b K C i h d P (β.envₚ s p) X) (j : Test)
    (δ : EndpointFlags.Profile (β.envₚ s p))
    (A : ∀ t, (a t).Program (B.term R false) (B.term R true))
    (G : ∀ t, ValuedReading.Product (β.envₚ s p) (active (a t).run))
    (hG : ∀ t, WireDecay.Rate (G t) (R * c))
    (V : ∀ t, α → Gate (β.envₚ s p) ((belt P (a t).m).prod (active (a t).run)))
    (ho : ∀ t, V t B.o = Gate.identity _ _) (hv : ∀ t l, WireDecay.Within (V t l) (R * κ))
    (hA : ∀ t, (A t).code = GatedTrees.localCode B hR (hG t) (V t) (ho t))
    {γ₀ γ₁ : Type} (E₀ : SignalTerms.Tree γ₀) (E₁ : SignalTerms.Tree γ₁)
    (U₀ : ∀ t, γ₀ → Gate (β.envₚ s p) ((belt P (a t).m).prod (active (a t).run)))
    (x₀ : ∀ t, γ₀ → (a t).full)
    (U₁ : ∀ t, γ₁ → Gate (β.envₚ s p) ((belt P (a t).m).prod (active (a t).run)))
    (x₁ : ∀ t, γ₁ → (a t).full)
    (hT₀ : ∀ t, dist ((B.tree false).value fun l =>
        (V t l).act (ValuedReading.Product.repeatOn (belt P (a t).m) (hG t).plays))
      (E₀.value fun l => (U₀ t l).act (x₀ t l)) ≤ ε)
    (hT₁ : ∀ t, dist ((B.tree true).value fun l =>
        (V t l).act (ValuedReading.Product.repeatOn (belt P (a t).m) (hG t).plays))
      (E₁.value fun l => (U₁ t l).act (x₁ t l)) ≤ ε)
    (hη₁ : 0 ≤ η₁)
    (hx : ∑ t, dist (A t).left (E₀.value fun l => (U₀ t l).act (x₀ t l)) ^ 2 ≤
      r * (η₁ * R) ^ 2)
    (hy : ∑ t, dist ((A t).right ((a t).target j δ))
        (E₁.value fun l => (U₁ t l).act (x₁ t l)) ^ 2 ≤ r * (η₁ * R) ^ 2)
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
  have hε : 0 ≤ ε := dist_nonneg.trans (hT₀ t₀)
  have key (e : Bool)
      (y w : ∀ t, ValuedOriginComponent (β.envₚ s p) ((belt P (a t).m).prod (active (a t).run)))
      (hTy : ∀ t, dist ((B.tree e).value (A t).leaves) (y t) ≤ ε)
      (hw : ∑ t, dist (w t) (y t) ^ 2 ≤ r * (η₁ * R) ^ 2) :
      ∑ t, dist ((B.tree e).value (A t).leaves) (w t) ^ 2 ≤ r * ((η₁ + ε / R) * R) ^ 2 := by
    have hT' : ∑ t, dist ((B.tree e).value (A t).leaves) (y t) ^ 2 ≤ r * ε ^ 2 := by
      calc _ ≤ ∑ _t : Fin r, ε ^ 2 :=
            Finset.sum_le_sum fun t _ => pow_le_pow_left₀ dist_nonneg (hTy t) 2
        _ = r * ε ^ 2 := by simp
    have hxyz (t) : dist ((B.tree e).value (A t).leaves) (w t) ≤
        dist ((B.tree e).value (A t).leaves) (y t) + dist (w t) (y t) :=
      dist_triangle_right _ _ _
    rw [add_mul, div_mul_cancel₀ ε hR.ne', add_comm (η₁ * R) ε]
    exact PassiveWindows.sum_sq_le_add hε (mul_nonneg hη₁ hR.le) (fun _ => dist_nonneg) hxyz
      hT' hw
  exact paid_of_trees B hR a j δ A G hG V ho hv hA (add_nonneg hη₁ (div_nonneg hε hR.le)) hσ
    (key false _ _ (fun t => by rw [hl t]; exact hT₀ t) hx)
    (key true _ _ (fun t => by rw [hl t]; exact hT₁ t) hy)

namespace LeafRows

variable {D : Lifts h d} {i₀ : ℕ} {R : Ingress Z K h d} {n l : ℕ} {τ : ℕ → ℕ} {L : Type}
    (F : LeafRows D i₀ b K C i P β s p X R n l τ L)

/-- **The receiver programs of the leaf at the test `j`, with the reference leaves of the
test.** As `paid`, but the right operand of the target at `j` is compared with the tree `E₁` at
the reference gates `U₁` and points `x₁` of the test (Proof-TemplateProducts §1: the digit
templates of the flag of `j`), while the internal side is the gated template of the contract,
whose reset is the common seed (`left_sum`). -/
theorem paid_reference {c₀ κ ζ ρ η₁ ε σ : ℝ} {hc : 0 < c₀} (B : GatedTrees.Pair α hc κ ζ)
    (hρ : 0 < ρ) (j : Test) (δ : EndpointFlags.Profile (β.envₚ s p))
    (A : ∀ z, (F.rows z).Program (B.term ρ false) (B.term ρ true))
    (hreset : ∀ z, (A z).reset = F.resets z)
    (G : ∀ z, ValuedReading.Product (β.envₚ s p) (active (F.rows z).run))
    (hG : ∀ z, WireDecay.Rate (G z) (ρ * c₀))
    (V : ∀ z, α → Gate (β.envₚ s p) ((belt P (F.rows z).m).prod (active (F.rows z).run)))
    (ho : ∀ z, V z B.o = Gate.identity _ _) (hv : ∀ z a, WireDecay.Within (V z a) (ρ * κ))
    (hA : ∀ z, (A z).code = GatedTrees.localCode B hρ (hG z) (V z) (ho z))
    (hT₀ : ∀ z, dist ((B.tree false).value fun a =>
        (V z a).act (ValuedReading.Product.repeatOn (belt P (F.rows z).m) (hG z).plays))
      ((F.E false).value fun ℓ => (F.gates z ℓ).act (F.points z ℓ)) ≤ ε)
    {γ₁ : Type} (E₁ : SignalTerms.Tree γ₁)
    (U₁ : ∀ z, γ₁ → Gate (β.envₚ s p) ((belt P (F.rows z).m).prod (active (F.rows z).run)))
    (x₁ : ∀ z, γ₁ → (F.rows z).full)
    (hT₁ : ∀ z, dist ((B.tree true).value fun a =>
        (V z a).act (ValuedReading.Product.repeatOn (belt P (F.rows z).m) (hG z).plays))
      (E₁.value fun ℓ => (U₁ z ℓ).act (x₁ z ℓ)) ≤ ε)
    (hη₁ : 0 ≤ η₁)
    (hy : ∑ z, dist ((A z).right ((F.rows z).target j δ))
        (E₁.value fun ℓ => (U₁ z ℓ).act (x₁ z ℓ)) ^ 2 ≤ F.M * (η₁ * ρ) ^ 2)
    (hσ : ζ + (η₁ + ε / ρ) ≤ σ) :
    Paid F.rows j A δ ρ σ :=
  paid_of_template_ref B hρ F.rows j δ A G hG V ho hv hA (F.E false) E₁ F.gates F.points U₁ x₁
    hT₀ hT₁ hη₁ (F.left_sum A hreset η₁ ρ) hy hσ

end LeafRows

end

end SectionConjecture.LogBound.MarkedWindows
