import SectionConjecture.LogBound.MarkedWindows.TemplateAssembly
import SectionConjecture.LogBound.MarkedWindows.ReferenceLeaves
import SectionConjecture.LogBound.OperandLetters.AtReceiver

/-!
# Price the receiver programs on the issued alphabet

Trmean 74–88 and Proof-TemplateProducts §§5–6. Use the same mixed
product on the two sides of the test, with the reference chosen for
that test. The clipping slot of the issued design is the identity,
including when the different leaves have different actions.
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
open FlagTests PlacementMean ValuedProducts
open TapTemplates (row)

attribute [local instance] Row.ne EndpointFlags.Paths.group

variable [OperatorBounds]

local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

omit [OperatorBounds] in
private theorem issuedCatAt (V : ValuedEnvironment ℕ) (Y : Reg ℕ) :
    CAT.Space (ValuedOriginComponent V Y) := inferInstance

local instance {β : ChargeScale ℕ} {s : ℕ → Side} {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {Xc : Type} [PseudoMetricSpace Xc] {P : ℕ} [NeZero P]
    (a : Row b K C i h d P (β.envₚ s p) Xc) :
    CAT.Space (ValuedOriginComponent (β.envₚ s p) ((belt P a.m).prod (active a.run))) :=
  issuedCatAt _ _

variable {Lf : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {Xc : Type} [PseudoMetricSpace Xc]
    {Rg : Ingress Z K h d} {nr lp : ℕ} {τp : ℕ → ℕ} {L : Type} {kd : DenseValueField}

local notation "C₀" => PriceSystem.frost β kd s p


open OperandLetters

variable {M : ℕ} (a : Fin M → Row b K C i h d P (β.envₚ s p) Xc)
   (B : Design) (j : Test) (δ : EndpointFlags.Profile (β.envₚ s p))
   {ρ τ e₁ : ℝ} (hρ : 0 < ρ)
   (lc : Laced (PriceSystem.frost β kd s p)) (w : FlagTemplateLaws (PriceSystem.frost β kd s p))
   (X : Fin M → Safe (β.frost kd)) (hx : ∀ z, (X z).Warm)
   (D : Fin M → ∀ ℓ, Fin (B.g ℓ) → Safe (β.frost kd)) (hD : ∀ z ℓ j, (D z ℓ j).Warm)
   (c : ∀ z ℓ j i, AddCommGroup (D z ℓ j i)) (φ : ∀ z ℓ i, X z i ≃ ∀ j, D z ℓ j i)
   (π : ∀ z i, (X z ◇ ampR (X z) B.q).toReg i ≃ active (a z).run i)

local notation "belt₀" z:max => belt P (Row.m (a z))

set_option maxHeartbeats 400000 in
/-- The digit point carried to the actual ports of one row. -/
def issuedPoint (z : Fin M) (ℓ : B.I ⊕ B.J) (τ : ℝ) : (a z).full :=
  SmallSpaces.reindex s p
    ((belt₀ z).prod (X z ◇ ampR (X z) B.q).toReg)
    ((belt₀ z).prod (active (a z).run))
    (fun i => (Equiv.refl _).prodCongr (π z i))
    (hallO C₀ ((belt₀ z).safe (β.frost kd)) ⊠
      (run (AdmissibleGate.perm (X := row (D z ℓ)) (Y := X z) fun i => (φ z ℓ i).symm)
        (templates C₀ (D z ℓ) fun j => (B.θ ℓ j : ℝ) * τ) ⊠ amp (hallO C₀ (X z)) B.q)).point

local notation "points₀" => (fun z ℓ => issuedPoint a B X D φ π z ℓ τ)


set_option maxHeartbeats 400000 in
/-- The common product pays for the program on exactly the letters in
the two issued terms. The points use the digit presentations of their
own leaves but a single port order per marking. -/
def IssuedCost : Prop :=
  ∀ {d₁ σ : ℝ} (_hτ : 0 ≤ τ) (hd : 0 < d₁) (he : 0 < e₁)
    (ht : ∀ z, (X z).rate * τ ^ 2 ≤ e₁ ^ 2) (hC : d₁ + e₁ ≤ ρ * B.C)
    (A : ∀ z, (a z).Program (B.pair.term ρ false) (B.pair.term ρ true))
    (U : ∀ z, B.I ⊕ B.J → Gate (β.envₚ s p) ((belt₀ z).prod (active (a z).run)))
    (V : ∀ z, (B.I ⊕ B.J) × Option (Slot B.q × List Bool) →
      Gate (β.envₚ s p) ((belt₀ z).prod (active (a z).run))),
    (∀ z ci y, (V z ci).act y = (U z ci.1).act
      (((Gate.perm (β.envₚ s p) (active (a z).run) fun i =>
        (π z i).permCongr (expansionPorts (shearPorts (φ z ci.1) (c z ci.1)) B.q ci.2 i)).passive
          (belt₀ z)).act y)) →
    (∀ z l, WireDecay.Within (B.copies (Gate.identity _ _) (V z) l) (ρ * B.K)) →
    (∀ z, (A z).code = GatedTrees.localCode B.pair hρ
      ((templates_rate s p w (hx z) hd he (ht z) hC B.q).reindex s p (π z))
      (B.copies (Gate.identity _ _) (V z)) rfl) →
    (∀ z, (A z).left = (B.E false).value fun ℓ => (U z ℓ).act (points₀ z ℓ)) →
    (∀ z, (A z).right ((a z).target j δ) =
      (B.E true).value fun ℓ => (U z ℓ).act (points₀ z ℓ)) →
    B.ζ + √(e₁ ^ 2 / 2 ^ B.q) / ρ ≤ 3 * σ / 4 →
    Paid a j A δ ρ (3 * σ / 4)

set_option maxHeartbeats 400000 in
include lc hD in
/-- Apply the placement estimate to both sides on the same product. -/
theorem issued_cost :
    IssuedCost (e₁ := e₁) (τ := τ) a B j δ hρ w X hx D c φ π := by
  intro d₁ σ hτ hd he ht hC A U V hV hv hA left right fee
  have hG (z : Fin M) :=
    (templates_rate s p w (hx z) hd he (ht z) hC B.q).reindex s p (π z)
  have err (z : Fin M) (e : Bool) :=
    (OperandLetters.at_receiver s p B lc w (hx z) hτ (D z) (hD z) (c z) (φ z)
      (π z) (U z) (V z) (hV z) (hG z).plays e).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (ht z) (by positivity)))
  refine paid_of_template_ref B.pair hρ a j δ A _ hG
    (fun z => B.copies (Gate.identity _ _) (V z)) (fun _ => rfl) hv hA
    (B.E false) (B.E true) U points₀ U points₀ (fun z => err z false) (fun z => err z true)
    (η₁ := 0) le_rfl ?_ ?_ ?_
  · simp [left]
  · simp [right]
  · simpa only [zero_add] using fee

end
end SectionConjecture.LogBound.MarkedWindows
