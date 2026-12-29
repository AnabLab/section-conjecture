import SectionConjecture.LogBound.MarkedWindows.FrozenCost

/-!
# Pay for the frozen gates with a shared compilation budget

For trmean 53–58 and 67–106, trwindow 209–221, and
Proof-TemplateProducts §§5–6. Keep the actual frozen leaves,
row resets, last gates and transfers while compiling the same
raw trees with a new valid cutoff and mesh.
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
private theorem rebudgetedCatAt (V : ValuedEnvironment ℕ) (Y : Reg ℕ) :
    CAT.Space (ValuedOriginComponent V Y) := inferInstance

local instance {β : ChargeScale ℕ} {s : ℕ → Side} {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {Xc : Type} [PseudoMetricSpace Xc] {P : ℕ} [NeZero P]
    (a : Row b K C i h d P (β.envₚ s p) Xc) :
    CAT.Space (ValuedOriginComponent (β.envₚ s p) ((belt P a.m).prod (active a.run))) :=
  rebudgetedCatAt _ _

variable {Lf : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {Xc : Type} [PseudoMetricSpace Xc]
    {Rg : Ingress Z K h d} {nr lp : ℕ} {τp : ℕ → ℕ} {L : Type} {kd : DenseValueField}

local notation "C₀" => PriceSystem.frost β kd s p


open OperandLetters

open VolumeComparison

variable (B : Design) (F : LeafRows Lf i₀ b K C i P β s p Xc Rg nr lp τp (B.I ⊕ B.J))
    {ρ τ e₁ d₁ : ℝ} (hρ : 0 < ρ)
    (lc : Laced (PriceSystem.frost β kd s p)) (w : FlagTemplateLaws (PriceSystem.frost β kd s p))
    (X : Fin F.M → Safe (β.frost kd)) (hx : ∀ z, (X z).Warm)
    (D : Fin F.M → ∀ ℓ, Fin (B.g ℓ) → Safe (β.frost kd)) (hD : ∀ z ℓ j, (D z ℓ j).Warm)
    (c : ∀ z ℓ j i, AddCommGroup (D z ℓ j i)) (φ : ∀ z ℓ i, X z i ≃ ∀ j, D z ℓ j i)
    (π : ∀ z i, (X z ◇ ampR (X z) B.q).toReg i ≃ active (F.rows z).run i)
    (hd : 0 < d₁) (he : 0 < e₁) (ht : ∀ z, (X z).rate * τ ^ 2 ≤ e₁ ^ 2)
    (hC : d₁ + e₁ ≤ ρ * B.C)
    (V : ∀ z : Fin F.M, (B.I ⊕ B.J) × Option (Slot B.q × List Bool) →
      Gate (β.envₚ s p) ((belt P (F.rows z).m).prod (active (F.rows z).run)))
    (last transfer : ∀ z, Gate (β.envₚ s p) (active (F.rows z).run))


variable (T : GatedTrees.Pair B.α B.positive B.K B.ζ) (origin : T.o = .base)

/-- Compile the new pair on the same copied gates and keep the reset
of the physical marked row. The final actions are unchanged. -/
def LeafRows.rebudgetedProgram (z : Fin F.M) :
    (F.rows z).Program (T.term ρ false) (T.term ρ true) where
  code := GatedTrees.localCode T hρ
    ((templates_rate s p w (hx z) hd he (ht z) hC B.q).reindex s p (π z))
    (B.copies (Gate.identity _ _) (V z)) (by rw [origin]; rfl)
  reset := F.resets z
  last := last z
  transfer := transfer z

local notation "A₀" => LeafRows.rebudgetedProgram B F hρ w X hx π hd he ht hC V last transfer T origin
local notation "ref₀" z:max => SignalTerms.Tree.value
    (fun l => issuedPoint (LeafRows.rows F) B X D φ π z (Sum.inr l) τ) (OperandLetters.Design.reference B)
local notation "points₀" => (fun z ℓ => issuedPoint F.rows B X D φ π z ℓ τ)

variable (j : Test) (δ : EndpointFlags.Profile (β.envₚ s p))

set_option maxHeartbeats 400000 in
/-- The frozen-leaf contract for the new program. It keeps the actual
stored-point and gate identifications, rather than borrowing a code
or an approximation estimate from a separately budgeted pair. -/
def LeafRows.RebudgetedFrozenCost : Prop :=
  ∀ {Jv Kv : Type} [Field Kv] [Fintype Jv] {pr : ℕ} [Fact pr.Prime]
    {E : ℕ → LocalPriceExtension pr} {σ : ℕ → Kv →+* ℂ_[pr]} {y : Fin F.M → ℕ → Jv → ℂ_[pr]}
    {R : Type} {Pr : R → Type} [∀ q, Fintype (Pr q)] [∀ q, DecidableEq (Pr q)]
    {entry : ∀ q, B.I → (Matrix (Pr q) (Pr q) (Puiseux Jv Kv))ˣ}
    {prep : ∀ q, B.I ⊕ B.J → Slot B.q × List Bool → Equiv.Perm (Pr q)} {enum : Fin F.M → ℕ → R}
    {rel : ∀ z k, ((belt P (F.rows z).m).prod (active (F.rows z).run)) k ≃ Pr (enum z k)}
    {fee : ℝ},
    FrozenLeaves F B.q B.θ τ X D c φ π E σ y Pr entry prep enum rel V →
    (∀ z l, WireDecay.Within (B.copies (Gate.identity _ _) (V z) l) (ρ * B.K)) →
    F.E false = B.E false →
    (∀ z, (F.rows z).target j δ = ((transfer z).passive (belt P (F.rows z).m)).act
      (((last z).passive (belt P (F.rows z).m)).act (ref₀ z))) →
    0 ≤ τ → B.ζ + √(e₁ ^ 2 / 2 ^ B.q) / ρ ≤ 3 * fee / 4 →
    Paid F.rows j A₀ δ ρ (3 * fee / 4)

set_option maxHeartbeats 400000 in
include lc hD in
/-- The same frozen leaves pay for any valid budget on the original
raw trees. Both operand errors use the new code's own clipping
bound and the original template placement comparison. -/
theorem LeafRows.rebudgeted_frozen_cost (trees : ∀ e, T.tree e = B.pair.tree e) :
    RebudgetedFrozenCost B F hρ w X hx D c φ π hd he ht hC V last transfer T origin j δ := by
  intro Jv Kv field fin pr prime E σ y R Pr fp dp entry prep enum rel fee L hv tree target hτ fee'
  have hG (z : Fin F.M) :=
    (templates_rate s p w (hx z) hd he (ht z) hC B.q).reindex s p (π z)
  have err (z : Fin F.M) (e : Bool) := by
    have key :=
      (OperandLetters.at_receiver s p B lc w (hx z) hτ (D z) (hD z) (c z) (φ z)
        (π z) (F.gates z) (V z) (L.hV z) (hG z).plays e).trans
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (ht z) (by positivity)))
    rw [← trees e] at key
    exact key
  have left (z : Fin F.M) :
      (A₀ z).left = (B.E false).value fun ℓ => (F.gates z ℓ).act (points₀ z ℓ) := by
    rw [F.left_rows z (A₀ z) rfl, tree, B.internal, B.internal]
    congr 1
    funext l
    simp only [Function.comp_apply, L.hpoint, issuedPoint]
  have right (z : Fin F.M) :
      (A₀ z).right ((F.rows z).target j δ) =
        (B.E true).value fun ℓ => (F.gates z ℓ).act (points₀ z ℓ) := by
    rw [target]
    refine ((A₀ z).right_eq (ref₀ z)).trans ?_
    rw [B.target]
    congr 1
    funext l
    simp only [Function.comp_apply, L.ref_gate, Gate.fixed]
  refine paid_of_template_ref T hρ F.rows j δ A₀ _ hG
    (fun z => B.copies (Gate.identity _ _) (V z)) (fun _ => by rw [origin]; rfl) hv
    (fun _ => rfl) (B.E false) (B.E true) F.gates points₀ F.gates points₀
    (fun z => err z false) (fun z => err z true) (η₁ := 0) le_rfl ?_ ?_ ?_
  · simp [left]
  · simp [right]
  · simpa only [zero_add] using fee'

end
end SectionConjecture.LogBound.MarkedWindows
