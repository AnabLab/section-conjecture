import SectionConjecture.LogBound.MarkedWindows.RebudgetedFrozenCost
import SectionConjecture.LogBound.WireDecay.Composite

/-!
# Construct the placed gates of the receiver

For trmean 53–58 and 74–88, trwindow 209–221, and addendum W5.
Use the physical leaf gate followed on the right by the recorded
preparation permutation. Its frozen atom identity and common bound
then follow from those of the leaf itself.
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
private theorem placedCatAt (V : ValuedEnvironment ℕ) (Y : Reg ℕ) :
    CAT.Space (ValuedOriginComponent V Y) := inferInstance

local instance {β : ChargeScale ℕ} {s : ℕ → Side} {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {Xc : Type} [PseudoMetricSpace Xc] {P : ℕ} [NeZero P]
    (a : Row b K C i h d P (β.envₚ s p) Xc) :
    CAT.Space (ValuedOriginComponent (β.envₚ s p) ((belt P a.m).prod (active a.run))) :=
  placedCatAt _ _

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
    (last transfer : ∀ z, Gate (β.envₚ s p) (active (F.rows z).run))

variable {Jv Kv : Type} [Field Kv] [Fintype Jv] {pr : ℕ} [Fact pr.Prime]
    (E : ℕ → LocalPriceExtension pr) (σ : ℕ → Kv →+* ℂ_[pr])
    (y : Fin F.M → ℕ → Jv → ℂ_[pr])
    {R : Type} (Pr : R → Type) [∀ q, Fintype (Pr q)] [∀ q, DecidableEq (Pr q)]
    (entry : ∀ q, B.I → (Matrix (Pr q) (Pr q) (Puiseux Jv Kv))ˣ)
    (prep : ∀ q, B.I ⊕ B.J → Slot B.q × List Bool → Equiv.Perm (Pr q))
    (enum : Fin F.M → ℕ → R)
    (rel : ∀ z k, ((belt P (F.rows z).m).prod (active (F.rows z).run)) k ≃ Pr (enum z k))

/-- The occupied copies use the recorded preparation before the physical
leaf gate. The unused clipping address keeps the original leaf gate. -/
def receiverCopies (z : Fin F.M) : (B.I ⊕ B.J) × Option (Slot B.q × List Bool) →
    Gate (β.envₚ s p) ((belt P (F.rows z).m).prod (active (F.rows z).run))
  | (l, none) => F.gates z l
  | (l, some r) => WindowReindex.product (F.gates z l)
      (Gate.perm _ _ fun k => (rel z k).symm.permCongr (prep (enum z k) l r))

local notation "V₀" => receiverCopies B F Pr prep enum rel
local notation "raw" => fun z k l => Sum.elim (entry (enum z k)) (fun _ => 1) l
local notation "points₀" => fun z l => issuedPoint F.rows B X D φ π z l τ

omit [HasFullValueGroup] [OperatorBounds] in
private theorem absolute_perm {A : Type} [Fintype A] [DecidableEq A]
    (s : Kv →+* ℂ_[pr]) (t : Jv → ℂ_[pr]) (q : Equiv.Perm A) :
    Puiseux.AbsoluteM s t (q.pmat (Puiseux Jv Kv)) := by
  rw [← q.pmat_map (R := Kv) HahnSeries.C]
  exact FullRows.absoluteM_map_C s t _

set_option maxHeartbeats 400000 in
/-- Construct all placed-atom and clipping identities from the four
basic physical leaf and preparation identifications. The same tuple,
stored entry and raw-row enumeration are retained in every copy. -/
theorem receiverCopies_realizes
    (point : ∀ z (l : B.I), F.points z (.inl l) = points₀ z (.inl l))
    (frozen : ∀ z (l : B.I), ∀ᶠ k in (β.envₚ s p).U, ∃ hk hk',
      (F.gates z (.inl l)).matrix k =
        FullRows.frozenUnit (E k) (σ k) (y z k) (rel z k) (entry (enum z k) l) hk hk')
    (refs : ∀ z (j : B.J), F.gates z (.inr j) = Gate.identity _ _)
    (preps : ∀ z l r, ∀ᶠ k in (β.envₚ s p).U,
      (rel z k).symm.permCongr (prep (enum z k) l r) = (Equiv.refl _).prodCongr
        ((π z k).permCongr (expansionPorts (shearPorts (φ z l) (c z l)) B.q (some r) k))) :
    FrozenLeaves F B.q B.θ τ X D c φ π E σ y Pr entry prep enum rel V₀ := by
  have leaf (z : Fin F.M) (l : B.I ⊕ B.J) :
      ∀ᶠ k in (β.envₚ s p).U, ∃ hk hk', (F.gates z l).matrix k =
        FullRows.frozenUnit (E k) (σ k) (y z k) (rel z k) (raw z k l) hk hk' := by
    cases l with
    | inl l => exact frozen z l
    | inr j =>
      refine .of_forall fun k => ⟨Puiseux.absoluteM_one, Puiseux.absoluteM_one, ?_⟩
      rw [refs]
      exact (FullRows.frozenUnit_one _ _ _ _ _ _).symm
  refine {
    hpoint := point
    frozen := frozen
    ref_gate := refs
    prep_eq := preps
    atoms := ?_
    clip := fun _ _ => .of_forall fun _ => rfl }
  intro z l r
  filter_upwards [leaf z l] with k ⟨hl, hl', hg⟩
  let q := prep (enum z k) l r
  have hq : Puiseux.AbsoluteM (σ k) (y z k)
      (raw z k l * glPerm (Puiseux Jv Kv) q).val :=
    hl.mul (absolute_perm (σ k) (y z k) q)
  have hq' : Puiseux.AbsoluteM (σ k) (y z k)
      (raw z k l * glPerm (Puiseux Jv Kv) q).inv :=
    (absolute_perm (σ k) (y z k) q.symm).mul hl'
  refine ⟨hq, hq', ?_⟩
  apply Units.ext
  change ((F.gates z l).matrix k).val * ((rel z k).symm.permCongr q).pmat ℂ = _
  rw [hg]
  have he : (rel z k).trans (q.trans (rel z k).symm) = (rel z k).symm.permCongr q :=
    Equiv.ext fun _ => rfl
  simpa only [he] using
    (FullRows.frozenUnit_mul_perm (E k) (σ k) (y z k) (rel z k) (raw z k l) q hl hl' hq hq').symm

omit [∀ q, Fintype (Pr q)] [∀ q, DecidableEq (Pr q)] in
/-- Preparation permutations spend none of the physical leaf's common
allowance, in either matrix direction. This includes the unused slots. -/
theorem receiverCopies_within {d : ℝ}
    (h : ∀ z l, WireDecay.Within (F.gates z l) d) :
    ∀ z ci, WireDecay.Within (V₀ z ci) d := by
  rintro z ⟨l, r⟩
  cases r with
  | none => exact h z l
  | some r => exact (h z l).mul_perm fun k =>
      (rel z k).symm.permCongr (prep (enum z k) l r)

omit [OperatorBounds] in
private theorem identity_within (W : ValuedEnvironment ℕ) (Y : Reg ℕ)
    {d : ℝ} (hd : 0 ≤ d) : WireDecay.Within (Gate.identity W Y) d := by
  constructor <;> refine .of_forall fun k => ?_ <;>
    simpa only [Gate.mat, Gate.inverse, Gate.identity, Units.val_one, inv_one] using
      (MatrixHeight.LocalBound.one (v := .fin valuationPlace) (κ := Y k)).mono
        (div_nonneg hd (W.t_pos k).le)

omit [∀ q, Fintype (Pr q)] [∀ q, DecidableEq (Pr q)] in
/-- The full issued alphabet, including its identity atom, has the
same nonnegative allowance as the physical leaves. -/
theorem receiverCopies_letters_within {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ z l, WireDecay.Within (F.gates z l) d) :
    ∀ z a, WireDecay.Within (B.copies (Gate.identity _ _) (V₀ z) a) d := by
  intro z
  apply B.copies_all _ _ (P := fun g => WireDecay.Within g d)
  · exact identity_within _ _ hd
  · intro l r
    exact receiverCopies_within B F Pr prep enum rel h z (l, some r)

variable (T : GatedTrees.Pair B.α B.positive B.K B.ζ) (origin : T.o = .base)
    (j : Test) (δ : EndpointFlags.Profile (β.envₚ s p))

local notation "A₀" => LeafRows.rebudgetedProgram B F hρ w X hx π hd he ht hC
  V₀ last transfer T origin
local notation "ref₀" z:max => SignalTerms.Tree.value
  (fun l => issuedPoint F.rows B X D φ π z (Sum.inr l) τ) B.reference

set_option maxHeartbeats 400000 in
include lc hD in
/-- Pay for the program compiled on the constructed frozen atom gates.
Only the four basic geometric identifications and physical leaf bounds
are needed; the placed-atom contract is supplied by the construction. -/
theorem LeafRows.paid_of_receiverCopies
    (point : ∀ z (l : B.I), F.points z (.inl l) = points₀ z (.inl l))
    (frozen : ∀ z (l : B.I), ∀ᶠ k in (β.envₚ s p).U, ∃ hk hk',
      (F.gates z (.inl l)).matrix k =
        FullRows.frozenUnit (E k) (σ k) (y z k) (rel z k) (entry (enum z k) l) hk hk')
    (refs : ∀ z (l : B.J), F.gates z (.inr l) = Gate.identity _ _)
    (preps : ∀ z l r, ∀ᶠ k in (β.envₚ s p).U,
      (rel z k).symm.permCongr (prep (enum z k) l r) = (Equiv.refl _).prodCongr
        ((π z k).permCongr (expansionPorts (shearPorts (φ z l) (c z l)) B.q (some r) k)))
    (hK : 0 ≤ B.K) (gates : ∀ z l, WireDecay.Within (F.gates z l) (ρ * B.K))
    (trees : ∀ e, T.tree e = B.pair.tree e) (tree : F.E false = B.E false)
    (target : ∀ z, (F.rows z).target j δ = ((transfer z).passive (belt P (F.rows z).m)).act
      (((last z).passive (belt P (F.rows z).m)).act (ref₀ z)))
    (hτ : 0 ≤ τ) {fee : ℝ} (fit : B.ζ + √(e₁ ^ 2 / 2 ^ B.q) / ρ ≤ 3 * fee / 4) :
    Paid F.rows j A₀ δ ρ (3 * fee / 4) := by
  have L := receiverCopies_realizes B F X D c φ π E σ y Pr entry prep enum rel
    point frozen refs preps
  have hv := receiverCopies_letters_within B F Pr prep enum rel (mul_nonneg hρ.le hK) gates
  exact (LeafRows.rebudgeted_frozen_cost B F hρ lc w X hx D hD c φ π hd he ht hC
    V₀ last transfer T origin j δ trees) L hv tree target hτ fit

end
end SectionConjecture.LogBound.MarkedWindows
