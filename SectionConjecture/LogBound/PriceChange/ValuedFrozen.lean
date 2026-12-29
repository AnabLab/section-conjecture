import SectionConjecture.LogBound.PriceChange.ValuedOrder
import SectionConjecture.LogBound.PriceChange.RcvData

/-!
# The same prepared points in the receiver identity and the internal row

Proof-InternalSpecialization §8. Use the whole layout identity of the
valued order. The gate families, preparations and receiver projections
must move along this one identification.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.FixedPorts.BeltLayout

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights FullRows OperandLetters OperandSheets
open scoped Classical

variable {D : Design} {J K L F : Type} [Fintype J] [Field K] [NumberField K]
    [Fintype L] [Field F] [NumberField F]
    [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [DecidableEq Q]
    (E : LocalPriceExtension p) (σ : F →+* ℂ_[p]) (z : L → ℂ_[p])
    (V : D.α → (Matrix Q Q ℂ)ˣ)

/-- Read the arc gate test at the raw leg obtained by pulling back
the receiver leg. This applies to the leaf premise of positiveAt_belt. -/
theorem frozen_placement {M N : PortLayout} (h : M = N) (r : Q ≃ N.port)
    (a : Placement D M L F) :
    (∀ i ha hi, V i = frozenUnit E σ z r ((placement h a).gates i) ha hi) ↔
      (∀ i ha hi, V i = frozenUnit E σ z
        (r.trans (Equiv.cast (congrArg PortLayout.port h.symm))) (a.gates i) ha hi) := by
  subst N
  rfl

omit [NumberField F] in
/-- Read the replicated terminal test at that same pulled back leg. -/
theorem frozen_terminal {M N : PortLayout} (h : M = N) (r : Q ≃ N.port)
    (T : Bool → (Matrix Q Q ℂ)ˣ) (a : Bool → (Block M L F)ˣ) :
    (∀ i ha hi, T i = frozenUnit E σ z r (terminal h a i) ha hi) ↔
      (∀ i ha hi, T i = frozenUnit E σ z
        (r.trans (Equiv.cast (congrArg PortLayout.port h.symm))) (a i) ha hi) := by
  subst N
  rfl

/-- Transport both conclusions of the matched arithmetic comparison
at once. The reference permutations are those of the lead placement.
The two atom convergence proofs and frozen gates use the transported
common point family in the row equality. -/
theorem internal_on_belt {v w : BeltLayout} (h : v = w)
    (r : Q ≃ w.M.port) (hv : v.sites.Nonempty) (hw : w.sites.Nonempty)
    (a : Placement D v.M J K) (c : Placement D v.M L F)
    (u u' : Term D.α) (C₁ C₂ : ℝ) (d : RowData L F)
    (hc : ∀ i, AbsoluteM σ z
      (atomGate c.point (fun j => glPerm (Puiseux L F) (a.ref j)) i).val)
    (hc' : ∀ i, AbsoluteM σ z
      (atomGate c.point (fun j => glPerm (Puiseux L F) (a.ref j)) i).inv)
    (matched :
      d = ⟨v.M, Address D.I D.q, Address D.J D.q, u, u', c.point, a.ref, 1, 1,
        v.present, v.future, v.sites, hv, C₁, C₂⟩ ∧
      ∀ i : D.α, V i = frozenUnit E σ z
        (r.trans (Equiv.cast (congrArg PortLayout.port (congrArg BeltLayout.M h).symm)))
        (atomGate c.point (fun j => glPerm (Puiseux L F) (a.ref j)) i) (hc i) (hc' i)) :
    let a' := placement (congrArg BeltLayout.M h) a
    let c' := placement (congrArg BeltLayout.M h) c
    let g := atomGate c'.point (fun j => glPerm (Puiseux L F) (a'.ref j))
    d = ⟨w.M, Address D.I D.q, Address D.J D.q, u, u', c'.point, a'.ref, 1, 1,
      w.present, w.future, w.sites, hw, C₁, C₂⟩ ∧
    ∃ (ha : ∀ i, AbsoluteM σ z (g i).val) (hi : ∀ i, AbsoluteM σ z (g i).inv),
      ∀ i : D.α, V i = frozenUnit E σ z r (g i) (ha i) (hi i) := by
  subst w
  exact ⟨matched.1, hc, hc', matched.2⟩

end
end SectionConjecture.LogBound.PriceChange.FixedPorts.BeltLayout
