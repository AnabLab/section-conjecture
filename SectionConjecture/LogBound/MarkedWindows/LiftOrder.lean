import SectionConjecture.LogBound.MarkedWindows.LeafRows

/-!
# Lift orders at the two places

The averages of `manuscript/trlist.tex` lines 45–63, 87–94 and
`blueprint/Proof-PrescribedRows.md` §§8.1–8.2. Both enumerations refer to
one uniform law. The fixed geometric indexing of the arc lifts can differ
from the matching at the receiver. The latter carries markings to markings
and keeps the window number. The four common tests all use the original
order. Only H pulls its position back through the matching.
-/

namespace SectionConjecture.LogBound

noncomputable section

open Filter

/-- The law on the full nonempty fibres of the fixed cover, before discarding
any bad lifts. This supplies the law field when forming the frame. -/
def MeasuredFlags.Population.uniform (Γ : ℕ → Type) [∀ i, Fintype (Γ i)]
    [∀ i, Nonempty (Γ i)] : MeasuredFlags.Population Γ where
  weight i _ := (Fintype.card (Γ i) : ℝ)⁻¹
  nonneg i _ := by positivity
  total i := by
    have hp : (Fintype.card (Γ i) : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hp]

/-- The uniformity hypothesis of `LeafRows.repetition`, for that choice of law. -/
theorem MeasuredFlags.Population.uniform_weight {Γ : ℕ → Type} [∀ i, Fintype (Γ i)]
    [∀ i, Nonempty (Γ i)] (i : ℕ) (a : Γ i) :
    (MeasuredFlags.Population.uniform Γ).weight i a = (Fintype.card (Γ i) : ℝ)⁻¹ := rfl

namespace MarkedWindows.LeafRows

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Nonstandard Grid ValuedLattice
open Flags DigitBlocks ScalarCopy Ranks Realization MarkedWires ShortTranslations
open FlagChanges PadicSchanuel RegisterMatch JointFlags NominatedFrames TorusCovariance
open TerminalFrames LocalWeights EndpointFlags
open scoped Classical

attribute [local instance] Lifts.finite

variable {h d : ℕ} {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}
    [HasFullValueGroup] [OperatorBounds]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
    {D : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {β : ChargeScale ℕ}
    {s : ℕ → Schanuel.Presentation.Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {X : Type} [PseudoMetricSpace X]
    {R : Ingress Z K h d} {n l : ℕ} {τ : ℕ → ℕ} {L : Type}
    (F : LeafRows D i₀ b K C i P β s p X R n l τ L)

/-- Enumerate a full source position by lift, internal marking, and window. -/
def labels : Fin (F.M * P) ≃ (D.Γ i₀ × Fin F.c) × Fin P :=
  F.order.trans (F.index.prodCongr (Equiv.refl _))

variable {J : Type} (u : J ≃ D.Γ i₀)
    (A : Fin (F.M * P) ≃ (J × Fin F.c) × Fin P)
    (hu : ∀ a, D.law.weight i₀ a = (Fintype.card (D.Γ i₀) : ℝ)⁻¹)

/-- The marginal law of the arc list uses the fixed geometric indexing `u`.
This gives the second repetition in `RecoveredTables.Measures`. -/
def arcRepetition : D.Repetition i₀ (F.M * P) :=
  (F.repetition hu).reindex
    ((A.trans ((u.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))).trans F.labels.symm)

/-- Projecting an arc entry to the fixed indexing forgets both the marking and window. -/
theorem arcRepetition_index (x : Fin (F.M * P)) :
    (F.arcRepetition u A hu).index x = u (A x).1.1 := by
  change (F.labels (F.labels.symm ((u (A x).1.1, (A x).1.2), (A x).2))).1.1 = _
  rw [Equiv.apply_symm_apply]

variable (m : D.Γ i₀ ≃ J) (σ : D.Γ i₀ → Equiv.Perm (Fin F.c))

/-- The permutation for `LeafRows.receive`, in the common-to-arc direction.
It is built from the matching at the receiving place, independently of `u`. -/
def receiverPerm : Equiv.Perm (Fin (F.M * P)) :=
  (F.labels.trans ((m.prodShear σ).prodCongr (Equiv.refl _))).trans A.symm

/-- Match the lifts and their markings, keeping the frequency window. -/
theorem receiverPerm_apply (x : Fin (F.M * P)) :
    A (F.receiverPerm A m σ x) =
      ((m (F.lift (F.order x).1), σ (F.lift (F.order x).1) (F.index (F.order x).1).2),
        (F.order x).2) := by
  rw [receiverPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The two geometric enumeration maps agree with the receiver's actual slot rule.
The common lift is used for E, F, graph and V. At H read the matching arc lift
of the same source row and express it in the geometric indexing. -/
theorem reading_index (t : Test) (x : Fin (F.M * P)) :
    let z := MarkedWindows.order F.order (F.receiverPerm A m σ) t x
    (if t = .H then F.arcRepetition u A hu else F.repetition hu).index x =
      if t = .H then u (m (F.lift z.1)) else F.lift z.1 := by
  have hslot : MarkedWindows.order F.order (F.receiverPerm A m σ) t x =
      F.order (FlagReceivers.slot (F.receiverPerm A m σ) t x) := rfl
  simp only [hslot, FlagReceivers.slot]
  by_cases ht : t = .H
  · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht, arcRepetition_index]
    have he := F.receiverPerm_apply A m σ ((F.receiverPerm A m σ).symm x)
    rw [Equiv.apply_symm_apply] at he
    rw [he]
  · simp only [ht, ↓reduceIte, repetition_index]

/-- A single matching works on an ultrafilter set, even when the initial
choices of both the lift and marking bijections vary along the cloud. -/
theorem fixed_matching
    (ok : ℕ → (D.Γ i₀ ≃ J) → (D.Γ i₀ → Equiv.Perm (Fin F.c)) → Prop)
    (hmatch : ∀ᶠ k in β.U, ∃ m σ, ok k m σ) :
    ∃ m σ, ∀ᶠ k in β.U, ok k m σ := by
  obtain ⟨_, m₀, _⟩ := hmatch.exists
  let _ := Fintype.ofEquiv _ m₀
  obtain ⟨m, hm⟩ := Ultrafilter.eventually_exists_iff.mp hmatch
  exact ⟨m, Ultrafilter.eventually_exists_iff.mp hm⟩

end MarkedWindows.LeafRows

end
end SectionConjecture.LogBound
