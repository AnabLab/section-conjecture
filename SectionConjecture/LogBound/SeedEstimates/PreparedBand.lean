import SectionConjecture.LogBound.JointPlan.Centres.NominatedMatrix
import SectionConjecture.LogBound.SeedEstimates.BandAction
import SectionConjecture.LogBound.JointPlan.Centres.JointTransport

/-!
# The final change at the marked quotient

Trmark 306–319, 372–379. Use the binary reductions of the original
integral route, with the common Tate factor on both the adjusted
input and the output. The two endpoint sections can be independent.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Matrix TensorProduct Transport JointPlan.Centres JointPlan.Centres.Restriction
open JointPlan.Centres.ClearedLattice RationalRead

attribute [local instance] Clarity.holds
namespace CentralPlan.ArithmeticMarking

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {X : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D X F s} (a : p.ArithmeticMarking)
    {W : FI} {m n : ℕ}

open FlagChanges

/-- In the internal change of charts keep the shear. In the final
permutation carry the same output and leave the other labels fixed. -/
theorem prepared_band (b : Module.Basis W.α ℤ (a.adjusted m n))
    (u : Restriction W h d R) (l t : u.Basis) (hm : 0 < m)
    (hu : u.U = (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker.map
      b.equivFun.toLinearMap)
    (hc : ∀ z : (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker,
      ∃ w : u.U, w.val = b.equivFun z.val ∧ (m : ℤ) • u.read w = a.clear.columns z.val.val)
    (v w : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w))
    (B : Region) (c : (Word B)ˣ) :
    let e := bandMatrix B c (a.markedMatrix b v w r)
    let g := bandMatrix B c (a.output.trZ v w r)
    let N := Columns u.forgotten.α B
    ∃ (raw : Carries e (l.allowed B) (t.allowed B))
      (k : AddAut N) (s₀ : Columns (PeriodFlags.Ix h d R) B →+ N),
      (∀ y n₀, t.prepared B (raw.restrict ((l.prepared B).symm (y,n₀))) =
        (g y, k n₀ + s₀ y)) ∧
      ∀ x : l.allowed B, ∀ z : N,
        Equiv.prodCongr g.toEquiv (Equiv.refl N) (l.jointRead B x, z) =
          (t.jointRead B (raw.restrict x), z) := by
  intro e g N
  refine Basis.prepared_change B l t e g ?_
  intro x y
  dsimp only [e, g]
  rw [bandMatrix_apply, bandMatrix_apply, Basis.twist_read]
  exact a.band_graph b u l t hm hu hc v w r B x y

/-- At fixed endpoints, equality before clearing with the prescribed
extra digits determines the entire internal change and the final
active permutation. Surjectivity of the actual joint read forces the
output equality, so it costs no additional digits. -/
theorem prepared_level (b : Module.Basis W.α ℤ (a.adjusted m n))
    (u : Restriction W h d R) (l t : u.Basis) (hm : 0 < m)
    (hu : u.U = (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker.map
      b.equivFun.toLinearMap)
    (hc : ∀ z : (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker,
      ∃ w : u.U, w.val = b.equivFun z.val ∧ (m : ℤ) • u.read w = a.clear.columns z.val.val)
    (hn : 0 < n) (v w : D.1.Mark) (r r' : D.1.Route (D.1.loc v) (D.1.loc w))
    (B : Region) (c : (Word B)ˣ)
    (eq : GeneralLinearGroup.map
        (PadicInt.toZModPow (B.len + (↑(m * n) : ℤ_[2]).valuation)) (a.input v w r) =
      GeneralLinearGroup.map
        (PadicInt.toZModPow (B.len + (↑(m * n) : ℤ_[2]).valuation)) (a.input v w r')) :
    let e := fun q => bandMatrix B c (a.markedMatrix b v w q)
    let g := fun q => bandMatrix B c (a.output.trZ v w q)
    e r = e r' ∧ g r = g r' ∧
      ∀ (Z : Type), Equiv.prodCongr (g r).toEquiv (Equiv.refl Z) =
        Equiv.prodCongr (g r').toEquiv (Equiv.refl Z) := by
  intro e g
  have eh : e r = e r' := by
    dsimp only [e, bandMatrix]
    rw [a.markedMatrix_level b hm hn v w r r' B.len eq]
  have graph (q) (y : Columns (PeriodFlags.Ix h d R) B) :
      t.readsAt B (e q (l.outputIn B y).val) (g q y) := by
    dsimp only [e, g]
    rw [bandMatrix_apply, bandMatrix_apply, Basis.twist_read]
    exact (a.band_graph b u l t hm hu hc v w q B _ _).mpr
      ⟨(l.outputIn B y).property, l.joint_outputIn B y⟩
  have gh : g r = g r' := by
    apply AddEquiv.ext
    intro y
    have first := graph r y
    rw [eh] at first
    exact first.choose_spec.symm.trans (graph r' y).choose_spec
  exact ⟨eh, gh, fun Z => congrArg (fun m₀ => Equiv.prodCongr
    (AddEquiv.toEquiv m₀) (Equiv.refl Z)) gh⟩

end CentralPlan.ArithmeticMarking
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
