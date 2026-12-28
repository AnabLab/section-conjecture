import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
import OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer.LoopAction

/-!
# The inverse Tate twist on the original moving columns

For #2720, trmark 338–371. The carried-to-local comparison uses
the inverse of the generator ratio along the route. Keep the original
indexing and rational Betti changes when inserting this scalar.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open PeriodLemmas.Kummer Matrix

attribute [local instance] etaleAnFacts PeriodSystems.TateCharacter.Theory.holds

variable {H : Hall} {J : Type} [DecidableEq J] [Fintype J]

private lemma scalarPadic_commute (u : ℤ_[2]ˣ) (g : GL J ℚ_[2]) :
    Commute (scalarPadic J u) g := by
  change Commute (GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])
    (GeneralLinearGroup.scalar J u)) g
  rw [GeneralLinearGroup.map_scalar]
  exact GeneralLinearGroup.scalar_commute _ _

/-- Tensor with the Tate line of exponent `-d`, keeping the original
index type and the original Betti changes. -/
def inverseTate (X : ArithmeticSystem 2 H J) (d : ℕ) : ArithmeticSystem 2 H J where
  tr s t q := (ArithmeticSystem.powers 2 H J (-(d : ℤ))).tr s t q * X.tr s t q
  shift := X.shift
  continuous_tr s t :=
    ((ArithmeticSystem.powers 2 H J (-(d : ℤ))).continuous_tr s t).mul (X.continuous_tr s t)
  tr_trans s t v q r := by
    rw [ArithmeticSystem.tr_trans, X.tr_trans, ArithmeticSystem.powers_tr s t]
    exact (scalarPadic_commute _ (X.tr t v r)).mul_mul_mul_comm _ _
  tr_sail s t p := by rw [ArithmeticSystem.tr_sail, one_mul, X.tr_sail]
  tr_dock s t e := by
    rw [ArithmeticSystem.tr_dock, ArithmeticSystem.powers_shift, map_one, one_mul, X.tr_dock]

variable {X : ArithmeticSystem 2 H J} (h : X.Integral) (d : ℕ)
    (s t : H.Mark) (q : H.Route (H.loc s) (H.loc t))

/-- The cyclotomic scalar is precisely the one in the Kummer root tests. -/
theorem inverseTate_tr :
    (inverseTate X d).tr s t q = GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2])
      ((scale 2 q)⁻¹ ^ d • h.trZ s t q) := by
  have ec : H.chi 2 q = scale 2 q := by
    simp only [Hall.chi, dite_eq_left PeriodSystems.TateCharacter.Theory.holds,
      Hall.rational, scale]
  change (ArithmeticSystem.powers 2 H J (-(d : ℤ))).tr s t q * X.tr s t q = _
  simp only [ArithmeticSystem.powers_tr, ec, _root_.zpow_neg, zpow_natCast, ← inv_pow,
    gl_smul_eq_scalar, _root_.map_mul, h.up_trZ, scalarPadic, MonoidHom.comp_apply]

include h in
theorem inverseTate_integral : (inverseTate X d).Integral :=
  fun s t q => ⟨_, (inverseTate_tr h d s t q).symm⟩

/-- In the integral marking the entire change is a unit twist. -/
theorem inverseTate_trZ :
    (inverseTate_integral h d).trZ s t q = (scale 2 q)⁻¹ ^ d • h.trZ s t q := by
  apply ArithmeticSystem.Integral.up_injective
  exact ((inverseTate_integral h d).up_trZ s t q).trans (inverseTate_tr h d s t q)

/-- The same formula with the generator measured on the projected route. -/
theorem inverseTate_trZ_sendLift {G : Hall} (r : Pass H G) :
    (inverseTate_integral h d).trZ s t q =
      (scale 2 (r.sendLift s t q))⁻¹ ^ d • h.trZ s t q := by
  have ec : scale 2 (r.sendLift s t q) = scale 2 q := by
    have e := r.chi_sendLift (p := 2) s t q
    simp only [Hall.chi, dite_eq_left PeriodSystems.TateCharacter.Theory.holds] at e
    exact e
  rw [ec, inverseTate_trZ]

end SectionConjecture.LogBound.MarkedCharts
