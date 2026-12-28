import SectionConjecture.LogBound.AbelianPanel.BoundaryMap
import SectionConjecture.LogBound.PeriodFlags.IntegralStep
import SectionConjecture.LogBound.ShortTranslations.Monomials
import SectionConjecture.LogBound.ShortTranslations.Frame
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations

/-!
# Arithmetic action on the ordinary polynomial block

For #2720, trmark 7–31. Starting with the marked inclusion of the
boundary line, compute the action after pullback and reduction. The
final comparison uses the given affine frame and its own Tate twist.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix

/-- Arithmetic transport fixes the prescribed boundary column after pullback
and after any change of coefficients out of the dyadic integers. -/
theorem boundary_column {G H : Hall} {h : ℕ} {A : Panel 2 H (Unit ⊕ Fin h)}
    (φ : Pass G H) (ha : (A.pull φ).toArithmeticSystem.Integral)
    (u : (Panel.tate 2 H 0).Map A) (hu : u.β = AbelianPanel.inclusion ℚ (Fin h))
    (s t : G.Mark) (r : G.Route (G.loc s) (G.loc t))
    {S : Type} [CommRing S] (σ : ℤ_[2] →+* S) :
    ∀ j, (GeneralLinearGroup.map σ (ha.trZ s t r)).val j (.inl ()) =
      if j = .inl () then 1 else 0 := by
  have h₁ : (((Panel.tate 2 H 0).pull φ).tr s t r).val = 1 := by
    rw [Panel.tate, Panel.pull_powers]
    change (scalarPadic Unit (G.chi 2 r ^ (0 : ℤ))).val = 1
    rw [zpow_zero, map_one, Units.val_one]
  have sq := (u.pull φ).ar s t r
  rw [Panel.Map.pull_β, hu, h₁, Matrix.mul_one] at sq
  have col (j : Unit ⊕ Fin h) :
      ((A.pull φ).tr s t r).val j (.inl ()) = if j = .inl () then 1 else 0 := by
    have hj := congrArg (fun M : Matrix (Unit ⊕ Fin h) Unit ℚ_[2] => M j ()) sq
    rcases j with ⟨⟩ | j <;>
      simpa [AbelianPanel.inclusion, Matrix.mul_apply, Fintype.sum_sum_type] using hj
  have up : (ha.trZ s t r).val.map (algebraMap ℤ_[2] ℚ_[2]) = ((A.pull φ).tr s t r).val :=
    congrArg Units.val (ha.up_trZ s t r)
  intro j
  have hz : (ha.trZ s t r).val j (.inl ()) = if j = .inl () then 1 else 0 := by
    have hi : Function.Injective (algebraMap ℤ_[2] ℚ_[2]) := Subtype.val_injective
    apply hi
    change ((ha.trZ s t r).val.map (algebraMap ℤ_[2] ℚ_[2])) j (.inl ()) = _
    rw [up, col]
    split <;> simp
  change σ ((ha.trZ s t r).val j (.inl ())) = _
  rw [hz]
  split <;> simp

open ProductRelations MvPolynomial ShortTranslations

variable {G H : Hall} {h d : ℕ} {A : Panel 2 H (Unit ⊕ Fin h)}
    {P : Panel 2 H (Request h d)} (hp : PolynomialPower A d P) (r : Pass G H)
    (ha : (A.pull r).toArithmeticSystem.Integral)
    (u : (Panel.tate 2 H 0).Map A) (hu : u.β = AbelianPanel.inclusion ℚ (Fin h))
    (v w : G.Mark) (q : G.Route (G.loc v) (G.loc w))

/-- The same affine coordinates at every degree. The linear part is
transposed because the polynomial coefficients are column vectors. -/
def jetSubstitution {S : Type} [CommRing S] (M : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) S) :=
  affine (M.submatrix Sum.inr Sum.inr)ᵀ (fun i => -M (.inl ()) (.inr i))

include hp hu in
private theorem transport_column {S : Type} [CommRing S] (σ : ℤ_[2] →+* S)
    (hP : (P.pull r).toArithmeticSystem.Integral) :
    ∀ ν, expandColumns (GeneralLinearGroup.map σ (hP.trZ v w q)).val (mono S) ν =
      aeval (jetSubstitution (GeneralLinearGroup.map σ (ha.trZ v w q)).val) (mono S ν) := by
  induction hp with
  | zero =>
    have eq : ((Panel.powers 2 H (Request h 0) 0).pull r).tr v w q = 1 := by
      rw [Panel.pull_powers]
      change scalarPadic (Request h 0) (G.chi 2 q ^ (0 : ℤ)) = 1
      rw [zpow_zero, map_one]
    have hz : hP.trZ v w q = 1 := by
      apply ArithmeticSystem.Integral.up_injective
      rw [hP.up_trZ, map_one]
      exact eq
    rw [hz, map_one, Units.val_one]
    exact expand_zero _
  | succ prev f _ betti _ ih =>
    have hprev := prev.integral_pull r ha
    exact expand_succ _ _ _ (map_step_trZ r f betti hP hprev ha v w q σ) _ (ih hprev)
      (expand_letter _ (boundary_column r ha u hu v w q σ))

include hp hu in
/-- In ordinary monomial coordinates, the integral action on any
polynomial power is substitution by the first-degree action. -/
theorem PolynomialPower.ordinary_transport {S : Type} [CommRing S] (σ : ℤ_[2] →+* S)
    (hP : (P.pull r).toArithmeticSystem.Integral) (x : Request h d → S) :
    (ordinary S h d ((GeneralLinearGroup.map σ (hP.trZ v w q)).val *ᵥ x) :
        MvPolynomial (Fin h) S) =
      aeval (jetSubstitution (GeneralLinearGroup.map σ (ha.trZ v w q)).val)
        (ordinary S h d x : MvPolynomial (Fin h) S) := by
  exact expand_apply _ _ (transport_column hp r ha u hu v w q σ hP) x

include hp hu in
/-- In the nominated affine frame, changing to falling factorial
coordinates leaves only the prescribed Tate scalar to insert. -/
theorem PolynomialPower.frame_transport (l : ℕ)
    (hP : (P.pull r).toArithmeticSystem.Integral) (f : ShortTranslations.Frame h l)
    (hf : affine f.U.val f.c =
      jetSubstitution (GeneralLinearGroup.map (PadicInt.toZModPow l) (ha.trZ v w q)).val)
    (x : Request h d → ZMod (2 ^ l)) :
    f.χ.val ^ f.weight • fromMonomial (ZMod (2 ^ l)) h d
      ((GeneralLinearGroup.map (PadicInt.toZModPow l) (hP.trZ v w q)).val *ᵥ x) =
      f.act d (fromMonomial (ZMod (2 ^ l)) h d x) := by
  apply (ShortTranslations.basis (ZMod (2 ^ l)) h d).injective
  apply Subtype.ext
  change write (ZMod (2 ^ l)) h d _ = write (ZMod (2 ^ l)) h d _
  rw [map_smul, f.identity, write_fromMonomial, write_fromMonomial, hf]
  exact congrArg (fun y : MvPolynomial (Fin h) (ZMod (2 ^ l)) => f.χ.val ^ f.weight • y)
    (hp.ordinary_transport r ha u hu v w q (PadicInt.toZModPow l) hP x)

end SectionConjecture.LogBound.PeriodFlags
