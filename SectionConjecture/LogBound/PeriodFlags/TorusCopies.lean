import SectionConjecture.LogBound.PeriodFlags.AffinePower
import SectionConjecture.LogBound.PeriodFlags.JetBlocks
import SectionConjecture.LogBound.PeriodFlags.TorusRoute
import SectionConjecture.LogBound.TorusActions.MonomialPins

/-!
# The scalar copies in the transported jet

For #2720, trmark 7–31. On the same route and at the same digit depth,
the common Kummer boundary determines the substitution on every copy
of the coefficient input. The endpoint ratio supplies the Tate factor.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PadicSchanuel.Polylogarithm
open scoped Matrix

namespace TorusActions

open MvPolynomial ShortTranslations

variable {I : Type} {h m n : ℕ} (S : Shape) (e : S.Y ≃ Fin h)

/-- The degree of the scalar pins is specified independently of the jet cutoff. -/
def pinCopiesAt (I : Type) (hd : S.d = m) : I × Request h m ≃ I × S.Pin :=
  Eq.mp (congrArg (fun k => I × Request h k ≃ I × S.Pin) hd) (pinCopies S e I)

private theorem copies_of_blocks_at (hd : S.d = m) {K : Type} [Field K] [NeZero n]
    {w : S.Q → Kˣ} (a b : Endpoint n w)
    (M : Matrix (Request h m) (Request h m) (ZMod n))
    (law : ∀ v : Request h m → ZMod n,
      (ordinary (ZMod n) h m (M *ᵥ v) : MvPolynomial (Fin h) (ZMod n)) =
        aeval ((Endpoint.onPath S e a).coords (Endpoint.onPath S e b))
          (ordinary (ZMod n) h m v : MvPolynomial (Fin h) (ZMod n)))
    (x z : I × Request h m → ZMod n)
    (blocks : ∀ i, (fun j => z (i, j)) = M *ᵥ (fun j => x (i, j))) :
    copies S (pinCopiesAt S e I hd) a b x = (a.ratio b).val ^ S.D • z := by
  subst m
  exact copies_of_blocks S e a b M law x z blocks

end TorusActions

namespace PeriodFlags

open AlgebraicGeometry PeriodBounds MarkedSystems PeriodLemmas.Kummer TorusActions

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.etaleAnFacts
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory.holds

variable {G H : Hall} {h d R : ℕ} {B : Panel 2 H (Unit ⊕ Fin h)}
    {P : Panel 2 H (Request h d)} {Q : Panel 2 H (Request h (R - 1))}
    {f : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (f j)}

set_option maxHeartbeats 400000 in
/-- On the full jet input, the scalar action on all duplicate coefficients
is the coefficient projection of the actual transport, with one common twist.
The transported endpoint is first and the target reference is second. -/
theorem CommonBoundary.jet_copies (hb : CommonBoundary hz B) (hq : PolynomialPower B (R - 1) Q)
    (r : Pass G H) (hJ : ((jetSum (R := R) P Q).pull r).toArithmeticSystem.Integral)
    (hP : (P.pull r).toArithmeticSystem.Integral)
    (s t : G.Mark) (q : G.Route (G.loc s) (G.loc t))
    (S : Shape) (e : S.Y ≃ Fin h) (hd : S.d = R - 1)
    {l : ℕ} {w : S.Q → ℂˣ} (a b : Endpoint (2 ^ l) w)
    (hbζ : (b.ζ : ℂ) = fraction 2 l tau)
    (href : ∀ i, (b.r (S.sel (e.symm i)) : ℂ) = fraction 2 l (z i (r.lift t)))
    (haζ : (cover 2 (1 : H.Aˣ) l).Moves (r.sendLift s t q) (fraction 2 l tau) (a.ζ : ℂ))
    (ha : ∀ i, (cover 2 (f i) l).Moves (r.sendLift s t q)
      (fraction 2 l (z i (r.lift s))) (a.r (S.sel (e.symm i)) : ℂ))
    (y : Ix h d R → ZMod (2 ^ l)) :
    copies S (pinCopiesAt S e (Request h d) hd) a b (fun ij => y (.inr ij)) =
      (a.ratio b).val ^ S.D • (fun ij =>
        ((Matrix.GeneralLinearGroup.map (PadicInt.toZModPow l) (hJ.trZ s t q)).val *ᵥ y)
          (.inr ij)) := by
  let σ := PadicInt.toZModPow (p := 2) l
  have hB := hb.integral.pull r
  have hQ := hq.integral_pull r hB
  obtain ⟨u, hu⟩ := hb.unit_inclusion
  have coords : jetSubstitution (Matrix.GeneralLinearGroup.map σ (hB.trZ s t q)).val =
      (Endpoint.onPath S e a).coords (Endpoint.onPath S e b) :=
    hb.route_coordinates r hB s t q S e a b hbζ href haζ ha
  refine copies_of_blocks_at (I := Request h d) S e hd a b
    (Matrix.GeneralLinearGroup.map σ (hQ.trZ s t q)).val ?_ _ _ ?_
  · intro v
    rw [← coords]
    exact hq.ordinary_transport r hB u hu s t q σ hQ v
  · exact jetSum_trZ_copy r hJ hP hQ s t q σ y

end PeriodFlags
end SectionConjecture.LogBound
