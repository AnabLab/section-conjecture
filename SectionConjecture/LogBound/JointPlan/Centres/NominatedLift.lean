import SectionConjecture.LogBound.JointPlan.Centres.RawBlocks

/-!
# Both raw blocks on the actual selected lift

Trmark 7–63 and trrank 200–227. Keep both chosen locations and
their full flags for the later comparison with the seed. The
selection test may impose an additional restriction on nominations.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags LiftPairing
open scoped Alphabet

/-- D10. The centre, locations and both full decompositions in the
nomination are the ones used to verify availability. -/
def NominatedLiftGoal : Prop :=
  ∀ {W I X O : FI} {h d R : ℕ} {b : CentralBand}
    (c a : WireSide W h d R b) (B : Scales.Band) (energy : ℝ)
    {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (P : LiftPairing (S := S) E K) (v : ℕ → K →+* ℂ)
    (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ) (i : ℕ) (x : P.Γ i)
    {H : Ranks.Hodge h d R} (A : HodgeData (systems W h d R I X O).shape H)
    (_ : A.jets.atPlace (place v i) ∧ OrdinaryAt B (u i) R A.jets.ordinary
      A.jets.ordinaryEquationColumn A.jets.embedding)
    (p : Location A false) (q : Location A true) (_ : p.inputScale = q.inputScale)
    (F : Extension p) (G : Extension q)
    (M N : WireSide.Matrices W I X O h d R)
    (Q Q' : WireSide.BlockBases (systems W h d R I X O))
    (hp : Q.Presents M) (hq : Q'.Presents N),
    let z : LiftMatrices W I X O h d R := ⟨H, A, M, N⟩
    Conversion F (z.mainDisplay c energy (w i)).activeBound →
    c.Blocks F (w i) M → a.Blocks G (w i) N →
    z.Valid c a energy (w i) (u i) (σ i) C n →
    ∃ t : z.Nomination c a B energy (w i) (u i),
      t.centres.main = p ∧ t.centres.arc = q ∧
      HEq t.centres.E F ∧ HEq t.centres.E' G ∧
      t.common = WireSide.BlockBases.raw hp ∧ t.arc = WireSide.BlockBases.raw hq ∧
      ∀ extra : ∀ j, P.Γ j → ∀ y : LiftMatrices W I X O h d R,
        y.Nomination c a B energy (w j) (u j) → Prop,
      extra i x z t →
      P.available c a v energy w u σ C n
        (P.centreTest c a B energy w u H (fun j l y => ∃ t', extra j l y t')) i x z

/-- D10, proved. The centre data is assembled directly from the given
locations and extensions, and both decompositions from the given block
bases, so all the identifications hold by reflexivity. The nomination is
fixed before the extra predicate, for which it is then the witness. -/
theorem nominatedLift : NominatedLiftGoal := by
  intro W I X O h d R b c a B energy S E K _ _ _ _ _ _ P v w u σ C n i x H A hA p q heq F G
    M N Q Q' hp hq z conv hM hN valid
  obtain ⟨place, ord⟩ := hA
  obtain ⟨mc, ⟨_, _, hc⟩, ec, dc⟩ := hM
  obtain ⟨ma, ⟨_, _, ha⟩, ea, da⟩ := hN
  let centres : z.CentresAt c a B energy (w i) (u i) :=
    ⟨ord, p, q, heq, F, G, conv,
      c.centralFlags A energy (w i) M mc hc ec dc,
      a.centralFlags A energy (w i) N ma ha ea da⟩
  exact ⟨centres.ofBlockBases hp hq, rfl, rfl, HEq.rfl, HEq.rfl, rfl, rfl,
    fun _ ht => ⟨place, valid, rfl, ⟨centres⟩, _, ht⟩⟩

end SectionConjecture.LogBound.JointPlan.Centres
