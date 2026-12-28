import SectionConjecture.LogBound.JointPlan.Centres.PairedBounds

/-!
# Retaining the adapted flags on each nominated lift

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
def Nominates : Prop :=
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

namespace LiftPairing

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
  {c a : WireSide W h d R b} {B : Scales.Band} {energy : ℝ}
  {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
  [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  (P : LiftPairing (S := S) E K) (v : ℕ → K →+* ℂ)
  (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ)
  {H : Ranks.Hodge h d R} {A : HodgeData (systems W h d R I X O).shape H}
  {p : Location A false} {q : Location A true} {F : Extension p} {G : Extension q}
  {Q Q' : WireSide.BlockBases (systems W h d R I X O)}
  {μ ν : W.α → ℝ} {D D' : ℝ}

/-- At a given representative choose both matrices and the full
decompositions at once. The extra test may be chosen after the
nomination, with access to both moving markers, the common conversion
and the exact original locations and extensions. -/
theorem adapted_nomination (nom : Nominates) (i : ℕ) (x : P.Γ i)
    (hk : 2 ≤ u i) (hs : 1 / 2 ≤ σ i)
    (hA : A.jets.atPlace (place v i) ∧ OrdinaryAt B (u i) R A.jets.ordinary
      A.jets.ordinaryEquationColumn A.jets.embedding)
    (hscale : p.inputScale = q.inputScale)
    (hF : Conversion F D) (main : Q.Readings c F) (arc : Q'.Readings a G)
    (left : Q.Frames c (w i) A false μ energy D (u i) (σ i) C n)
    (right : Q'.Frames a (w i) A true ν energy D' (u i) (σ i) C n)
    (e : c.source.forgotten.α ≃ a.source.forgotten.α)
    (hm : ∀ j, c.forgotten j = a.forgotten (e j))
    (hf : ∀ r, Module.finrank ℂ (c.forgottenTape Q.moving r) =
      Module.finrank ℂ (a.forgottenTape Q'.moving r))
    (hg : ∀ r, Module.finrank ℂ (c.forgottenTape Q.dormantMoving r) =
      Module.finrank ℂ (a.forgottenTape Q'.dormantMoving r)) :
    ∃ (M N : WireSide.Matrices W I X O h d R) (hp : Q.Presents M) (hq : Q'.Presents N),
      let z := LiftMatrices.mk H A M N
      ∃ t : z.Nomination c a B energy (w i) (u i),
        t.centres.main = p ∧ t.centres.arc = q ∧ HEq t.centres.E F ∧ HEq t.centres.E' G ∧
        t.common = WireSide.BlockBases.raw hp ∧ t.arc = WireSide.BlockBases.raw hq ∧
        M.moving = μ ∧ N.moving = ν ∧ M.allowance = D ∧ N.allowance = D' ∧
        c.sameKernel a (w i) M N ∧
        ∀ extra : ∀ j, P.Γ j → ∀ y : LiftMatrices W I X O h d R,
          y.Nomination c a B energy (w j) (u j) → Prop,
        extra i x z t →
        P.available c a v energy w u σ (Display.activeConstant C b.radius)
          (Display.dormantPower b.radius n)
          (P.centreTest c a B energy w u H (fun j l y => ∃ t', extra j l y t')) i x z := by
  obtain ⟨M, N, hp, hq, hμ, hν, hD, hD', _, _, hconv, hc, ha, ker, valid⟩ :=
    WireSide.BlockBases.paired_conversion hk hs main arc left right hF e hm hf hg
  obtain ⟨t, ht, ht', he, he', h₁, h₂, hv⟩ :=
    nom c a B energy P v w u σ _ _ i x A hA p q hscale F G M N Q Q' hp hq hconv hc ha valid
  exact ⟨M, N, hp, hq, t, ht, ht', he, he', h₁, h₂, hμ, hν, hD, hD', ker, hv⟩

end LiftPairing
end SectionConjecture.LogBound.JointPlan.Centres
