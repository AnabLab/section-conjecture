import SectionConjecture.LogBound.JointPlan.Centres.AdaptedNominations

/-!
# Keeping the adapted pair through selection

Trmark 7–63 and trrank 293–360. The physical inputs on a representative
use ordinary bases and two readings of the same jets. A dependent test
can keep all the geometry used to pass the test, including any data for
resetting later markings to these two centres.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.LiftPairing

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags Filter
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
  (c a : WireSide W h d R b) (B : Scales.Band) (energy : ℝ)
  {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
  [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  (P : LiftPairing (S := S) E K) (v : ℕ → K →+* ℂ)
  (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ)
  (H : Ranks.Hodge h d R)

/-- Data available before the two matrices are chosen. The coarsening
of the two price bounds will be the same at every lift. -/
structure BlockInput (I X O : FI) (i : ℕ) where
  data : HodgeData (systems W h d R I X O).shape H
  atPlace : data.jets.atPlace (place v i)
  ordinary : OrdinaryAt B (u i) R data.jets.ordinary data.jets.ordinaryEquationColumn
    data.jets.embedding
  main : Location data false
  arc : Location data true
  scales : main.inputScale = arc.inputScale
  F : Extension main
  G : Extension arc
  Q : WireSide.BlockBases (systems W h d R I X O)
  Q' : WireSide.BlockBases (systems W h d R I X O)
  left : Q.Readings c F
  right : Q'.Readings a G
  μ : W.α → ℝ
  ν : W.α → ℝ
  D : ℝ
  D' : ℝ
  conversion : Conversion F D
  first : Q.Frames c (w i) data false μ energy D (u i) (σ i) C n
  second : Q'.Frames a (w i) data true ν energy D' (u i) (σ i) C n
  reindex : c.source.forgotten.α ≃ a.source.forgotten.α
  weights : ∀ j, c.forgotten j = a.forgotten (reindex j)
  active : ∀ r, Module.finrank ℂ (c.forgottenTape Q.moving r) =
    Module.finrank ℂ (a.forgottenTape Q'.moving r)
  dormant : ∀ r, Module.finrank ℂ (c.forgottenTape Q.dormantMoving r) =
    Module.finrank ℂ (a.forgottenTape Q'.dormantMoving r)

variable {c a B energy v w u σ C n H}

/-- The two readings agree with the nomination, including both full
decompositions before restriction. Keep the kernel comparison on the
actual matrices even though validity only asks for lengths. -/
structure BlockInput.Matches {i : ℕ}
    (s : BlockInput c a B energy v w u σ C n H I X O i)
    (z : LiftMatrices W I X O h d R) (t : z.Nomination c a B energy (w i) (u i)) : Prop where
  data : HEq z.data s.data
  main : HEq t.centres.main s.main
  arc : HEq t.centres.arc s.arc
  extension : HEq t.centres.E s.F
  arcExtension : HEq t.centres.E' s.G
  first : s.Q.Presents z.common
  second : s.Q'.Presents z.arc
  common : t.common = WireSide.BlockBases.raw first
  other : t.arc = WireSide.BlockBases.raw second
  moving : z.common.moving = s.μ
  arcMoving : z.arc.moving = s.ν
  allowance : z.common.allowance = s.D
  arcAllowance : z.arc.allowance = s.D'
  kernel : c.sameKernel a (w i) z.common z.arc
  valid : z.Valid c a energy (w i) (u i) (σ i) (Display.activeConstant C b.radius)
    (Display.dormantPower b.radius n)

variable (extra : ∀ i, P.Γ i → (z : LiftMatrices W I X O h d R) →
    z.Nomination c a B energy (w i) (u i) → Type*)

/-- A fixed dependent test can retain a witness on the chosen
nomination. It suffices to verify this test for the adapted matrices
presented by the two given sets of bases. -/
theorem BlockInput.available (nom : Nominates) {i : ℕ} (x : P.Γ i)
    (hk : 2 ≤ u i) (hs : 1 / 2 ≤ σ i)
    (s : BlockInput c a B energy v w u σ C n H I X O i)
    (retain : ∀ z t, s.Matches z t → Nonempty (extra i x z t)) :
    ∃ z, P.available c a v energy w u σ (Display.activeConstant C b.radius)
      (Display.dormantPower b.radius n)
      (P.centreTest c a B energy w u H (fun j y l => Nonempty (Σ t, extra j y l t))) i x z := by
  obtain ⟨M, N, hp, hq, t, ht, ht', he, he', h₁, h₂, hμ, hν, hD, hD', ker, hav⟩ :=
    P.adapted_nomination v w u σ C n nom i x hk hs ⟨s.atPlace, s.ordinary⟩ s.scales
      s.conversion s.left s.right s.first s.second s.reindex s.weights s.active s.dormant
  let z := LiftMatrices.mk H s.data M N
  have hs : s.Matches z t :=
    ⟨HEq.rfl, heq_of_eq ht, heq_of_eq ht', he, he', hp, hq, h₁, h₂, hμ, hν, hD, hD', ker,
      (hav (fun _ _ _ _ => True) trivial).2.1⟩
  refine ⟨z, ?_⟩
  simpa only [nonempty_sigma] using
    hav (fun j y l q => Nonempty (extra j y l q)) (retain z t hs)

end SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
