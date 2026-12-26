import SectionConjecture.LogBound.JointPlan.Centres.RetainedLift

/-!
# The nominated pair on a retained lift

Trmark 7–63 and trrank 293–360. Retain the extra witness on the same
two decompositions as the geometric calculation. The nomination is
fixed before distances, integral shifts and individual markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.LiftPairing

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open FlagInterpolation MarkedWires Restriction MeasuredFlags

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
  (c a : WireSide W h d R b) (B : Scales.Band) (energy : ℝ)
  {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
  [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  (P : LiftPairing (S := S) E K) (w u : ℕ → ℕ)
  (T : ∀ i, P.Γ i → Option (LiftMatrices W I X O h d R))
  (extra : ∀ i, P.Γ i → (z : LiftMatrices W I X O h d R) →
    z.Nomination c a B energy (w i) (u i) → Type*)

/-- One entry of the selected table. The extra data refer to the exact
nomination that supplies the locations, extensions and both raw blocks. -/
structure SelectedCentres (H : Ranks.Hodge h d R)
    (i : ℕ) (x : P.Γ i) (z : LiftMatrices W I X O h d R) where
  selected : T i x = some z
  hodge : z.H = H
  nomination : z.Nomination c a B energy (w i) (u i)
  witness : extra i x z nomination

variable {H : Ranks.Hodge h d R} {i : ℕ} {x : P.Γ i} {z : LiftMatrices W I X O h d R}

/-- Read one nomination from the dependent test retained by the table.
No other choice of centres is made when constructing either pair below. -/
def selectedCentres
    (hT : ∀ i x z, T i x = some z → P.centreTest c a B energy w u H
      (fun i x z => Nonempty (Σ q, extra i x z q)) i x z)
    (hz : T i x = some z) :
    P.SelectedCentres c a B energy w u T extra H i x z :=
  let s := P.nominated c a B energy w u T extra hT hz
  ⟨hz, (hT i x z hz).1, s.1, s.2⟩

namespace SelectedCentres

variable {c a B energy P w u T extra}
  [IsAlgClosed K] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E]
  (s : P.SelectedCentres c a B energy w u T extra H i x z)
  (v : ℕ → K →+* ℂ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ)
  (D : ∀ i, P.Γ i → Reference h d → ℝ)
  (torsion : ∀ i, (a.polynomial (w i)).c = 0)
  (m : ℕ → Request h d ⊕ Coeff h d R → c.source.forgotten.α → ℤ)
  (m' : ℕ → Request h d ⊕ Coeff h d R → a.source.forgotten.α → ℤ)

local notation "forms" => P.pairedPresentations c a energy v w u σ C n T D torsion m m'

/-- On the Hodge record of the lift all four geometric fields are
definitionally the ones used by `s.witness`. -/
def localPair
    (hv : z.data.jets.atPlace (place v i))
    (hvalid : z.Valid c a energy (w i) (u i) (σ i) C n)
    (hs : (forms).LiftsAt i x) : PairAt forms B u z.H i x :=
  P.pairAtOfCentres c a B energy v w u σ C n T D torsion m m'
    s.selected hv hvalid s.nomination.centres hs

/-- Use the common Hodge record required by the sampled profiles. -/
def pair
    (hv : z.data.jets.atPlace (place v i))
    (hvalid : z.Valid c a energy (w i) (u i) (σ i) C n)
    (hs : (forms).LiftsAt i x) : PairAt forms B u H i x :=
  cast (congrArg (fun J => PairAt forms B u J i x) s.hodge)
    (s.localPair v σ C n D torsion m m' hv hvalid hs)

/-- Transport to the common Hodge record preserves the jets, the two
locations and their extensions from the nomination carrying the witness. -/
theorem pair_spec
    (hv : z.data.jets.atPlace (place v i))
    (hvalid : z.Valid c a energy (w i) (u i) (σ i) C n)
    (hs : (forms).LiftsAt i x) :
    let p := s.pair v σ C n D torsion m m' hv hvalid hs
    let q := s.nomination.centres
    HEq p.data z.data ∧ HEq p.main q.main ∧ HEq p.arc q.arc ∧
      HEq p.commonExtension q.E ∧ HEq p.arcExtension q.E' := by
  have hH := s.hodge
  subst H
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end SelectedCentres
end
end SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
