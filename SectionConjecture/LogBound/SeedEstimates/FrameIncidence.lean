import SectionConjecture.LogBound.SeedEstimates.TicketFrames

/-!
# Reading the intermediate incidences in ticket frames

Trmark 194–211, 299–318. Use each actual change on both adjacent
arrows. The reference matrix is cleared in the integral realization
before reduction, including at an image or an inverse image.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Grid DigitWindows M5 OrdinaryTree LeafSeat Transport
open scoped LaurentSeries Grid Alphabet

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ} {i : FI}
    {X : P → PointComparison i}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ i}

/-- Compare a physical incidence at both of its ends. -/
def inFrames {L : Region} {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    (target : GL j (Word L))
    (M : Matrix j i (Word L)) (source : GL i (Word L)) : Matrix j i (Word L) :=
  target.val * M * (source⁻¹).val

omit [Tangent.Current] in
/-- Successive changes act in the same order at the two ends. -/
theorem inFrames_mul {L : Region} {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (g h : GL B (Word L)) (M : Matrix B A (Word L))
    (u v : GL A (Word L)) :
    inFrames g (inFrames h M v) u = inFrames (g * h) M (u * v) := by
  simp only [inFrames, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

omit [Tangent.Current] in
/-- On a nonempty band even two independent changes carry the identity
incidence on a rank-two object to a nonzero matrix. -/
theorem inFrames_one_ne_zero {L : Region} (hL : 0 < L.len)
    (g h : GL (Fin 2) (Word L)) : inFrames g 1 h ≠ 0 := by
  let : Nontrivial (Word L) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hL.ne').ne'
  rw [inFrames, Matrix.mul_one]
  exact (g * h⁻¹).ne_zero

/-- One word matrix for each directed edge, in occurrence order. -/
def Plan.EdgeWords (p : Plan φ i X F) (L : Region) : Type := by
  induction p with
  | fuel _ => exact Unit
  | plus _ _ left right => exact left × right
  | @map i j _ _ _ _ _ _ _ child | @comap i j _ _ _ _ _ _ _ child =>
    exact child × Matrix j i (Word L)

/-- At the reference ticket use the raw matrices. At every other ticket
apply the prescribed coordinate changes at both ends of each incidence. -/
def Plan.readEdges (p : Plan φ i X F) (L : Region) (applyChanges : Bool) :
    p.TicketFrames L → p.EdgeWords L := by
  induction p with
  | fuel _ => exact fun _ => ()
  | plus _ _ left right => exact fun z => (left z.1, right z.2)
  | map a _ _ _ child =>
    exact fun z => (child z.1,
      if applyChanges then inFrames z.2.1 z.2.2 (a.topChange L z.1) else z.2.2)
  | comap a _ _ _ child =>
    exact fun z => (child z.1,
      if applyChanges then inFrames (a.topChange L z.1) z.2.2 z.2.1 else z.2.2)

/-- The reference matrices for the integral realization. -/
def Plan.integralWords (p : Plan φ i X F) (L : Region) : p.EdgeWords L := by
  induction p with
  | fuel _ => exact ()
  | plus _ _ left right => exact (left, right)
  | map a f hf rank child =>
    exact (child, dropZ L
      (f.framed (a.basis (fun _ => 1)) ((a.map f hf rank).basis (fun _ => 1))).cleared.val)
  | comap a f hf rank child =>
    exact (child, dropZ L
      (f.framed ((a.comap f hf rank).basis (fun _ => 1)) (a.basis (fun _ => 1))).cleared.val)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
