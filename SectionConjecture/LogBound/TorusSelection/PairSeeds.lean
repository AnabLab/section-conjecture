import SectionConjecture.LogBound.GeneratingLine.PairOrigin
import SectionConjecture.LogBound.TorusSelection.SeedProducer

/-!
# The seed data on the final centre, from the pairs

Doubt 13 (#3672), step 4 of the split of `ordinary_seed_algebraic`. Trmark 153–209.
One seed per occurrence. At each occurrence `x`, step 2 (`detector_model_early`) gives an
origin `org x` on the first centre `B₀`, and over the rebased lift `onCentre cm x` on the final
centre `H` a pair `dd x : PairAt … (org x) (onCentre cm x) (extra x)` with `Everywhere`
(`TupleOrigin.common_centre_lifts`). The base ring of `onCentre cm x` is `H.ring`
definitionally, so:

* the lift ring, the lift and its section are those of `onCentre cm x` (`S`, `param`, `zero`);
* the moving line is the ordered line of the origin on that lift, and the line at `σ = 0`
  its image under the section, with the cusp `0`;
* the original hall, cage and base map are those of the pair's line model
  (`M.D.orderedHall …`, `M.line`, `M.D.incl`), and the frames are those of its diagonal system;
* the carrier is the formula, the face coordinates and the projections of the pair.

Three inputs remain named hypotheses here: the integrality of the diagonal systems (#4519),
the constants of the original halls (`const`), and the points of the original halls over the
fibre points (`points`, the third part of `SeedBase.Geo`).
-/

set_option autoImplicit false
-- The linter takes minutes on the large section context here.
set_option linter.unusedSectionVars false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.GeneratingLine SeedEstimates.GeneratingLine.TupleOrigin
open SeedEstimates.CircleSeed.GeometricTree
open scoped Polynomial

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {N₀ N : ℕ}
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra K ℂ]
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] {L₀ : IntermediateField K Ω}
  {B₀ : Centre U N₀ K L₀} {τ : Ω →+* ℂ} {σ : k →+* ℂ}
  [CharZero k] [IsAlgClosed k]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}
  {Λ : Type} [Finite Λ] {req : Λ → Ordinary.PairRequest Bt Ed}
  {org : Λ → TupleOrigin B₀.spreadChart (RingHom.id B₀.ring[X]) (Polynomial.evalRingHom 0)
    (τ.comp B₀.M.genericPoint)}
  {L : IntermediateField K ℂ} {H : Centre U N K L} (cm : Comparisons B₀ τ org H)
  (hz : ∀ a : k, (τ.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C a)) = σ a)
  {F : Λ → IntermediateField ℚ ℂ} [∀ x, FiniteDimensional ℚ (F x)]
  (le : ∀ x, (req x).Y.E ≤ F x)
  (P : ∀ x, Formula (pairedCentre (req x).Y.G (le x)) (pairedNormal (F x) (req x).Y.ι))
  (bb : ∀ x, Option (req x).Y.ι ⊕ Option (req x).Y.ι → B₀.ring[X])
  (s : Λ → Set B₀.ring) (t : Λ → Set B₀.ring[X]) (extra : ∀ x, Set (onCentre cm x).B)
  (dd : ∀ x, PairAt (req x).Y.B σ hz (bb x) (Empty.elim : Empty → B₀.ring) (s x) (t x) (P x)
    (org x) (onCentre cm x) (extra x))

/-- The moving line of an occurrence: the ordered line of its origin on the rebased lift. -/
abbrev pairLine (x : Λ) : PuncturedLineData (onCentre cm x).S :=
  (org x).order.line.map (onCentre cm x).incl

/-- The original hall of an occurrence: the ordered hall of its pair's line model. -/
abbrev pairHall (x : Λ) : Hall :=
  (dd x).M.D.orderedHall σ (onCentre cm x).point ((onCentre cm x).point_coeff σ hz)

/-- The moving line has the cusp `0`. -/
theorem pairLine_cusp (x : Λ) : (pairLine cm x).cusp :=
  PuncturedLineData.map_cusp _ _ (org x).order.cusp

/-- The holes of the line at `σ = 0` are the images of the holes of the moving line. -/
theorem pairLine_central (x : Λ) : (onCentre cm x).zero '' ((pairLine cm x).holes : Set _) =
    ((pairLine cm x).map (onCentre cm x).zero).holes := by
  ext y
  exact (Set.mem_image _ _ _).trans (PuncturedLineData.mem_map_iff _).symm

/-- The cage of the pair goes to the moving line under the base map. -/
theorem pairLine_eq (x : Λ) : (dd x).M.line.map (dd x).M.D.incl = pairLine cm x := by
  refine PuncturedLineData.ext (Finset.ext fun y => ?_) (dd x).M.aux_eq
  exact (PuncturedLineData.mem_map_iff _).trans ((Set.mem_image _ _ _).symm.trans
    ((Set.ext_iff.mp (dd x).M.holes_eq y).trans Finset.mem_coe))

variable (hint : ∀ x, (Diagonal.system (req x).Y.V (dd x).legs.left (dd x).legs.right).Integral)
  (const : ∀ x, ∀ e : (pairHall cm hz le P bb s t extra dd x).E, ∃ a : k, σ a = e ∧
    (dd x).M.D.incl (algebraMap (pairHall cm hz le P bb s t extra dd x).E
      (pairHall cm hz le P bb s t extra dd x).A e) =
      (onCentre cm x).param (Polynomial.C (H.spreadChart (MvPolynomial.C a))))

/-- **The seed data on the final centre**, one seed per occurrence (`kind := id`). -/
def pairSeeds : SeedBase H σ where
  Seed := Λ
  line x := (pairLine cm x).map (onCentre cm x).zero
  cusp _ := 0
  cusp_mem x := PuncturedLineData.map_cusp _ _ (pairLine_cusp cm x)
  T x := (onCentre cm x).S
  lift x := (onCentre cm x).param
  spec x := (onCentre cm x).zero
  etale x := (onCentre cm x).etale
  spec_lift x := (onCentre cm x).fixed
  Q x := pairLine cm x
  lifted _ := 0
  hole x := pairLine_cusp cm x
  central x := pairLine_central cm x
  cusp_eq _ := map_zero _
  J₀ x := pairHall cm hz le P bb s t extra dd x
  C₀ x := (dd x).M.line
  frames x := SeedFrames.ofIntegral (hint x)
  ψ x := (dd x).M.D.incl
  line_eq x := pairLine_eq cm hz le P bb s t extra dd x
  aux_eq _ := rfl
  const := const
  Λ := Λ
  kind := id

/-- One seed per occurrence. -/
theorem pairSeeds_kind_bijective :
    Function.Bijective (pairSeeds cm hz le P bb s t extra dd hint const).kind :=
  Function.bijective_id

/-- **The carrier of an occurrence**: the formula, the face coordinates and the projections
of its pair; the system of the seed is the diagonal system of the pair by definition. -/
def pairCarrying (x : Λ) :
    (pairSeeds cm hz le P bb s t extra dd hint const).Carrying x (req x) where
  F := F x
  hF := (dd x).field
  c := pairedCentre (req x).Y.G (le x)
  v := pairedNormal (F x) (req x).Y.ι
  formula := P x
  b := (dd x).u
  proj := (dd x).legs
  sys := rfl
  first := (dd x).first
  second := (dd x).second
  cusp := (dd x).zero
  lifted_zero := rfl
  cage_aux := (dd x).aux
  vl := rfl
  vr := rfl
  sl _ := rfl
  sr _ := rfl

/-- **The interface `Geo`** from the generating model of each pair, the holes of its cage, and
the points of the original halls over the fibre points. -/
theorem pairSeeds_geo
    (every : ∀ x, (dd x).legs.Everywhere (req x).Y.V.toArithmeticSystem)
    (points : ∀ x (u : H.Fibre), ∃ Q : (pairHall cm hz le P bb s t extra dd x).Pt,
      Q.toRingHom = σ.comp (u.toRingHom.comp ((onCentre cm x).zero.comp (dd x).M.D.incl))) :
    (pairSeeds cm hz le P bb s t extra dd hint const).Geo req
      (pairCarrying cm hz le P bb s t extra dd hint const) :=
  ⟨every, fun x => (dd x).large, points⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
