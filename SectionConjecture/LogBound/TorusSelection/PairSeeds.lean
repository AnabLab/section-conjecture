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

Three inputs remain named hypotheses here: the integrality of the diagonal systems (`hint`; it
is `Diagonal.system_integral` of #4519 from `(req x).Y.V.Good`), the constants of the original
halls (`const`) and their points over the fibre points (`points`, the third part of
`SeedBase.Geo`). The last two follow from the general `MovingChart.orderedHall_const` and
`MovingChart.orderedHall_point` below with `onCentre_chart`.
-/

set_option autoImplicit false
-- The linter takes minutes on the large section context here.
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace SectionConjecture.LogBound.MarkedCharts.MovingChart

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {k E T : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing E] [CommRing T] [IsDomain T] {g : ℕ}
  {f : MvPolynomial (Fin g) k →+* E} {A : RationalChart f}
  {p : E[X] →+* T} {q : T →+* E} (D : MovingChart A p q)
  (σ : k →+* ℂ) (z : E →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)

/-- **The constants of the ordered hall** are those of `k` under `σ`: the hall field is the chart
field inside `ℂ`, and on constants the moving chart includes through `f` and `p`. -/
theorem orderedHall_const (e : (D.orderedHall σ z hz).E) :
    ∃ a : k, σ a = e ∧
      D.incl (algebraMap (D.orderedHall σ z hz).E (D.orderedHall σ z hz).A e) =
        p (Polynomial.C (f (MvPolynomial.C a))) := by
  let eq := IntermediateField.equivMap A.F σ.toRatAlgHom
  exact ⟨(eq.symm e : k), congrArg Subtype.val (eq.apply_symm_apply e),
    D.incl_fieldMap (eq.symm e)⟩

/-- **Points of the ordered hall** from maps `v` and `w` back to `k` that fix the constants
of the spread. -/
theorem orderedHall_point {R : Type} [CommRing R] (w : R →+* k) (v : T →+* R)
    (hw : ∀ a : k, w (v (p (Polynomial.C (f (MvPolynomial.C a))))) = a) :
    ∃ Q : (D.orderedHall σ z hz).Pt, Q.toRingHom = σ.comp (w.comp (v.comp D.incl)) := by
  refine ⟨⟨σ.comp (w.comp (v.comp D.incl)), fun e => ?_⟩, rfl⟩
  obtain ⟨a, ha, h⟩ := D.orderedHall_const σ z hz e
  change σ (w (v (D.incl
    (algebraMap (D.orderedHall σ z hz).E (D.orderedHall σ z hz).A e)))) = _
  rw [h, hw]
  exact ha

end SectionConjecture.LogBound.MarkedCharts.MovingChart

/-- A section of a parameter returns the constants. -/
theorem SectionConjecture.LogBound.TorusSelection.Coverage.zero_param_C {B S : Type}
    [CommRing B] [CommRing S] (zero : S →+* B) (param : B[X] →+* S)
    (h : zero.comp param = Polynomial.evalRingHom 0) (c : B) :
    zero (param (Polynomial.C c)) = c := by
  rw [← RingHom.comp_apply, h, Polynomial.coe_evalRingHom, Polynomial.eval_C]

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.GeneratingLine SeedEstimates.GeneratingLine.TupleOrigin
open SeedEstimates.CircleSeed.GeometricTree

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
noncomputable abbrev pairLine (x : Λ) : PuncturedLineData (onCentre cm x).S :=
  (org x).order.line.map (onCentre cm x).incl

/-- The original hall of an occurrence: the ordered hall of its pair's line model. -/
noncomputable abbrev pairHall (x : Λ) : Hall :=
  (dd x).M.D.orderedHall σ (onCentre cm x).point ((onCentre cm x).point_coeff σ hz)

/-- The moving line has the cusp `0`. -/
private theorem pairLine_cusp (x : Λ) : (pairLine cm x).cusp :=
  PuncturedLineData.map_cusp _ _ (org x).order.cusp

/-- The holes of the line at `σ = 0` are the images of the holes of the moving line. -/
private theorem pairLine_central (x : Λ) :
    (onCentre cm x).zero '' ((pairLine cm x).holes : Set _) =
      ((pairLine cm x).map (onCentre cm x).zero).holes := by
  ext y
  exact (Set.mem_image _ _ _).trans (PuncturedLineData.mem_map_iff _).symm

/-- The cage of the pair goes to the moving line under the base map. -/
private theorem pairLine_eq (x : Λ) : (dd x).M.line.map (dd x).M.D.incl = pairLine cm x := by
  refine PuncturedLineData.ext (Finset.ext fun y => ?_) (dd x).M.aux_eq
  exact (PuncturedLineData.mem_map_iff _).trans ((Set.mem_image _ _ _).symm.trans
    ((Set.ext_iff.mp (dd x).M.holes_eq y).trans Finset.mem_coe))

/-! The proof fields of `pairSeeds` and `pairCarrying` are separate private theorems, so that only
their names enter the definitions (no auxiliary public theorems over the long context). -/

private theorem ps_domain (x : Λ) : IsDomain (onCentre cm x).S := inferInstance

private theorem ps_cusp_mem (x : Λ) :
    (0 : (onCentre cm x).B) ∈ ((pairLine cm x).map (onCentre cm x).zero).holes :=
  PuncturedLineData.map_cusp _ _ (pairLine_cusp cm x)

private theorem ps_etale (x : Λ) : (onCentre cm x).param.Etale := (onCentre cm x).etale

private theorem ps_spec_lift (x : Λ) :
    (onCentre cm x).zero.comp (onCentre cm x).param = Polynomial.evalRingHom 0 :=
  (onCentre cm x).fixed

private theorem ps_cusp_eq (x : Λ) : (onCentre cm x).zero 0 = 0 := map_zero _

private theorem ps_aux_eq (x : Λ) :
    (onCentre cm x).zero (pairLine cm x).aux = ((pairLine cm x).map (onCentre cm x).zero).aux :=
  rfl

variable (hint : ∀ x, (Diagonal.system (req x).Y.V (dd x).legs.left (dd x).legs.right).Integral)

variable (const : ∀ x, ∀ e : (pairHall cm hz le P bb s t extra dd x).E, ∃ a : k, σ a = e ∧
    (dd x).M.D.incl (algebraMap (pairHall cm hz le P bb s t extra dd x).E
      (pairHall cm hz le P bb s t extra dd x).A e) =
      (onCentre cm x).param (Polynomial.C (H.spreadChart (MvPolynomial.C a))))

/-- **The seed data on the final centre**, one seed per occurrence (`kind := id`). -/
noncomputable def pairSeeds : SeedBase H σ where
  Seed := Λ
  line x := (pairLine cm x).map (onCentre cm x).zero
  cusp _ := 0
  cusp_mem := ps_cusp_mem cm
  T x := (onCentre cm x).S
  domain := ps_domain cm
  lift x := (onCentre cm x).param
  spec x := (onCentre cm x).zero
  etale := ps_etale cm
  spec_lift := ps_spec_lift cm
  Q x := pairLine cm x
  lifted _ := 0
  hole := pairLine_cusp cm
  central := pairLine_central cm
  cusp_eq := ps_cusp_eq cm
  J₀ x := pairHall cm hz le P bb s t extra dd x
  C₀ x := (dd x).M.line
  frames x := SeedFrames.ofIntegral (hint x)
  ψ x := (dd x).M.D.incl
  line_eq := pairLine_eq cm hz le P bb s t extra dd
  aux_eq := ps_aux_eq cm
  const := const
  Λ := Λ
  kind := id

/-- One seed per occurrence. -/
theorem pairSeeds_kind_bijective :
    Function.Bijective (pairSeeds cm hz le P bb s t extra dd hint const).kind :=
  Function.bijective_id

private theorem pc_field (x : Λ) : F x ≤ (pairHall cm hz le P bb s t extra dd x).E :=
  (dd x).field

private theorem pc_sys (x : Λ) :
    (pairSeeds cm hz le P bb s t extra dd hint const).systemOf x =
      ⟨(req x).n.α × (req x).n.α, inferInstance, inferInstance,
        Diagonal.system (req x).Y.V (dd x).legs.left (dd x).legs.right⟩ :=
  rfl

private theorem pc_first (x : Λ) : (dd x).u (.inl none) = 0 := (dd x).first

private theorem pc_second (x : Λ) : (dd x).u (.inr none) = 0 := (dd x).second

private theorem pc_cusp (x : Λ) : (dd x).M.line.cusp := (dd x).zero

private theorem pc_aux (x : Λ) : (dd x).M.line.aux = 1 := (dd x).aux

private theorem pc_vl (x : Λ) :
    pairedNormal (F x) (req x).Y.ι (.inl none) = 1 := rfl

private theorem pc_vr (x : Λ) :
    pairedNormal (F x) (req x).Y.ι (.inr none) = 1 := rfl

private theorem pc_sl (x : Λ) :
    ∀ i, pairedNormal (F x) (req x).Y.ι (.inl (some i)) = 0 := fun _ => rfl

private theorem pc_sr (x : Λ) :
    ∀ i, pairedNormal (F x) (req x).Y.ι (.inr (some i)) = 0 := fun _ => rfl

private theorem pc_lifted (x : Λ) :
    (pairSeeds cm hz le P bb s t extra dd hint const).lifted x = (0 : (onCentre cm x).S) :=
  rfl

/-- **The carrier of an occurrence**: the formula, the face coordinates and the projections
of its pair; the system of the seed is the diagonal system of the pair by definition. -/
noncomputable def pairCarrying (x : Λ) :
    (pairSeeds cm hz le P bb s t extra dd hint const).Carrying x (req x) where
  F := F x
  hF := pc_field cm hz le P bb s t extra dd x
  c := pairedCentre (req x).Y.G (le x)
  v := pairedNormal (F x) (req x).Y.ι
  formula := P x
  b := (dd x).u
  proj := (dd x).legs
  sys := pc_sys cm hz le P bb s t extra dd hint const x
  first := pc_first cm hz le P bb s t extra dd x
  second := pc_second cm hz le P bb s t extra dd x
  cusp := pc_cusp cm hz le P bb s t extra dd x
  lifted_zero := pc_lifted cm hz le P bb s t extra dd hint const x
  cage_aux := pc_aux cm hz le P bb s t extra dd x
  vl := pc_vl x
  vr := pc_vr x
  sl := pc_sl x
  sr := pc_sr x

/-- **The interface `Geo`** from the generating model of each pair, the holes of its cage, and
the points of the original halls over the fibre points. -/
theorem pairSeeds_geo (every : ∀ x, (dd x).legs.Everywhere (req x).Y.V.toArithmeticSystem)
    (points : ∀ x (u : H.Fibre), ∃ Q : (pairHall cm hz le P bb s t extra dd x).Pt,
      Q.toRingHom = σ.comp (u.toRingHom.comp ((onCentre cm x).zero.comp (dd x).M.D.incl))) :
    (pairSeeds cm hz le P bb s t extra dd hint const).Geo req
      (pairCarrying cm hz le P bb s t extra dd hint const) :=
  ⟨every, fun x => (dd x).large, points⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
