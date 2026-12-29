import SectionConjecture.LogBound.TorusSelection.SeedAlgebraic
import SectionConjecture.LogBound.SeedEstimates.RequestTower

/-!
# One seed for the complete ordered tensor of each code

Trmark 155–220. At the common centre the composite and the
individual detectors have different indices. Equip the line of
each composite with its whole arithmetic system, preserving the
given order and all projections of its ordered tuple.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

open SeedEstimates.GeneratingLine
open scoped Polynomial

open SeedEstimates SeedEstimates.RootedSweep MarkedCharts.HallFrames
open Transport
open SectionConjecture.LogBound.LegendreBlock

variable [CharZero k] [IsAlgClosed k]

/-- One complete ordered tensor, including all projections and the
two endpoints of its line. -/
structure CodeSeed {R : Type} [CommRing R] {g : ℕ} (σ : k →+* ℂ)
    (f₀ : MvPolynomial (Fin g) k →+* R) {O : VariationTuple}
    {I : Type} [Fintype I] [DecidableEq I] (V : TensorPresentation O I) where
  T : Type
  [ring : CommRing T]
  [domain : IsDomain T]
  lift : R[X] →+* T
  spec : T →+* R
  etale : lift.Etale
  fixed : spec.comp lift = Polynomial.evalRingHom 0
  Q : PuncturedLineData T
  hole : 0 ∈ Q.holes
  J : Hall
  C : Cage J
  ψ : J.A →+* T
  line_eq : C.map ψ = Q
  const : ∀ w : J.E, ∃ a : k, σ a = w ∧
    ψ (algebraMap J.E J.A w) = lift (Polynomial.C (f₀ (MvPolynomial.C a)))
  point : R →+* ℂ
  coeff : ∀ a : k, point (f₀ (MvPolynomial.C a)) = σ a
  anchor : J.a.toRingHom = point.comp (spec.comp ψ)
  F : IntermediateField ℚ ℂ
  c : TupleIndex O → F
  formula : Formula c (tupleJet O F)
  field : F ≤ J.E
  u : TupleIndex O → J.A
  legs : TupleProjections O C formula u field
  line : TupleLine C formula u legs.arm
  cusp : C.cusp
  large : C.large

attribute [instance] CodeSeed.ring CodeSeed.domain

set_option maxHeartbeats 400000 in
/-- Read the ordered line at the same replacement lift used for
the display. Chart descent preserves the entire tuple of projections. -/
def CodeSeed.ofTuple {E : Type} [CommRing E] {g : ℕ} {f₀ : MvPolynomial (Fin g) k →+* E}
    {z : E →+* ℂ} {hz : ∀ a, z (f₀ (MvPolynomial.C a)) = σ a}
    {F : IntermediateField ℚ ℂ} {O : VariationTuple}
    {I : Type} [Fintype I] [DecidableEq I] (V : TensorPresentation O I)
    {c : TupleIndex O → F} (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    {P : Formula c (tupleJet O F)} {w : TupleIndex O → E[X]}
    {o₀ : TupleOrigin f₀ (RingHom.id E[X]) (Polynomial.evalRingHom 0) z}
    {lft : o₀.Lift} {s : Set E} {t : Set E[X]} {extra : Set lft.B}
    (d₀ : TupleAt O σ hz (Empty.elim : Empty → E) w s t P o₀ lft extra)
    {f' : MvPolynomial (Fin g) k →+* lft.B} (hf : lft.base.comp f₀ = f') :
    CodeSeed σ f' V where
  T := lft.S
  lift := lft.param
  spec := lft.zero
  etale := lft.etale
  fixed := lft.fixed
  Q := o₀.order.line.map lft.incl
  hole := o₀.order.line.map_cusp lft.incl o₀.order.cusp
  J := d₀.M.D.orderedHall σ lft.point (lft.point_coeff σ hz)
  C := d₀.M.line
  ψ := d₀.M.D.incl
  line_eq := d₀.M.map_line
  const := lft.const_of_chart σ hz d₀.M hf
  point := lft.point
  coeff := by rw [← hf]; exact lft.point_coeff σ hz
  anchor := congrArg lft.point.comp d₀.M.D.toSpread_eq
  F := F
  c := c
  formula := P
  field := d₀.field
  u := d₀.u
  legs := d₀.legs
  line := d₀.tuple.line hc
  cusp := d₀.zero
  large := d₀.large

namespace CodeSeed

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {O₀ : VariationTuple}
    {V₀ : TensorPresentation O₀ I₀} (a : CodeSeed σ B.spreadChart V₀)
    {Z : Type} {x : Z → B.ring}
    (M : LineModel B.spreadChart a.lift a.spec a.Q 0 x)

set_option maxHeartbeats 400000 in
/-- The anchor used for the two systems of loops is obtained from
the generic point on the new model, even when its distinguished
marking is over a different lift of the coefficient field. Use the
mark of `M.D.orderedHall σ a.point a.coeff`. On evaluating at a ring
element, `M.D.toSpread_eq`, `a.anchor` and `hg` give the comparison.
It is useful to separate the evaluation identity at the level of
ring maps from the final equality of points. -/
theorem point_on_line {z : B.ring →+* ℂ} (hz : ∀ i : k,
    z (B.spreadChart (MvPolynomial.C i)) = σ i)
    (g : Hom (M.D.orderedHall σ z hz) a.J) (hg : M.D.incl.comp g.ψ = a.ψ) :
    ∃ y : (M.D.orderedHall σ z hz).Pt, g.pt y = a.J.a := by
  have anchor : (a.point.comp M.D.toSpread).comp g.ψ = a.J.a.toRingHom := by
    refine RingHom.ext fun t => ?_
    have section_eq : M.D.toSpread (g.ψ t) = a.spec (a.ψ t) :=
      (RingHom.congr_fun M.D.toSpread_eq (g.ψ t)).trans
        (congrArg a.spec (RingHom.congr_fun hg t))
    exact (congrArg a.point section_eq).trans (RingHom.congr_fun a.anchor t).symm
  exact ⟨(M.D.orderedHall σ a.point a.coeff).a, Sol.ext (RingHom.congr_fun anchor)⟩

variable {Λ : Type} [Finite Λ] {O : Λ → VariationTuple} {I : Λ → Type}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {V : ∀ j, TensorPresentation (O j) (I j)}
    (D : ∀ j, CodeSeed σ B.spreadChart (V j))

/-- The seed of each code is its entire tensor system. Each index
is retained once, even if several tensors use the same detector. -/
def base : SeedBase B σ where
  Seed := Λ
  line x := (D x).Q.map ((D x).spec)
  cusp _ := 0
  cusp_mem x := (D x).Q.map_cusp ((D x).spec) ((D x).hole)
  T x := (D x).T
  lift x := (D x).lift
  spec x := (D x).spec
  etale x := (D x).etale
  spec_lift x := (D x).fixed
  Q x := (D x).Q
  lifted _ := 0
  hole x := (D x).hole
  central x := by
    ext y
    exact (Set.mem_image _ _ _).trans (PuncturedLineData.mem_map_iff _).symm
  cusp_eq _ := map_zero _
  J₀ x := (D x).J
  C₀ x := (D x).C
  frames x := SeedFrames.ofIntegral (composite_integral (V x) (D x).legs.arm)
  ψ x := (D x).ψ
  line_eq x := (D x).line_eq
  aux_eq _ := rfl
  const x := (D x).const
  Λ := Λ
  kind := id

omit [CharZero k] [IsAlgClosed k] in
theorem full_seed (j : Λ) :
    (base D).frames j = SeedFrames.ofIntegral (composite_integral (V j) (D j).legs.arm) := rfl

end CodeSeed
end
end SectionConjecture.LogBound.TorusSelection.Coverage
