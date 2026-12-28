import SectionConjecture.LogBound.TorusSelection.SeedFaces

/-!
# The ordered seeds on a common centre

Trmark 153–209 and [M] 4880–4888, 6262–6275. For one request, read the two
projections and the equations of the faces on its replacement lift. Keep the
ring of coefficients abstract in `OrderedSeed`. This lets the common centre
enter once per pair, before the framed systems and their carriers are built.
The application to the full list of requests is in `SeedProducer`.
-/

set_option autoImplicit false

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

end SectionConjecture.LogBound.MarkedCharts.MovingChart

namespace SectionConjecture.LogBound.MarkedCharts.LineModel

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

variable {k E T J : Type} [Field k] [CharZero k] [CommRing E] [CommRing T] {g : ℕ}
  {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* T} {q : T →+* E}
  {N : PuncturedLineData T} {c : T} {w : J → E}

/-- The line of a line model maps onto the prescribed moving line. -/
theorem map_line (M : LineModel f p q N c w) : M.line.map M.D.incl = N := by
  refine PuncturedLineData.ext (Finset.coe_injective ?_) M.aux_eq
  refine (Set.ext fun y => ?_).trans M.holes_eq
  exact (PuncturedLineData.mem_map_iff _).trans (Set.mem_image _ _ _).symm

end SectionConjecture.LogBound.MarkedCharts.LineModel

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open MarkedCharts OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

variable {k E R T : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] [CommRing T] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E}
    {p : E[X] →+* R} {q : R →+* E} {z : E →+* ℂ}
    {j : R →+* T} {y : T →+* ℂ} {J : Type}
    (L : LiftedBase f p q z j y)
    (σ : k →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)
    {N : PuncturedLineData T} {w : J → E}

/-- **The constants of the ordered hall of a line model** over a lifted base, read through a
chart `f'` of the lifted base: those of `k` under `σ` (`MovingChart.orderedHall_const`). -/
theorem LiftedBase.const_of_chart
    (M : LineModel (L.base.comp f) L.param L.zero (N.map L.incl) 0 (L.base ∘ w))
    {f' : MvPolynomial (Fin g) k →+* L.B} (hf : L.base.comp f = f')
    (v : (M.D.orderedHall σ L.point (L.point_coeff σ hz)).E) :
    ∃ a : k, σ a = v ∧
      M.D.incl (algebraMap (M.D.orderedHall σ L.point (L.point_coeff σ hz)).E
        (M.D.orderedHall σ L.point (L.point_coeff σ hz)).A v) =
        L.param (Polynomial.C (f' (MvPolynomial.C a))) := by
  subst hf
  exact M.D.orderedHall_const σ L.point (L.point_coeff σ hz) v

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine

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

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

omit [Tangent.Current] in
/-- The holes of a mapped punctured line are the image of the holes. -/
private theorem holesImage {R T : Type} [CommRing R] [CommRing T]
    (C : PuncturedLineData R) (g : R →+* T) :
    g '' (C.holes : Set R) = ((C.map g).holes : Set T) := by
  ext y
  exact (Set.mem_image _ _ _).trans (PuncturedLineData.mem_map_iff _).symm

/-- The ordered line and its two projections over a single coefficient ring.
Keep the coefficient ring as a parameter so that changing to the common
centre requires just one comparison of the base rings. -/
structure OrderedSeed {R : Type} [CommRing R] {g : ℕ} (σ : k →+* ℂ)
    (f₀ : MvPolynomial (Fin g) k →+* R) (δ : Ed.1.A →+* R)
    (r : Ordinary.PairRequest Bt Ed) where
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
  F : IntermediateField ℚ ℂ
  le : r.Y.E ≤ F
  P : Formula (pairedCentre r.Y.G le) (pairedNormal F r.Y.ι)
  field : F ≤ J.E
  u : Option r.Y.ι ⊕ Option r.Y.ι → J.A
  legs : Projections r.Y.B C P u field
  first : u (.inl none) = 0
  second : u (.inr none) = 0
  cusp : C.cusp
  aux : C.aux = 1
  large : C.large
  every : legs.Everywhere r.Y.V.toArithmeticSystem
  axis : ψ (legs.baseLeft.ψ (r.Y.B.face.X r.axis)) =
    lift (Polynomial.C (r.chain.restrict δ (r.f.ψ (r.w.j.ψ (r.Y.B.face.X r.axis)))) +
      Polynomial.X * Polynomial.C (r.chain.restrict δ r.slope))
  same : ∀ i, i ≠ r.axis → ψ (legs.baseLeft.ψ (r.Y.B.face.X i)) =
    lift (Polynomial.C (r.chain.restrict δ (r.f.ψ (r.w.j.ψ (r.Y.B.face.X i)))))
  right : ∀ i, ψ (legs.baseRight.ψ (r.Y.B.face.X i)) =
    lift (Polynomial.C (r.chain.restrict δ (r.f.ψ (r.w.j.ψ (r.Y.B.face.X i)))))

attribute [instance] OrderedSeed.ring OrderedSeed.domain

/-- Read the fields before specializing the lift to the common centre. -/
def OrderedSeed.ofPair {E : Type} [CommRing E] {g : ℕ} {f₀ : MvPolynomial (Fin g) k →+* E}
    {z : E →+* ℂ} {hz : ∀ a, z (f₀ (MvPolynomial.C a)) = σ a}
    (r : Ordinary.PairRequest Bt Ed) (δ : Ed.1.A →+* E)
    {F : IntermediateField ℚ ℂ} {le : r.Y.E ≤ F}
    {P : Formula (pairedCentre r.Y.G le) (pairedNormal F r.Y.ι)}
    {o₀ : TupleOrigin f₀ (RingHom.id E[X]) (Polynomial.evalRingHom 0) z}
    {lft : o₀.Lift} {s : Set E} {t : Set E[X]} {extra : Set lft.B}
    (d₀ : PairAt r.Y.B σ hz
      (detectorPair (r.w.j.comp r.f) (r.chain.restrict δ) r.axis r.slope (RingHom.id _))
      (Empty.elim : Empty → E) s t P o₀ lft extra)
    (hev : d₀.legs.Everywhere r.Y.V.toArithmeticSystem)
    {f' : MvPolynomial (Fin g) k →+* lft.B} (hf : lft.base.comp f₀ = f') :
    OrderedSeed σ f' (lft.base.comp δ) r where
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
  F := F
  le := le
  P := P
  field := d₀.field
  u := d₀.u
  legs := d₀.legs
  first := d₀.first
  second := d₀.second
  cusp := d₀.zero
  aux := d₀.aux
  large := d₀.large
  every := hev
  axis := (detector_faces r δ d₀).1
  same := (detector_faces r δ d₀).2.1
  right := (detector_faces r δ d₀).2.2

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K] in
set_option maxHeartbeats 600000 in
/-- Build the seed and its carrier together while the halls and cages are parameters.
In particular both sides of the system comparison are over the same abstract cage. -/
theorem SeedBase.of_ordered_lines {Λ : Type} [Finite Λ] (req : Λ → Ordinary.PairRequest Bt Ed)
    (δ : Ed.1.A →+* B.ring) (ρ : B.ring →+* ℂ) (hinj : Function.Injective ρ)
    (hc : ∀ a, ρ (B.spreadChart (MvPolynomial.C a)) = σ a)
    (hd : ρ.comp δ = (Ed.1 : Hall).a.toRingHom)
    (D : ∀ x, OrderedSeed σ B.spreadChart δ (req x)) :
    ∃ (S : SeedBase B σ) (occ : S.Λ ≃ Λ)
      (carr : ∀ x, S.Carrying (S.kind x) (req (occ x))),
        Function.Bijective S.kind ∧ S.Central (req ∘ occ) carr δ ∧ S.Geo (req ∘ occ) carr := by
  classical
  have hint := fun x => Diagonal.system_integral (req x).selected.period_good
    (D x).legs.left (D x).legs.right
  let S : SeedBase B σ := {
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
    central x := holesImage ((D x).Q) ((D x).spec)
    cusp_eq _ := map_zero _
    J₀ x := (D x).J
    C₀ x := (D x).C
    frames x := SeedFrames.ofIntegral (hint x)
    ψ x := (D x).ψ
    line_eq x := (D x).line_eq
    aux_eq _ := rfl
    const x := (D x).const
    Λ := Λ
    kind := id }
  let carr : ∀ x : Λ, S.Carrying x (req x) := fun x => {
    F := (D x).F
    hF := (D x).field
    c := pairedCentre (req x).Y.G ((D x).le)
    v := pairedNormal ((D x).F) (req x).Y.ι
    formula := (D x).P
    b := (D x).u
    proj := (D x).legs
    sys := rfl
    first := (D x).first
    second := (D x).second
    cusp := (D x).cusp
    lifted_zero := rfl
    cage_aux := (D x).aux
    vl := rfl
    vr := rfl
    sl _ := rfl
    sr _ := rfl }
  refine ⟨S, Equiv.refl Λ, carr, Function.bijective_id, ?_, ?_⟩
  · exact S.central_of_faces req carr δ
      (fun x => S.face_constants (req x) (carr x) δ ρ hinj hc hd)
      (fun x => (D x).axis) (fun x => (D x).same) (fun x => (D x).right)
  · exact ⟨fun x => (D x).every, fun x => (D x).large, S.exists_point⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
