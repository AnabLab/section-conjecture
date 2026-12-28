import SectionConjecture.LogBound.TorusSelection.SeedFaces

/-!
# The algebraic seed data on one final centre

Doubt 13 (#3672), step 6 of the split of `ordinary_seed_algebraic` (comment 8138153287), Trmark
153–209, [M] 4880–4888 and 6262–6275. Order the requested pairs over the first centre
(`first_origins`), choose the final centre with all the lifts (`TupleOrigin.common_centre_lifts`),
extend the desk evaluation through the comparison (`Spread.Model.compare_top`), and read the
seeds, carriers and the central comparison on the same pairs (`PairAt`). Each occurrence is its
own seed (`kind := id`).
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

variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

omit [Tangent.Current] in
/-- The holes of a mapped punctured line are the image of the holes. -/
private theorem holesImage {R T : Type} [CommRing R] [CommRing T]
    (C : PuncturedLineData R) (g : R →+* T) :
    g '' (C.holes : Set R) = ((C.map g).holes : Set T) := by
  ext y
  exact (Set.mem_image _ _ _).trans (PuncturedLineData.mem_map_iff _).symm

/- Keep the single-request construction independent of the centre and of the
indexing of the family. In particular both constants and face equations below
are checked over the very ring of the abstract lift. -/
private structure SeedPiece {g : ℕ} {R : Type} [CommRing R]
    (chart : MvPolynomial (Fin g) k →+* R) (σ : k →+* ℂ)
    (r : Ordinary.PairRequest Bt Ed) (δ : Ed.1.A →+* R) where
  T : Type
  [ring : CommRing T]
  [domain : IsDomain T]
  lift : R[X] →+* T
  spec : T →+* R
  etale : lift.Etale
  fixed : spec.comp lift = Polynomial.evalRingHom 0
  Q : PuncturedLineData T
  hole : Q.cusp
  J : Hall
  cage : Cage J
  ψ : J.A →+* T
  line_eq : cage.map ψ = Q
  const : ∀ v : J.E, ∃ a : k, σ a = v ∧
    ψ (algebraMap J.E J.A v) = lift (Polynomial.C (chart (MvPolynomial.C a)))
  F : IntermediateField ℚ ℂ
  hF : F ≤ J.E
  centre : Option r.Y.ι ⊕ Option r.Y.ι → F
  formula : Formula centre (pairedNormal F r.Y.ι)
  b : Option r.Y.ι ⊕ Option r.Y.ι → J.A
  proj : Projections r.Y.B cage formula b hF
  first : b (.inl none) = 0
  second : b (.inr none) = 0
  cusp : cage.cusp
  large : cage.large
  aux : cage.aux = 1
  everywhere : proj.Everywhere r.Y.V.toArithmeticSystem
  faces :
    let α := r.chain.restrict δ
    let y := fun j => α (r.f.ψ (r.w.j.ψ (r.Y.B.face.X j)))
    (ψ (proj.baseLeft.ψ (r.Y.B.face.X r.axis)) =
      lift (Polynomial.C (y r.axis) + Polynomial.X * Polynomial.C (α r.slope))) ∧
    (∀ j, j ≠ r.axis → ψ (proj.baseLeft.ψ (r.Y.B.face.X j)) = lift (Polynomial.C (y j))) ∧
    ∀ j, ψ (proj.baseRight.ψ (r.Y.B.face.X j)) = lift (Polynomial.C (y j))

attribute [local instance] SeedPiece.ring SeedPiece.domain

open scoped Classical in
set_option maxHeartbeats 400000 in
private def pieceOfPair [CharZero k] [IsAlgClosed k]
    {E : Type} [CommRing E] {g : ℕ} {f₀ : MvPolynomial (Fin g) k →+* E}
    {z : E →+* ℂ} {hz : ∀ a, z (f₀ (MvPolynomial.C a)) = σ a}
    (r : Ordinary.PairRequest Bt Ed) (δ : Ed.1.A →+* E)
    {F : IntermediateField ℚ ℂ} {c : Option r.Y.ι ⊕ Option r.Y.ι → F}
    {P : Formula c (pairedNormal F r.Y.ι)}
    {o₀ : TupleOrigin f₀ (RingHom.id E[X]) (Polynomial.evalRingHom 0) z}
    {lft : o₀.Lift} {s : Set E} {t : Set E[X]} {extra : Set lft.B}
    (u : PairAt r.Y.B σ hz
      (detectorPair (r.w.j.comp r.f) (r.chain.restrict δ) r.axis r.slope (RingHom.id _))
      (Empty.elim : Empty → E) s t P o₀ lft extra)
    (ev : u.legs.Everywhere r.Y.V.toArithmeticSystem)
    {chart : MvPolynomial (Fin g) k →+* lft.B} (hc : lft.base.comp f₀ = chart) :
    SeedPiece chart σ r (lft.base.comp δ) where
  T := lft.S
  lift := lft.param
  spec := lft.zero
  etale := lft.etale
  fixed := lft.fixed
  Q := o₀.order.line.map lft.incl
  hole := o₀.order.line.map_cusp lft.incl o₀.order.cusp
  J := u.M.D.orderedHall σ lft.point (lft.point_coeff σ hz)
  cage := u.M.line
  ψ := u.M.D.incl
  line_eq := u.M.map_line
  const := LiftedBase.const_of_chart lft σ hz u.M hc
  F := F
  hF := u.field
  centre := c
  formula := P
  b := u.u
  proj := u.legs
  first := u.first
  second := u.second
  cusp := u.zero
  large := u.large
  aux := u.aux
  everywhere := ev
  faces := detector_faces r δ u

section

variable {Λ : Type} [Finite Λ] (req : Λ → Ordinary.PairRequest Bt Ed)
    (δ : Ed.1.A →+* B.ring)
    (data : ∀ x, SeedPiece B.spreadChart σ (req x) δ)

set_option maxHeartbeats 400000 in
private def baseOfPieces : SeedBase B σ where
  Seed := Λ
  line x := (data x).Q.map (data x).spec
  cusp _ := 0
  cusp_mem x := (data x).Q.map_cusp (data x).spec (data x).hole
  T x := (data x).T
  lift x := (data x).lift
  spec x := (data x).spec
  etale x := (data x).etale
  spec_lift x := (data x).fixed
  Q x := (data x).Q
  lifted _ := 0
  hole x := (data x).hole
  central x := holesImage (data x).Q (data x).spec
  cusp_eq _ := map_zero _
  J₀ x := (data x).J
  C₀ x := (data x).cage
  frames x := SeedFrames.ofIntegral (Diagonal.system_integral (req x).selected.period_good
    (data x).proj.left (data x).proj.right)
  ψ x := (data x).ψ
  line_eq x := (data x).line_eq
  aux_eq _ := rfl
  const x := (data x).const
  Λ := Λ
  kind := id

set_option maxHeartbeats 400000 in
private def carrierOfPieces (x : Λ) :
    (baseOfPieces (B := B) (σ := σ) req δ data).Carrying x (req x) where
  F := (data x).F
  hF := (data x).hF
  c := (data x).centre
  v := pairedNormal (data x).F (req x).Y.ι
  formula := (data x).formula
  b := (data x).b
  proj := (data x).proj
  sys := rfl
  first := (data x).first
  second := (data x).second
  cusp := (data x).cusp
  lifted_zero := rfl
  cage_aux := (data x).aux
  vl := rfl
  vr := rfl
  sl _ := rfl
  sr _ := rfl

set_option maxHeartbeats 400000 in
include data in
private theorem assemblePieces
    (ρ : B.ring →+* ℂ) (hinj : Function.Injective ρ)
    (hc : ∀ a, ρ (B.spreadChart (MvPolynomial.C a)) = σ a)
    (hd : ρ.comp δ = (Ed.1 : Hall).a.toRingHom) :
    ∃ (S : SeedBase B σ) (occ : S.Λ ≃ Λ)
      (carr : ∀ x, S.Carrying (S.kind x) (req (occ x))),
      Function.Bijective S.kind ∧ S.Central (req ∘ occ) carr δ ∧ S.Geo (req ∘ occ) carr := by
  let S := baseOfPieces (B := B) (σ := σ) req δ data
  let carr := carrierOfPieces (B := B) (σ := σ) req δ data
  refine ⟨S, Equiv.refl Λ, carr, Function.bijective_id, ?_, ?_⟩
  · exact S.central_of_faces req carr δ
      (fun x => S.face_constants (req x) (carr x) δ ρ hinj hc hd)
      (fun x => (data x).faces.1) (fun x => (data x).faces.2.1) (fun x => (data x).faces.2.2)
  · exact ⟨fun x => (data x).everywhere, fun x => (data x).large, S.exists_point⟩

end

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 400000 in
/-- **The algebraic seed data on one final centre**: the statement of
`ordinary_seed_algebraic` (SeedProducer.lean), proved. Step 6 of its split (#3672 comment
8138153287), from steps 1–5: `Centre.exists_generic_eval_top`, `first_origins`,
`TupleOrigin.common_centre_lifts`, `Spread.Model.compare_top`, the pairs `PairAt` on the
final centre, `SeedBase.central_of_faces` with `SeedBase.face_constants` and `detector_faces`,
and `SeedBase.exists_point`. Trmark 153–209, [M] 4880–4888. -/
theorem ordinary_seed_algebraic_of_pairs (a : U.At 0)
    (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    {K₁ : Type} [Field K₁] [Algebra K K₁] [FiniteDimensional K K₁]
    (δ₀ : Ed.1.A →+* K₁) (e : K₁ →+* ℂ)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (ts : Finset Ed.1.A) (hts : ∀ h ∈ ts, δ₀ h ≠ 0) :
    let q := Ordinary.requests.{0, 0} s.plan s.allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (B : Centre U (2 * p) K L),
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ (S : SeedBase B σ) (occ : S.Λ ≃ Σ c, (q c).Slot),
        let req := fun x => (q (occ x).1).ask (occ x).2
        ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring),
          Function.Bijective S.kind ∧
          B.M.e.comp δ = (algebraMap K₁ L).comp δ₀ ∧ (∀ h ∈ ts, IsUnit (δ h)) ∧
          S.Central req carr δ ∧ S.Geo req carr := by
  classical
  intro q
  let Λ := Σ c, (q c).Slot
  let req : Λ → Ordinary.PairRequest Bt Ed := fun x => (q x.1).ask x.2
  have hN : 0 < 2 * p := Nat.mul_pos (by decide) (Fact.out : p.Prime).pos
  obtain ⟨B₀, δ, hB₀, units⟩ := Centre.exists_generic_eval_top a hN K δ₀ ts hts
  let : Algebra K ℂ := (e.comp (algebraMap K K₁)).toAlgebra
  obtain ⟨hK, F, finite, le, P, orig, pairs⟩ := first_origins B₀ δ₀ δ hB₀ e he hδ₀ req
  let τ := e.comp (⊤ : IntermediateField K K₁).val.toRingHom
  obtain ⟨L, _, take⟩ := TupleOrigin.common_centre_lifts B₀ e orig a hN hK i
    (fun x lft => PairsOver B₀ τ (top_constants e he) δ (req x) (P x) (orig x) lft) pairs
  obtain ⟨H, cmp, _, _, nonempty, card, sep, hp⟩ := take ∅ Set.finite_empty
  obtain ⟨alg, tower, comp, pt⟩ :=
    B₀.M.compare_top H.M e hK cmp.incl cmp.point δ δ₀ hB₀
  refine ⟨L, inferInstance, inferInstance, alg, tower, H, nonempty, card, sep, ?_⟩
  let δ' := cmp.incl.comp δ
  have hd : H.M.genericPoint.comp δ' = (Ed.1 : Hall).a.toRingHom := pt.trans hδ₀
  have hu : ∀ h ∈ ts, IsUnit (δ' h) := fun h hh => (units h hh).map cmp.incl
  have hc : ∀ a, H.M.genericPoint (H.spreadChart (MvPolynomial.C a)) = σ a :=
    H.spread_constants L.val.toRingHom (RingHom.ext fun x => RingHom.congr_fun he x)
  have chosen := fun x => hp x (Empty.elim : Empty → B₀.ring)
    ∅ Set.finite_empty ∅ Set.finite_empty ∅ Set.finite_empty
  choose ds hev using chosen
  let data (x : Λ) :=
    pieceOfPair (req x) δ (ds x) (hev x) (TupleOrigin.onCentre_chart cmp x)
  obtain ⟨S, occ, carr, bij, central, geo⟩ := assemblePieces (B := H) (σ := σ)
    req δ' data H.M.genericPoint H.M.generic_injective hc hd
  exact ⟨S, occ, carr, δ', bij, comp, hu, central, geo⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
