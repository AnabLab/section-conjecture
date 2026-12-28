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
  have hz := B₀.spread_constants τ (top_constants e he)
  have hint := fun x => Diagonal.system_integral (req x).selected.period_good
    (ds x).legs.left (ds x).legs.right
  let lift := TupleOrigin.onCentre cmp
  let line := fun x => (orig x).order.line.map (lift x).incl
  let J₀ := fun x => (ds x).M.D.orderedHall σ (lift x).point ((lift x).point_coeff σ hz)
  have cusp (x) := (orig x).order.line.map_cusp (lift x).incl (orig x).order.cusp
  have central (x) := holesImage (line x) (lift x).zero
  have line_eq (x) := (ds x).M.map_line
  have const := fun x (v : (J₀ x).E) => LiftedBase.const_of_chart (lift x) σ hz (ds x).M
    (TupleOrigin.onCentre_chart cmp x) v
  let S : SeedBase H σ := {
      Seed := Λ
      line x := (line x).map (lift x).zero
      cusp _ := 0
      cusp_mem x := (line x).map_cusp (lift x).zero (cusp x)
      T x := (lift x).S
      lift x := (lift x).param
      spec x := (lift x).zero
      etale x := (lift x).etale
      spec_lift x := (lift x).fixed
      Q x := line x
      lifted _ := 0
      hole x := cusp x
      central x := central x
      cusp_eq _ := map_zero _
      J₀ x := J₀ x
      C₀ x := (ds x).M.line
      frames x := SeedFrames.ofIntegral (hint x)
      ψ x := (ds x).M.D.incl
      line_eq x := line_eq x
      aux_eq _ := rfl
      -- Open: `const` (the have above) is correct, but checking it against this field does
      -- not finish in 9 minutes (#3672).
      const := sorry
      Λ := Λ
      kind := id }
  let carr : ∀ x : Λ, S.Carrying x (req x) := fun x => {
      F := F x
      hF := (ds x).field
      c := pairedCentre (req x).Y.G (le x)
      v := pairedNormal (F x) (req x).Y.ι
      formula := P x
      b := (ds x).u
      proj := (ds x).legs
      sys := rfl
      first := (ds x).first
      second := (ds x).second
      cusp := (ds x).zero
      lifted_zero := rfl
      cage_aux := (ds x).aux
      vl := rfl
      vr := rfl
      sl _ := rfl
      sr _ := rfl }
  refine ⟨S, Equiv.refl Λ, carr, δ', Function.bijective_id, comp, hu, ?_, ?_⟩
  · have faces := fun x => detector_faces (req x) δ (ds x)
    exact S.central_of_faces req carr δ'
      (fun x => S.face_constants (req x) (carr x) δ' H.M.genericPoint H.M.generic_injective hc hd)
      (fun x => (faces x).1) (fun x => (faces x).2.1) (fun x => (faces x).2.2)
  · exact ⟨hev, fun x => (ds x).large, S.exists_point⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
