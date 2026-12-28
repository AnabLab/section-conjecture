import SectionConjecture.LogBound.SeedEstimates.DiagonalIntegral
import SectionConjecture.LogBound.TorusSelection.SeedFirstOrigins
import SectionConjecture.LogBound.TorusSelection.SeedGeoPoints
import SectionConjecture.LogBound.TorusSelection.SeedCentral

/-!
# The algebraic seed data on one final centre

Use a common ordering of the requested pairs over the first centre, extend the desk evaluation
through the joint spread, and read the same projections on the lifted lines.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts.Spread.Model

/-- Over the full first field the comparison equips the final field with its desk-field
algebra. The generic evaluation and its complex point are those of the original desk. -/
theorem compare_top {R A K K₁ : Type} [CommRing R] [CommRing A] [Field K] [Field K₁]
    [Algebra R K] [Algebra K K₁] [Algebra K ℂ] {L : IntermediateField K ℂ} {h₀ h : R}
    (M₀ : Model h₀ K (⊤ : IntermediateField K K₁)) (M : Model h K L)
    (e : K₁ →+* ℂ) (hK : e.comp (algebraMap K K₁) = algebraMap K ℂ)
    (incl : M₀.ring →+* M.ring) (point : M.genericPoint.comp incl = e.comp M₀.genericPoint)
    (δ : A →+* M₀.ring) (δ₀ : A →+* K₁) (hδ : M₀.genericPoint.comp δ = δ₀) :
    ∃ (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L),
      M.e.comp (incl.comp δ) = (algebraMap K₁ L).comp δ₀ ∧
      M.genericPoint.comp (incl.comp δ) = e.comp δ₀ := by
  obtain ⟨j, hj, _⟩ := M₀.exists_fieldMap M e incl point
  let u := (IntermediateField.topEquiv (F := K) (E := K₁)).symm.toRingEquiv.toRingHom
  let : Algebra K₁ L := (j.comp u).toAlgebra
  have hu (y : K₁) : (algebraMap K₁ L y : ℂ) = e y :=
    (RingHom.congr_fun hj (u y)).trans
      (congrArg e (show ↑(u y) = y from IntermediateField.topEquiv_symm_apply_coe y))
  have tower : IsScalarTower K K₁ L := IsScalarTower.of_algebraMap_eq fun a =>
    Subtype.ext ((RingHom.congr_fun hK a).symm.trans (hu (algebraMap K K₁ a)).symm)
  have eq : M.genericPoint.comp (incl.comp δ) = e.comp δ₀ := by
    rw [← RingHom.comp_assoc, point, RingHom.comp_assoc, hδ]
  exact ⟨inferInstance, tower, RingHom.ext fun x =>
    Subtype.ext ((RingHom.congr_fun eq x).trans (hu (δ₀ x)).symm), eq⟩

end SectionConjecture.LogBound.TorusCharts.Spread.Model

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

section

variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

/-- Compatibility on the constant subfield of each face. The generic point is injective on
the final spread, so comparison at the anchor determines the constants on the whole base. -/
theorem SeedBase.face_constants (S : SeedBase B σ) (r : Ordinary.PairRequest Bt Ed)
    {t : S.Seed} (C : S.Carrying t r) (δ : Ed.1.A →+* B.ring)
    (ρ : B.ring →+* ℂ) (hinj : Function.Injective ρ)
    (hσ : ∀ a, ρ (B.spreadChart (MvPolynomial.C a)) = σ a)
    (hδ : ρ.comp δ = (Ed.1 : Hall).a.toRingHom) (v : r.Y.B.D.E) :
    S.ψ t (C.proj.baseLeft.ψ (algebraMap _ r.Y.B.D.A v)) =
      S.lift t (Polynomial.C (r.chain.restrict δ
        (r.f.ψ (r.w.j.ψ (algebraMap _ r.Y.B.D.A v))))) := by
  obtain ⟨a, ha, hc⟩ := S.const t (IntermediateField.inclusion C.proj.baseLeft.le v)
  rw [C.proj.baseLeft.comm, hc]
  apply congrArg (S.lift t)
  apply congrArg Polynomial.C
  apply hinj
  obtain ⟨y, hy⟩ := r.chain.exists_mark (Ed.1 : Hall).zero
  have h : ρ.comp (r.chain.restrict δ) = (r.D.1 : Hall).eval y := by
    rw [r.chain.comp_restrict, hδ, hy]
    exact congrArg (fun x => r.chain.restrict (Sol.toRingHom x)) (Ed.1 : Hall).loc_zero.symm
  rw [hσ, ha, ← RingHom.comp_apply ρ (r.chain.restrict δ), h, r.w.j.comm, r.f.comm]
  exact (((r.D.1 : Hall).loc y).commutes
    (IntermediateField.inclusion r.f.le (IntermediateField.inclusion r.w.j.le v))).symm

open scoped Classical in
/-- The left face moves only on the selected axis and the right face stays fixed.
The coefficient map here is the base map of the supplied lift. -/
theorem detector_faces [CharZero k] [IsAlgClosed k]
    {E : Type} [CommRing E] {g : ℕ} {f₀ : MvPolynomial (Fin g) k →+* E}
    {z : E →+* ℂ} {hz : ∀ a, z (f₀ (MvPolynomial.C a)) = σ a}
    (r : Ordinary.PairRequest Bt Ed) (δ : Ed.1.A →+* E)
    {F : IntermediateField ℚ ℂ} {c v : Option r.Y.ι ⊕ Option r.Y.ι → F}
    {P : Formula c v} {o₀ : TupleOrigin f₀ (RingHom.id E[X]) (Polynomial.evalRingHom 0) z}
    {lft : o₀.Lift} {s : Set E} {t : Set E[X]} {extra : Set lft.B}
    (d₀ : PairAt r.Y.B σ hz
      (detectorPair (r.w.j.comp r.f) (r.chain.restrict δ) r.axis r.slope (RingHom.id _))
      (Empty.elim : Empty → E) s t P o₀ lft extra) :
    let α := r.chain.restrict (lft.base.comp δ)
    let b := fun j => α (r.f.ψ (r.w.j.ψ (r.Y.B.face.X j)))
    (d₀.M.D.incl (d₀.legs.baseLeft.ψ (r.Y.B.face.X r.axis)) =
      lft.param (Polynomial.C (b r.axis) + Polynomial.X * Polynomial.C (α r.slope))) ∧
    (∀ j, j ≠ r.axis → d₀.M.D.incl (d₀.legs.baseLeft.ψ (r.Y.B.face.X j)) =
      lft.param (Polynomial.C (b j))) ∧
    ∀ j, d₀.M.D.incl (d₀.legs.baseRight.ψ (r.Y.B.face.X j)) =
      lft.param (Polynomial.C (b j)) := by
  intro α b
  let β := r.chain.restrict δ
  let a := detectorBase (r.w.j.comp r.f) β
  have hc : lft.base.comp β = α := r.chain.comp_restrict lft.base δ
  have hb (j) : lft.base (a j) = b j := RingHom.congr_fun hc _
  have left (j : r.Y.ι) :
      d₀.M.D.incl (d₀.legs.baseLeft.ψ (r.Y.B.face.X j)) =
        lft.param (Polynomial.C (b j) + Polynomial.X * Polynomial.C
          (lft.base ((Pi.single r.axis (β r.slope) : r.Y.ι → E) j))) := by
    rw [d₀.legs.baseLeft_eq]
    refine (d₀.lifts _).trans ?_
    refine (RingHom.congr_fun lft.moved (Polynomial.C (a j) + Polynomial.X *
      Polynomial.C ((Pi.single r.axis (β r.slope) : r.Y.ι → E) j))).trans ?_
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, hb]
  refine ⟨?_, fun j hj => ?_, fun j => ?_⟩
  · rw [left, Pi.single_eq_same, ← RingHom.comp_apply lft.base β, hc]
  · rw [left, Pi.single_eq_of_ne hj, map_zero, map_zero, mul_zero, add_zero]
  · rw [d₀.legs.baseRight_eq]
    refine (d₀.lifts _).trans ?_
    refine (RingHom.congr_fun lft.moved (Polynomial.C (a j))).trans ?_
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, hb]

end

end
end SectionConjecture.LogBound.TorusSelection.Coverage
