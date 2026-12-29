module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.Charts
public import SectionConjecture.LogBound.LegendreBlock.CMSaturation
import all OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.Comparison
import OAI.NumberTheory.Transcendence.IteratedPeriods.FrameComparison
import OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManinTheorem
import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Comparison
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# The generic de Rham basis of the calibrated Legendre frame

Fxstart 10–26. Retain the matrix of the generic change of basis
when extending it over the parameter line. This identifies each
vector of the resulting frame with the normalized vector of the
short model after pullback to the fraction field. Comparing periods
at an embedding of that field and using projectivity of the Hodge
quotient recovers the first Hodge line over the entire base.

Adapted from openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2
(Apache-2.0), lean/OAI/NumberTheory/Transcendence/IteratedPeriods/Legendre/
Geometry/Comparison.lean, especially exists_transition, lifted and exists_full.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LegendreBlock.CMHodgeGeneric

open OAI.NumberTheory.Transcendence IteratedPeriods Legendre Geometry
open Matrix Module

local instance : CharZero Geometry.k := Geometry.embedding.some.charZero

private lemma transition [Geo.Comparison] (cal : CalibratedFamily F)
    (m : ComparisonCharts) (e : Geometry.Frame)
    (d₀ d : Basis (Fin 2) k (S.cell.HD 1))
    (hd₀ : ∀ j, d₀ j = S.cell.fromN 1 (f.pullN 1 (e j)))
    (hd : ∀ b, EllipticCohomologyFrame.IsNormalizedBasis S b ↔ b = d) :
    Transition e (d₀.toMatrix d) := by
  intro x s hs v M hM
  obtain ⟨d',hd',-,hm⟩ := m.pointwise.realize s gen_good
  have same : d' = d := (hd _).mp ((hd' _).mpr rfl)
  subst d'
  have p : s (η t) = loc x := (DFunLike.congr_fun hs t).trans (line.evaluate_coordinate x ())
  obtain ⟨r,hr,rfl⟩ := (hm M).mp (by rw [p]; exact hM)
  have well := cal.well (Fin 2)
  obtain ⟨r',h⟩ := well.exists_reads f cartesian hs e v
  have read : r'.d = d₀ := DFunLike.ext _ _ fun i => (h.d i).trans (hd₀ i).symm
  have hp : r'.period = F.comparison e v :=
    congrArg (fun a => a.P) (well.arch cartesian h)
  let g : RationalMarkingChange := glBetween ℚ r.b r'.b
  refine ⟨g, ?_⟩
  rw [← hp, ← read, ← hr, r.period_change r']
  rw [markingChangeMatrix, show g.val = r'.b.toMatrix r.b from glBetween_val _ _]
  rfl

/-- The lifted matrix still equals the specified generic matrix. -/
private lemma lift_matrix (cal : CalibratedFamily F) (varies : Varies F (Fin 2))
    (m : ComparisonCharts) {e : Geometry.Frame} {T : Geometry.Sq k} (h : Transition e T) :
    ∃ A : Geometry.Sq R, A.map η = T ∧ Matches e A := by
  choose a ha using regular cal varies m h
  let A : Geometry.Sq R := Matrix.of a
  refine ⟨A, Matrix.ext (fun i j => ha i j), fun x v M hM => ?_⟩
  obtain ⟨g,hg⟩ := specialize varies m h x v hM
  have hA : A.map (line.evaluate x) = (F.comparison e v).val * markingChangeMatrix g * M⁻¹ := by
    ext i j
    simpa using hg i j (A i j) 1 (by rw [map_one, one_mul]; exact ha i j)
  exact ⟨g, by rw [hA, nonsing_inv_mul_cancel_right _ _ hM.det.isUnit]⟩

/-- Evaluate the global basis change before taking cohomology coordinates. -/
private lemma read_basis (e e' : Geometry.Frame)
    (d₀ d : Basis (Fin 2) k (S.cell.HD 1))
    (hd₀ : ∀ j, d₀ j = S.cell.fromN 1 (f.pullN 1 (e j)))
    (eq : (e.toMatrix e').map η = d₀.toMatrix d) (j : Fin 2) :
    S.cell.fromN 1 (f.pullN 1 (e' j)) = d j := by
  have col := e.sum_toMatrix_smul_self e' j
  rw [← col]
  erw [map_sum (f.pullN 1), map_sum (S.cell.fromN 1)]
  refine Eq.trans ?_ (d₀.sum_toMatrix_smul_self d j)
  refine Finset.sum_congr rfl fun i _ => ?_
  have entry : η (e.toMatrix e' i j) = d₀.toMatrix d i j :=
    congrFun (congrFun eq i) j
  erw [map_smulₛₗ (f.pullN 1), map_smul (S.cell.fromN 1), entry, hd₀ i]

/-- The frame producing the comparison germs has first vector equal
to the normalized differential after the generic shear. In particular
the line it generates is exactly the generic first Hodge step. -/
private theorem generic_frame :
    ∃ (e : Geometry.Frame) (d : Basis (Fin 2) k (S.cell.HD 1)),
      ChartModel e ∧ EllipticCohomologyFrame.IsNormalizedBasis S d ∧
      S.cell.FD 1 1 = k ∙ d 0 ∧
      ∀ j, S.cell.fromN 1 (f.pullN 1 (e j)) = d j := by
  have := Geo.Comparison.assembled
  have cal := FamilyCalibration.holds F
  have bun := (GaussManinTheory.holds F).toDeRhamBundle
  have varies := FamilyVariation.holds F (Fin 2)
  have m := ComparisonCharts.holds
  obtain ⟨e⟩ := exists_frame cal bun m
  obtain ⟨d,hd,flag,-⟩ := m.pointwise.realize Geometry.embedding.some gen_good
  obtain ⟨d₀,hd₀⟩ := gen_reads cal e
  obtain ⟨A,gen,h⟩ := lift_matrix cal varies m (transition cal m e d₀ d hd₀ hd)
  have unit := matches_unit cal m h
  obtain ⟨e',he⟩ := Geometry.shift e unit
  have full : Geometry.Full e' := by
    refine full_of_surj cal bun m e' fun x M hM => ?_
    obtain ⟨v,-⟩ := (cal.well _).exists_integral e x
    obtain ⟨g,hg⟩ := h x v hM
    obtain ⟨v',hv⟩ := Geometry.shift v g.isUnit
    refine ⟨v',(unit.map (line.evaluate x).mapMatrix).mul_left_cancel ?_⟩
    rw [RingHom.mapMatrix_apply, hg, markingChangeMatrix, ← hv, change_frame cal bun e e' v v', he]
  exact ⟨e', d, ⟨to_branch varies full, to_patch varies m full, Geometry.connection cal varies m full⟩,
    (hd d).mpr rfl, flag, read_basis e e' d₀ d hd₀ (by rw [he, gen])⟩

open _root_.AlgebraicGeometry PeriodBounds.GeometricFamilies

/-- The same Legendre frame realizes the comparison charts and trivializes
the first Hodge step by its first vector over the parameter line. -/
public theorem exists_hodge_frame :
    ∃ e : Geometry.Frame, Geometry.ChartModel e ∧ Geometry.F.Fdr 1 = Geometry.R ∙ e 0 := by
  obtain ⟨e, d, model, _, flag, read⟩ := generic_frame
  let := Geo.Mixed.assembled
  let := Geo.Comparison.assembled
  let s := Geometry.embedding.some
  let x := line.ofHom (s.comp η)
  have hx : line.evaluate x = s.comp η := line.evaluate_ofHom _
  have inj : Function.Injective (line.evaluate x) := by
    rw [hx]
    exact s.injective.comp (IsFractionRing.injective R k)
  have bun := (GaussManinTheory.holds F).toDeRhamBundle
  refine ⟨e, model, Fdr_first bun e inj 1 ?_⟩
  have h : (Sp.map η).pt (Sp.pt s) = line.toPoint x := CohomologyFamily.pt_eq hx.symm
  let u := f.pullB ℂ F.d h
  have cmp : S.cell.periodN s F.d (f.pullN F.d (e 0)) = u (F.period x (e 0)) :=
    period_along (s := line.evaluate x) f h (e 0)
  have span : S.cell.F s F.d 1 = (ℂ ∙ F.period x (e 0)).map u := by
    rw [Submodule.map_span, Set.image_singleton, ← cmp]
    change S.cell.F s 1 1 = ℂ ∙ S.cell.periodN s 1 (f.pullN 1 (e 0))
    rw [Cell.F, flag, Submodule.spanMap_span, Set.image_singleton, Cell.periodN_field, read]
  have fibre : CohomologyFiber.F F.cell (line.toPoint x) F.d 1 = (S.cell.F s F.d 1).comap u :=
    Submodule.ext fun v => (CohomologyFiber.field cartesian h F.d 1 v).2.symm
  rw [fibre, span]
  exact Submodule.comap_map_eq_of_injective (cartesian.bijective_pullB ℂ F.d h).injective _

end SectionConjecture.LogBound.LegendreBlock.CMHodgeGeneric
end
