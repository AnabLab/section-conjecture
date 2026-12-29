import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Calibration
import OAI.NumberTheory.Transcendence.IteratedPeriods.DeRhamBundles
import OAI.NumberTheory.Transcendence.IteratedPeriods.FrameComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The Hodge line and period matrix on the chosen Legendre fibre

Pull the calibrated frame to the same cartesian model on which the
endomorphism acts. The two Hodge tests follow from the relative
filtration and independence after specialization. The period matrix
is the inverse of the comparison in the original sheet.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.LegendreBlock.CMGeometric

open OAI.NumberTheory.Transcendence IteratedPeriods IteratedPeriods.Legendre
open PeriodBounds.GeometricFamilies
open _root_.AlgebraicGeometry CategoryTheory Cell Module Matrix

/-- The integral lattice can be read on either side of a cartesian
pullback. This also allows descent from the calibrated marking. -/
theorem integral_iff {S T : Scheme.{0}} {X : Cell (SFT S)} {Y : Cell (SFT T)}
    {a : S.pt ℂ} {b : T.pt ℂ} {f : T ⟶ S} {V : Along Y X f}
    (hV : V.IsCart) (h : f.pt b = a) {i : ℤ} {n : Type}
    (B : Basis n ℚ (X.HB a ℚ i)) (C : Basis n ℚ (Y.HB b ℚ i))
    (he : ∀ j, V.pullB ℚ i h (B j) = C j) :
    X.IntegralBasis a i B ↔ Y.IntegralBasis b i C := by
  let g := (V.pullB ℚ i h).restrictScalars ℤ
  have inj : Function.Injective g := (hV.bijective_pullB ℚ i h).injective
  have comm (w) : Y.castB b i ℤ ℚ (V.pullB ℤ i h w) = g (X.castB a i ℤ ℚ w) :=
    V.postS_pullB i h (algebraMap ℤ ℚ).toAddMonoidHom w
  have ran : (LinearMap.range (X.castB a i ℤ ℚ)).map g =
      LinearMap.range (Y.castB b i ℤ ℚ) := by
    ext y
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨_, comm w⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := (hV.bijective_pullB ℤ i h).surjective w
      exact ⟨_, ⟨v, rfl⟩, (comm v).symm⟩
  unfold Cell.IntegralBasis OAI.NumberTheory.Transcendence.IntegralBasis RespectsLattice
  rw [show ⇑C = g ∘ B from funext (fun j => (he j).symm),
    Set.range_comp, ← ran]
  erw [← Submodule.map_span g (Set.range ⇑B)]
  exact (Submodule.map_injective_of_injective (f := g) inj).eq_iff.symm

variable {K : Type} [Field K] {Y : Cell (SchFT K)}
    {z : Geometry.R →+* K} {V : Along Y Geometry.F.cell (Sp.map z)}

private theorem bundle : DeRhamBundle Geometry.F := by
  let := Geo.Mixed.assembled
  let := LogFam.EvalFacts.assembled
  exact Geometry.F.deRhamBundle

/-- All frame entries specialize in the same basis. -/
theorem fibre_frame (hV : V.IsCart) (e : Geometry.Frame) :
    ∃ d : Basis (Fin 2) K (Y.HN Geometry.F.d), ∀ j, d j = V.pullN Geometry.F.d (e j) :=
  ⟨(bundle.bc V hV).1.basis e, (bundle.bc V hV).1.basis_apply e⟩

/-- The first specialized period spans the Hodge line, and the second
lies outside it. This applies in particular at z(t) = -1. -/
theorem fibre_flag (hV : V.IsCart) (u : K →+* ℂ) (e : Geometry.Frame)
    (line : Geometry.F.Fdr 1 = Geometry.R ∙ e 0)
    (d : Basis (Fin 2) K (Y.HN Geometry.F.d)) (hd : ∀ j, d j = V.pullN Geometry.F.d (e j)) :
    Y.periodN u Geometry.F.d (d 0) ∈ Y.F u Geometry.F.d 1 ∧
    Y.periodN u Geometry.F.d (d 1) ∉ Y.F u Geometry.F.d 1 := by
  let := Geo.Mixed.assembled
  let := Geo.Comparison.assembled
  let x := Geometry.line.ofHom (u.comp z)
  have h : (Sp.map z).pt (Sp.pt u) = Geometry.line.toPoint x :=
    CohomologyFamily.pt_eq (Geometry.line.evaluate_ofHom (u.comp z)).symm
  have test (j : Fin 2) :
      Y.periodN u Geometry.F.d (d j) ∈ Y.F u Geometry.F.d 1 ↔
        Geometry.F.period x (e j) ∈ ℂ ∙ Geometry.F.period x (e 0) := by
    have eq : Y.periodN u Geometry.F.d (d j) =
        V.pullB ℂ Geometry.F.d h (Geometry.F.period x (e j)) := by
      rw [hd]
      exact period_along (s := Geometry.line.evaluate x) V h (e j)
    rw [eq, (CohomologyFiber.field hV h Geometry.F.d 1 _).2,
      ← bundle.spans_F x 1, line, Submodule.spanMap_span, Set.image_singleton]
  refine ⟨(test 0).mpr (Submodule.mem_span_singleton_self _), fun h₁ => ?_⟩
  have lin := (e.formsBasis.map_bc (bundle.per x)).linearIndependent
  have ne := lin.notMem_span_image (show (1 : Fin 2) ∉ ({0} : Set (Fin 2)) by simp)
  rw [Set.image_singleton] at ne
  exact ne ((test 1).mp h₁)

/-- The inverse sheet comparison fits the two induced bases over K. -/
theorem fibre_fits (u : K →+* ℂ) (e : Geometry.Frame) {x : Geometry.line.domain}
    (a : Geometry.F.Mark (Fin 2) x) (h : (Sp.map z).pt (Sp.pt u) = Geometry.line.toPoint x)
    (b : Basis (Fin 2) ℚ (Y.HB (Sp.pt u) ℚ Geometry.F.d))
    (hb : ∀ j, V.pullB ℚ Geometry.F.d h (a j) = b j)
    (d : Basis (Fin 2) K (Y.HN Geometry.F.d)) (hd : ∀ j, d j = V.pullN Geometry.F.d (e j))
    (P : GL (Fin 2) ℂ) (hp : P⁻¹ = Geometry.F.comparison e a) :
    FitsPeriod (Sp.pt u) b d P := by
  let := Geo.Comparison.assembled
  have ex : Expresses (P⁻¹).val (fun j => Geometry.F.castB x (a j))
      (fun j => Geometry.F.period x (e j)) :=
    ⟨((Geometry.CalibrationDictionary.holds.cal.well (Fin 2)).displays e a _).mpr hp⟩
  have back := ex.inv
  rw [inv_inv] at back
  apply FitsPeriod.of_expresses
  refine (back.map (V.pullB ℂ Geometry.F.d h)).congr (fun j => ?_) (fun j => ?_)
  · change V.pullB ℂ Geometry.F.d h (Geometry.F.period x (e j)) =
      Y.periodN u Geometry.F.d (d j)
    rw [hd]
    exact (period_along (s := Geometry.line.evaluate x) V h (e j)).symm
  · change V.pullB ℂ Geometry.F.d h (Geometry.F.castB x (a j)) =
      Y.castB (Sp.pt u) Geometry.F.d ℚ ℂ (b j)
    rw [← hb]
    exact (V.postS_pullB Geometry.F.d h (algebraMap ℚ ℂ).toAddMonoidHom (a j)).symm

/-- Assemble the inputs for the endomorphism in the same induced Betti
basis used to compute the arithmetic action. -/
theorem fibre_inputs (hV : V.IsCart) (u : K →+* ℂ) (e : Geometry.Frame)
    (line : Geometry.F.Fdr 1 = Geometry.R ∙ e 0) {x : Geometry.line.domain}
    (a : Geometry.F.Mark (Fin 2) x) (ha : Geometry.F.Integral a)
    (h : (Sp.map z).pt (Sp.pt u) = Geometry.line.toPoint x)
    (P : GL (Fin 2) ℂ) (hp : P⁻¹ = Geometry.F.comparison e a) :
    let b := a.map (hV.pullBEquiv ℚ Geometry.F.d h)
    Y.IntegralBasis (Sp.pt u) Geometry.F.d b ∧
      ∃ d : Basis (Fin 2) K (Y.HN Geometry.F.d),
        (∀ j, d j = V.pullN Geometry.F.d (e j)) ∧ FitsPeriod (Sp.pt u) b d P ∧
        Y.periodN u Geometry.F.d (d 0) ∈ Y.F u Geometry.F.d 1 ∧
        Y.periodN u Geometry.F.d (d 1) ∉ Y.F u Geometry.F.d 1 := by
  intro b
  have hb (j) : V.pullB ℚ Geometry.F.d h (a j) = b j :=
    (a.map_apply (hV.pullBEquiv ℚ Geometry.F.d h) j).symm
  obtain ⟨d, hd⟩ := fibre_frame hV e
  exact ⟨(integral_iff hV h a b hb).mp ha, d, hd, fibre_fits u e a h b hb d hd P hp,
    fibre_flag hV u e line d hd⟩

end SectionConjecture.LogBound.LegendreBlock.CMGeometric
end
