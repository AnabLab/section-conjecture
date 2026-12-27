import SectionConjecture.LogBound.SeedEstimates.PlacedWire

/-!
# The horizontal restriction of a normalized root chart

Restrict at zero in the power series ring of the normalization.
The functions on the punctured line can have poles there.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux MovingGates LocalSplitting

variable {S : Bottom} {U : Coords S} {M : MarkedChart S} (L : M.RoomLift U)

private abbrev inj (U : Coords S) : Fin (U.g + 1) ↪ U.Var := ⟨some, Option.some_injective _⟩

/-- The zero-root fibre of the normalized chart. -/
def faceIdeal : Ideal L.r.E := Ideal.span {L.r.rail Polynomial.X}

/-- Evaluate on the regular side of the root chart, omitting only the
root variable. This retains every horizontal Taylor coefficient. -/
def faceTaylor : (L.r.E ⧸ L.faceIdeal) →+* MvPowerSeries (Fin (U.g + 1)) qbar :=
  Ideal.Quotient.lift L.faceIdeal ((MvPowerSeries.killCompl (inj U)).toRingHom.comp L.δ) (by
    change L.faceIdeal ≤ RingHom.ker ((MvPowerSeries.killCompl (inj U)).toRingHom.comp L.δ)
    rw [faceIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change MvPowerSeries.killCompl (inj U) ((L.δ.comp L.r.rail) Polynomial.X) = _
    rw [L.lift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact MvPowerSeries.killCompl_X_eq_zero (by rintro ⟨i, hi⟩; cases hi))

/-- On the common base this is the original Taylor lift. -/
theorem faceTaylor_base (x : S.A) :
    L.faceTaylor (Ideal.Quotient.mk L.faceIdeal (L.r.rail (Polynomial.C x))) = U.taylor M.q x := by
  change MvPowerSeries.killCompl (inj U) ((L.δ.comp L.r.rail) (Polynomial.C x)) = _
  rw [L.lift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  exact MvPowerSeries.killCompl_rename_app (e := inj U) _

/-- The marked centre before adjoining the pole. -/
theorem faceTaylor_centre (x : L.r.E) :
    MvPowerSeries.constantCoeff (L.faceTaylor (Ideal.Quotient.mk L.faceIdeal x)) =
      MvPowerSeries.constantCoeff (L.δ x) := by
  change MvPowerSeries.constantCoeff (MvPowerSeries.killCompl (inj U) (L.δ x)) = _
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_killCompl]
  simp

/-- Insert a zero exponent for the pole, so that one can use the
same substitution as on the original wire. -/
def faceSeries : (L.r.E ⧸ L.faceIdeal) →+* Puiseux U.Var qbar :=
  (sew U.Var qbar).comp
    ((MvPowerSeries.rename (R := qbar) (some : Fin (U.g + 1) → U.Var)).toRingHom.comp L.faceTaylor)

theorem faceSeries_base (x : S.A) :
    L.faceSeries (Ideal.Quotient.mk L.faceIdeal (L.r.rail (Polynomial.C x))) =
      U.baseSeries M.q x := by
  rw [faceSeries, RingHom.comp_apply, RingHom.comp_apply, L.faceTaylor_base]
  rfl

/-- Every nonzero coefficient of the horizontal section has zero root degree. -/
theorem faceSeries_horizontal (x : L.r.E ⧸ L.faceIdeal) (i) (hi : i ∈ (L.faceSeries x).support) :
    0 ≤ i ∧ i none = 0 := by
  have hn : 0 ≤ i := by
    by_contra h
    exact hi (coeff_sew_of_not_nonneg _ h)
  refine ⟨hn, ?_⟩
  obtain ⟨m, rfl⟩ := (Sew.mem_range_extend i).mpr hn
  rw [HahnSeries.mem_support, faceSeries, RingHom.comp_apply, coeff_sew] at hi
  by_contra hm
  refine hi (MvPowerSeries.coeff_rename_eq_zero _ _ ?_)
  rintro ⟨k, rfl⟩
  apply hm
  change ((Finsupp.mapDomain some k none : ℕ) : ℤ) = 0
  rw [Finsupp.mapDomain_of_notMem_range]
  · rfl
  · rintro ⟨j, hj⟩
    exact Option.some_ne_none j hj

end SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Placed

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts LevelFactors EtalePathAction PointEndpoint
open scoped Grid Alphabet

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {p : Wire b ℓ σ} {K : Type} [Field K] [NumberField K] {ψ : K →+* qbar}
    {D : ℕ} {v : Emb qbar} {J : Type} [Fintype J] {j : p.A ↪ J}
    {e : J → ℕ+} {h : J → ℝ} {z w : J → completedAt v.base}
    (a : p.Placed ψ D v j e h z w)
    {R I : Type} [CommRing R] (φ : R →+* p.S.A) (u : I → Rˣ) {N : ℕ}
    (paid : PaidUnits p.U p.M N (fun i => Units.map φ.toMonoidHom (u i)) p.w)
    (L : p.M.RoomLift p.U)
    {A : Type} [CommRing A] [Algebra R A] (ι : A →+* (L.r.E ⧸ L.faceIdeal))

local notation "F₀" => (fun r => rename j (p.s.run (L.faceSeries (ι r))))

/-- Restrict a factor of the normalized frame family, before passing to the
issued placement. Only convergence on this factor is required. -/
def onFace
    (square : ∀ x, ι (algebraMap R A x) =
      Ideal.Quotient.mk L.faceIdeal (L.r.rail (Polynomial.C (φ x))))
    (hz : ∀ r, Absolute v.cHom z (F₀ r)) (hw : ∀ r, Absolute v.cHom w (F₀ r)) :
    Sol (a.chart φ u paid).ρ A := by
  have hr (x) : L.faceSeries x ∈ p.s.Rooted := by
    intro i hi b _
    have hn : 0 ≤ i := by
      by_contra hneg
      exact hi (coeff_sew_of_not_nonneg _ hneg)
    exact hn b
  let f := (rename j).comp (p.s.hom.comp ((L.faceSeries.codRestrict _ hr).comp ι))
  refine ⟨f.codRestrict _ (fun r => ⟨hz r, hw r⟩), fun x => Subtype.ext ?_⟩
  change rename j (p.s.run (L.faceSeries (ι (algebraMap R A x)))) = _
  rw [square, L.faceSeries_base]
  exact (a.chart_read φ u paid x 0).1.symm

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Placed
