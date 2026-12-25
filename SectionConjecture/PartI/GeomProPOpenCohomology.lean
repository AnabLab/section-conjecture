import SectionConjecture.PartI.OuterPullbackFinite
import SectionConjecture.Ported.TauCeti.LocalCohomology.Transport
import SectionConjecture.Standard.HochschildSerreCorner

/-!
# `cd_p ≤ 2` for closed subgroups of `Δ`

For a curve of genus `g ≥ 1`, `Δ = GeomProP K F p` is isomorphic to the pro-`p` surface group
`SurfaceProP p g`, an infinite Demushkin group (draft §5, splitglobal.tex l.338–346, "the trace of
the open pro-`p` surface group"). So `cd_p Δ ≤ 2` (`cohomologicalDimensionLE_geomProP`), and
`cd_p V ≤ 2` for every closed subgroup `V` (`cohomologicalDimensionLE_of_isClosed_geomProP`).

This is the hypothesis `cd_p N ≤ 2` on the kernel `Δ_U = Δ ∩ U` of `U → G_L`, for `U` open in
`Π_v`, in `Standard.rat_cup_inflation_ne_zero_of_restriction_ne_zero`.
-/

namespace SectionConjecture

open CategoryTheory TauCeti PartI

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] (p : ℕ) [Fact p.Prime]

/-- **`cd_p Δ ≤ 2`** for genus `g ≥ 1`: `Δ ≅ SurfaceProP p g`
(`nonempty_continuousMulEquiv_geomProP`) is an infinite Demushkin group
(`isDemushkin_presentedProP_demushkinWordNeTwo`, `infinite_surfaceProP`), of
`cd_p = 2` (`IsDemushkin.cohomologicalDimensionAt_eq_two`). -/
theorem cohomologicalDimensionLE_geomProP (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F) :
    CohomologicalDimensionLE.{0} p (GeomProP K F p) 2 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_geomProP hF p
  have hD : IsDemushkin p (SurfaceProP p (genus K F)) :=
    isDemushkin_presentedProP_demushkinWordNeTwo (even_two_mul _) (by omega) (dvd_zero p)
  have : Infinite (SurfaceProP p (genus K F)) := infinite_surfaceProP hg
  have hcd : CohomologicalDimensionLE.{0} p (SurfaceProP p (genus K F)) 2 :=
    (cohomologicalDimensionAt_le_iff p _ 2).1
      (by rw [hD.cohomologicalDimensionAt_eq_two]; norm_num)
  exact hcd.of_continuousMulEquiv e

/-- **`cd_p V ≤ 2`** for a closed subgroup `V` of `Δ`, genus `g ≥ 1`
(`cohomologicalDimensionLE_geomProP`, `CohomologicalDimensionLE.of_isClosed`). -/
theorem cohomologicalDimensionLE_of_isClosed_geomProP (hF : IsCurveFunctionField K F)
    (hg : 1 ≤ genus K F) (V : Subgroup (GeomProP K F p))
    (hV : IsClosed (V : Set (GeomProP K F p))) :
    CohomologicalDimensionLE.{0} p V 2 :=
  (cohomologicalDimensionLE_geomProP p hF hg).of_isClosed hV

end SectionConjecture
