import OAI.AlgebraicGeometry.ZilberPink.Availability.CenterProgram
import OAI.AlgebraicGeometry.ZilberPink.Availability.Symbol
import OAI.AlgebraicGeometry.ZilberPink.Availability.Shift

/-!
# Doubt 3 (S2): the output case at the still node

Part of #2721 and of doubt 3 in #3672. The central case of the moving disk at the still `sp`
node is OAI's `scene Y G.sp E p`, with the gauge dilated by `2 ^ (-b.move (w ^ 2))`: active the
specialized flag pushed by the period matrix at the pick, dormant the quiescent flag of the
node, gauge `E p`. The disk (`MovingInput.costs`) and the comparison with the installed
display (`Measure.stable`) need its costs.

* `scene_costs`: one budget for the output case at every pick, from the horizontal data of the
  node: `Fits` of the specialized flag (`fits_of_good`, `fits_scale`), the casts of the Hodge
  matrices (`Sound.casts`) and the admissible gauge.
* `sp_maps`: specialization respects filtered maps by constant matrices (one inclusion).
* `scene_maps`: one Laurent step, the two flags separately: the rational Betti matrix maps the
  active flag of the output case into the active flag of the image (through the
  specializations) and the dormant flag into the dormant flag (through the Hodge matrices).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport
open FlagInterpolation hiding ht
open scoped LaurentSeries PowerSeries

/-- Specialization respects filtered maps by constant matrices: if the constant matrix `f`
maps the Laurent flag `F` into `G`, it maps the specialization of `F` into that of `G`. Only
this inclusion holds in general (`(F.map f).sp` can be larger than the image of `F.sp`). -/
theorem sp_maps {K : Type} [Field K] {n m : Type} [Fintype n] {F : ModuleFlag K⸨X⸩ n}
    {G : ModuleFlag K⸨X⸩ m} {f : Matrix m n K} (h : Maps F G (castL f)) :
    Maps F.sp G.sp f := by
  intro i v hv
  obtain ⟨w, hw, rfl⟩ := ModuleFlag.mem_sp.mp hv
  refine ModuleFlag.mem_sp.mpr ⟨f.map (algebraMap K K⟦X⟧) *ᵥ w, ?_, ?_⟩
  · rw [latticeCoord_mulVec]
    have e : (f.map (algebraMap K K⟦X⟧)).map (algebraMap K⟦X⟧ K⸨X⸩) = castL f := by
      exact Matrix.ext fun a b => (IsScalarTower.algebraMap_apply K K⟦X⟧ K⸨X⸩ _).symm
    rw [e]
    exact h hw
  · rw [centerCoord_mulVec]
    congr 1

variable [M : World] [Arith M] [BandRules M] [AutWorld M] [TwoAdic M]
    {S : Transport.Scale} {J : Type} [Fintype J] [DecidableEq J]
    {Y : ComparisonFamily S.diagram J} {G : ModuleFlag S.K⸨X⸩ J} {E : S.Pick → GL J (★ℝ)}

/-- **The costs of the output case.** One budget for all picks: the specialized flag fits
since the Laurent flag is good, the quiescent flag since the Hodge matrices have casts, and
the gauge is admissible. -/
theorem scene_costs (a : S.HorizontalData Y G E) :
    ∃ m : ℕ, ∀ p : S.Pick, (Availability.scene Y G.sp E p).Costs S.k m := by
  obtain ⟨n, gauge⟩ := a.admissible
  obtain ⟨w, active⟩ := fits_of_good a.good
  obtain ⟨r, dormant⟩ := a.sound.casts
  refine ⟨max (max n w) r, fun p => ⟨?_, ?_, ?_⟩⟩
  · have u : Fits w (G.sp.vecScale (S.twist p)) := (fits_scale _).mpr
      ⟨(good_of_fits active).sp.anti, ModuleFlag.sp_top active.lo, ModuleFlag.sp_bot active.hi⟩
    exact (u.mono (by omega)).push (Units.isUnit _)
  · exact (dormant p).fits.mono (by omega)
  · exact (gauge p).relax (.cost (Nat.cast_le.mpr (by omega)))

variable {I : Type} [Fintype I] [DecidableEq I] {X : ComparisonFamily S.diagram I}
    {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}

/-- **One Laurent step, the two flags separately.** Along a realized map `f` from `X` to `Y`
which maps the Laurent flag `F` into `G`, the rational Betti matrix at the pick maps the
active flag of the output case of `X` into that of `Y` (`Realizes.P` and `sp_maps`), and the
dormant flag into the dormant flag (`Realizes.H`, `Casts.maps`). The dormant flags are
carried by the Hodge matrices alone. The active flags only through the specializations. -/
theorem scene_maps {f : Matrix J I S.K} {b : S.Pick → Matrix J I ℚ} {d : Matrix J I S.diagram.D}
    (e : X.Realizes Y f b d) (hF : Maps F G (castL f)) {m n : ℕ}
    (cX : ∀ p, Casts (X.H p) m) (cY : ∀ p, Casts (Y.H p) n) (p : S.Pick) :
    Maps (Availability.scene X F.sp D p).F (Availability.scene Y G.sp E p).F
        ((b p).map (Rat.castHom _)) ∧
      Maps (Availability.scene X F.sp D p).G (Availability.scene Y G.sp E p).G
        ((b p).map (Rat.castHom _)) := by
  refine ⟨?_, (cX p).maps (cY p) (e.H p)⟩
  intro r x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  have hz := (maps_scale (σ := S.twist p)).mpr (sp_maps hF) hy
  refine Submodule.mem_map.mpr ⟨_, hz, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  rw [e.P p]

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
