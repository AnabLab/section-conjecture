import SectionConjecture.LogBound.MarkedCharts.FullRange
import SectionConjecture.LogBound.MarkedCharts.FullReads
import SectionConjecture.LogBound.MarkedCharts.KeptAbsolute
import SectionConjecture.LogBound.MarkedCharts.RoomRange
import SectionConjecture.LogBound.MarkedCharts.RootLaw
import SectionConjecture.LogBound.SeedEstimates.RootFace
import SectionConjecture.LogBound.MarkedCharts.RegularRoot
import SectionConjecture.Ported.OAI.FullRoom

/-!
# The paid terminal argument on the normalized zero fibre

Use the entire punctured frame at the issued argument to control the room.
Only after restricting to regular room functions do we take degree zero
in the retained root. The estimate uses the same terminal point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MovingGates

variable {S : Bottom} {U : Coords S} {M : MarkedChart S} (L : M.RoomLift U)

variable {B : Type} [Fintype B] [DecidableEq B]
    (s : Subst U.Var B qbar) (keep : none ∉ s.moved)

omit [Fintype B] [DecidableEq B] in
include keep in
/-- The only allowed negative exponents are on a variable that the substitution keeps. -/
theorem rooted_of_kept (y : L.r.M) : L.pass y ∈ s.Rooted := by
  intro i hi a ha
  exact L.pass_rooted y i hi a ((TateSeeds.mem_fibre_moved U a).mpr
    (Option.isSome_iff_ne_none.mpr (fun he => keep (he ▸ ha))))

/-- The entire punctured algebra under the substitution of the issued wire. -/
def runPass : L.r.M →+* Puiseux B qbar :=
  s.hom.comp (L.pass.codRestrict s.Rooted (L.rooted_of_kept s keep))

/-- The retained root monomial converges at the terminal argument. -/
theorem runPass_root {v : Option Nat.Primes} (σ : qbar →+* completedAt v) (z : B → completedAt v) :
    Absolute σ z (L.runPass s keep (algebraMap L.r.E L.r.M (L.r.rail Polynomial.X))) := by
  change Absolute σ z (s.run (L.pass _))
  rw [L.pass_algebraMap]
  change Absolute σ z (s.run ((((sew U.Var qbar).comp L.δ).comp L.r.rail) Polynomial.X))
  rw [L.sew_comp_lift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Coords.zRoot,
    s.run_single_kept (fun i hi => Pi.single_eq_of_ne (fun (h : i = none) => keep (h ▸ hi)) _)]
  exact absolute_single _ (fun j _ => s.rename_nonneg (Pi.single_nonneg.mpr (by decide)) j)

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
    (L : p.M.RoomLift p.U)
open TraceCharts

include a in
/-- The bound paid for the original punctured frame controls the
horizontal zero fibre at the issued terminal argument. -/
theorem absolute_face (full : FullRoom L.r) (reads : FullRoom.Reads L.r)
    (hc : p.S.c ∈ p.S.C.holes)
    (shift : p.M.G) (mark : p.M.F.push shift (p.γ 0).1 = L.marking)
    (x : L.r.E ⧸ L.faceIdeal) :
    Absolute v.cHom w (rename j (p.s.run (L.faceSeries x))) := by
  apply (absolute_rename ..).mpr
  let δ := L.runPass p.s p.fits.kept
  let B := absoluteRing v.cHom (w ∘ j)
  have frame (f : p.M.F.A) : δ (L.r.take f) ∈ B := by
    change Absolute v.cHom (w ∘ j) (p.s.run (L.marking f))
    rw [← mark, Torsor.push_apply]
    exact (a.both.sheet 0 (p.M.F.act shift⁻¹ f)).property.2
  have bound := full.subring_of_root reads hc B δ
    (L.runPass_root p.s p.fits.kept v.cHom (w ∘ j)) frame
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h := bound (algebraMap L.r.E L.r.M y)
  change Absolute v.cHom (w ∘ j) (p.s.run (L.pass (algebraMap L.r.E L.r.M y))) at h
  rw [L.pass_algebraMap] at h
  exact (p.s.absolute_kept_face p.fits.kept (L.coeff_faceSeries y) v.cHom _ h).2

include a in
/-- Fullness of the previously selected room suffices. There is no
new room choice and no further bound on the horizontal functions. -/
theorem absolute_of_full (full : FullRoom L.r) (hc : p.S.c ∈ p.S.C.holes)
    (g : p.M.G) (hg : p.M.F.push g (p.γ 0).1 = L.marking) :
    ∀ x, Absolute v.cHom w (rename j (p.s.run (L.faceSeries x))) := by
  have := MarkedCharts.rootLaw
  exact a.absolute_face L full (full.reads hc p.M.pitch full.range) hc g hg

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Placed
