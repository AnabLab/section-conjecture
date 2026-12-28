import SectionConjecture.LogBound.SeedEstimates.WireFrames
import SectionConjecture.LogBound.SeedEstimates.PlacedGrade

/-!
# The reduced output frame at a marked return

Trmark 306–318 and trchoice 408–416. Compose the two displacements
before reducing. The intermediate choice cancels because the transition
from the internal lift to the chosen frame is unique on the full fibre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open SurfaceMetric Matrix HodgeState MarkedSystems
open Schanuel Circuit
open scoped Grid Alphabet UpperHalfPlane

variable {T : Type} [TopologicalSpace T] {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {b : TensorBand} {w : Wire b ℓ σ} {u : w.Letters}
    {wet : w.Wet} {a : u.Program} {x : Circle}
    {P : MarkedLines T} {B : MarkedBlock P b.n} {t : T}
    {F : u.Frames wet a x B t} {E : ArchChart B} {θ : Circle} {shift : w.M.G}

/-- A push already witnesses agreement over the full base ring. -/
private theorem same_push {R G L : Type} [CommRing R] [Algebra ℚ R] [Countable R]
    [Group G] [CommRing L] [IsDomain L] (S : Torsor R G) {y z : S.A →+* L}
    {g h : G} (hg : S.push g y = z) (hh : S.push h y = z) : g = h := by
  have same : y.comp (algebraMap R S.A) = z.comp (algebraMap R S.A) := by
    rw [← hg]
    ext r
    exact congrArg y ((S.act g⁻¹).commutes r).symm
  exact (S.unique_push y z same).unique hg hh

/-- Compare the initial sheet, central marking and ticket in one rooted
stalk. The lift of the change of home precedes the choice of angles and
of the home grades. The last equation identifies the entire seed feed
for any integral correction returned by the matching calculation. -/
theorem Program.central_comparison (a : u.Program)
    (centre : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (central ticket : w.M.MixedMarking w.U)
    (initial : w.M.F.push shift (w.γ 0).1 = ticket.1) :
    ∃ (h g : w.M.G) (d₀ : GL b.n ℤ_[2]),
      w.M.F.push h (w.γ 0).1 = central.1 ∧ w.M.F.push g central.1 = ticket.1 ∧
      shift = g * h ∧ reduceP b.R d₀ = a.down g ∧
      reduceP b.R d₀ * a.down h = a.down shift ∧
      (∀ (wet : w.Wet) (x θ : Circle) (f : w.M.F.A),
        w.M.F.push h (lift wet x θ 0) f =
          eval σ (w.palette (DiagramBounds.pair x θ)) (w.s.run (central.1 f))) ∧
      (∀ (diag : Spin → Smooth b.n), ∃ direct : Spin → Smooth b.n, ∀ z,
        direct z = placed d₀ (diag z) ∧ (direct z).B = (diag z).B ∧
        (direct z).F = (diag z).F ∧ ((diag z).Regular → (direct z).Regular)) ∧
      ∀ d : GL b.n ℤ_[2], reduceP b.R (d₀ * d) = a.down shift →
        reduceP b.R d = a.down h ∧
        ∀ {X : Type} [AddCommGroup X] (e : DigitWindows.CTag b.n b.R ≃+ X),
          (renameP b.R d).trans e = (DigitWindows.ccontraAdd _ (a.down h)).trans e := by
  have := CompositeHeights.coreDomain w.U.Var qbar
  have := CompositeHeights.countable_cage w.S.C
  obtain ⟨h, first, read⟩ := initial_shift w centre arc central
  obtain ⟨g, second⟩ := w.M.exists_push_eq w.U central ticket
  have factor : shift = g * h := by
    refine same_push w.M.F initial ?_
    rw [w.M.F.push_mul, first, second]
  obtain ⟨d₀, home⟩ := lift_level b.R (a.down g)
  have total : reduceP b.R d₀ * a.down h = a.down shift := by
    rw [home, factor, map_mul]
  refine ⟨h, g, d₀, first, second, factor, home, total, read, ?_, ?_⟩
  · exact fun diag => ⟨placed d₀ ∘ diag, fun z =>
      ⟨rfl, rfl, rfl, placed_regular d₀ (diag z)⟩⟩
  intro d match₀
  rw [map_mul] at match₀
  have down : reduceP b.R d = a.down h := mul_left_cancel (match₀.trans total.symm)
  refine ⟨down, ?_⟩
  intro X _ e
  rw [renameP, down]

/-- Keep the paired data at the same point as the transition. The push
equation itself gives agreement on the full base, including the line. -/
theorem Return.output_reset {v : Smooth b.n} {d : GL b.n ℤ_[2]}
    (ret : u.Return wet shift F E θ v) (hd : reduceP b.R d = a.down shift) :
    ∃ p, P.base p = t ∧ E.B p = v.B ∧ E.F p = v.F ∧
      ∃ g, w.M.F.push g (lift wet x θ 0) = F.fr p ∧
      ∀ τ, w.M.F.push τ (lift wet x θ 0) = F.fr p →
        reduceP b.R (placed d v).moveZ = a.down τ := by
  obtain ⟨p, g, M, base, frame, mat, down, pair, flag⟩ := ret
  have push := (w.M.F.push_mul g shift (lift wet x θ 0)).trans frame
  refine ⟨p, base, pair, flag, g * shift, push, ?_⟩
  intro τ hτ
  have := CompositeHeights.countable_cage w.S.C
  have eq := same_push w.M.F hτ push
  rw [eq, placed_move, integral_eq v mat, map_mul, map_mul, hd, down]

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
