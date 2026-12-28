import SectionConjecture.LogBound.SeedEstimates.FacePass
import SectionConjecture.LogBound.SeedEstimates.FaceSheet
import SectionConjecture.LogBound.SeedEstimates.WireRoom
import SectionConjecture.LogBound.SeedEstimates.PlacedGrade

/-!
# The cusp vertex of a chosen normalized sheet

Trmark 188–215 and 397–425. Use the formal marking to determine the
change of frame before either the angle or the receiver embedding.
The inverse change presents the original wire as a vertex of this room.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts TraceCharts EndpointBase LevelFactors EtalePathAction
open scoped Grid Alphabet Classical

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {p : Wire b ℓ σ} (L : p.M.RoomLift p.U) (hc : p.S.c ∈ p.S.C.holes)
    (g : p.M.G) (shift : p.M.F.push g (p.γ 0).1 = L.marking)

/-- The original endpoint as a vertex of this particular room. -/
def cuspRoom : p.AtRoom 0 where
  c := p.S.c
  clear := p.M.clear
  order := p.M.e
  pitch := p.M.pitch
  lift := L
  g := g⁻¹
  marked := by
    have h : vertexMarking L = L.marking := by
      refine RingHom.ext fun f => HahnSeries.ext (funext fun i => ?_)
      rw [coeff_vertexMarking, ite_eq_left (Or.inl hc)]
    change (p.γ 0).1 = p.M.F.push g⁻¹ (vertexMarking L)
    rw [h, ← shift, ← p.M.F.push_mul, inv_mul_cancel, p.M.F.push_one]

open HodgeState Schanuel Circuit

include hc in
/-- The comparison with the same formal lift holds simultaneously on
both sectors. The returned vertex is available for the local path at p. -/
theorem cusp_nomination (centre : p.r.centre 0 = p.S.c) (arc : p.r.arc 0 = Polynomial.X) :
    ∃ (g : p.M.G) (shift : p.M.F.push g (p.γ 0).1 = L.marking),
      (cuspRoom L hc g shift).g = g⁻¹ ∧
      ∀ (wet : p.Wet) (x θ : Circle) (f : p.M.F.A),
        p.M.F.push g (Wire.lift wet x θ 0) f =
          eval σ (p.palette (DiagramBounds.pair x θ)) (p.s.run (L.marking f)) := by
  obtain ⟨k, hk, hall⟩ := Letters.initial_shift p centre arc ⟨L.marking, L.isMixed⟩
  exact ⟨k, hk, rfl, hall⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Placed

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts TraceCharts SheetAlgebras LevelFactors EtalePathAction PointEndpoint
open scoped Grid Alphabet

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {p : Wire b ℓ σ} {K : Type} [Field K] [NumberField K] {ψ : K →+* qbar}
    {D : ℕ} {v : Emb qbar} {J : Type} [Fintype J] {j : p.A ↪ J}
    {e : J → ℕ+} {h : J → ℝ} {z w : J → completedAt v.base}
    (a : p.Placed ψ D v j e h z w)
    {I : Type} (u : I → p.S.Aˣ) {N : ℕ}
    (paid : PaidUnits p.U p.M N u p.w)
    (L : p.M.RoomLift p.U)
    (c : ClearOver p.S.C p.S.c (RingHom.id p.S.A))

local notation "H" => a.chart (RingHom.id p.S.A) u paid

/-- The path on the convergence ring carries the original sheet, with
its prescribed algebraic centre, to the issued argument. -/
theorem through_sheet [ConnectedSpace (PrimeSpectrum p.S.A)]
    (wet : ∀ x, Absolute v.cHom w (rename j (p.s.run (L.faceSeries x))))
    (τ : completedAt v.base →+* ℂ) (Q : (H).Above τ) (r : Sheet L.r c) :
    sol ((H).project τ Q) ((L.facePoint c).map (τ.comp v.cHom)) r =
      τ (eval v.cHom w (rename j (p.s.run (L.faceSeries (L.faceSheet c r))))) := by
  obtain ⟨t, ht, last⟩ := a.through_face (RingHom.id p.S.A) u paid L
    (L.faceSheet c).toRingHom (L.faceSheet c).commutes
    (fun x => wet _) τ Q
  have same : L.facePoint c = t := Sol.ext fun y => (ht y).symm
  exact (congrArg (fun s : Sol p.M.q (Sheet L.r c) =>
    sol ((H).project τ Q) (s.map (τ.comp v.cHom)) r) same).trans (last r)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Placed
