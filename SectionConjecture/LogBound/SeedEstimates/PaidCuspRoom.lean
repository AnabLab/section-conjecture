import SectionConjecture.LogBound.SeedEstimates.NominatedRoom
import SectionConjecture.LogBound.SeedEstimates.CompleteFace

/-!
# The marked cusp at the paid terminal argument

Use the full room belonging to the original sheet at the specified
order. The same shift works on both complex sectors, before the
choice of root path and embedding used to read the terminal point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit HodgeBounds PuiseuxBounds
open DiagramBounds FourierGates VolumeComparison Puiseux Arith ArchSlice
open MarkedCharts TraceCharts EndpointBase LevelFactors EtalePathAction PointEndpoint
open scoped Alphabet Classical

attribute [local instance] placedCuspDigit placedCuspConnected
variable [Tangent.Current] {R₀ W : Type} [CommRing R₀] [CommRing W] {E : Edge R₀ W}
    {b₀ : R₀ →+* ℂ} {u₀ : W →+* ℂ} {a₀ : Ray E.A}
    {C : Extension E} {h₀ : E.Runs a₀ b₀ u₀}
    {O : VariationTuple} {B : TensorBand} {V : TensorPresentation O B.n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire B ℓ σ} {l : w.Letters} {α : l.Program}
    {Z : Hall} {X : ArithmeticSystem 2 Z B.n} {integral : X.Integral}
    {tower : ArithmeticSystem.TorsorFrame integral} {n : ℕ}
    (d : Source C h₀ V tower n α)
    {K : Type} [Field K] [NumberField K] {ψ : K →+* qbar}
    {D : ℕ} {v : Emb qbar} {J : Type} [Fintype J] {j : w.A ↪ J}
    {e : J → ℕ+} {h : J → ℝ} {z w₁ : J → completedAt v.base}
    {d₀ : completedAt v.base}
    (a : w.Placed ψ D v j e h z w₁)
    (start : z ∘ j = Pi.single (w.s.ι none) d₀)
    {I : Type} (u : I → w.S.Aˣ) {N : ℕ}
    (paid : PaidUnits w.U w.M N u w.w)

local notation "C₀" => (absoluteRing v.cHom z ⊓ absoluteRing v.cHom w₁)

open SheetAlgebras MarkedChart.RoomLift

variable [IsDomain w.S.A] [ConnectedSpace (PrimeSpectrum w.S.C.B)]
    (hc : w.S.c ∈ w.S.C.holes)
    (r : Room w.S.c w.M.F w.M.e)
    {A : Type} [CommRing A] {β : w.S.A →+* A} (c' : ClearOver w.S.C w.S.c β)
    {χ : A →+* qbar} (δ : Sol χ (Sheet r c')) (centre : w.M.q = χ.comp β)

local notation "L₀" => fromSheet w.U w.M r c' δ centre
open HodgeState Schanuel Circuit

variable (full : FullRoom r)
local notation "H" => a.chart (RingHom.id w.S.A) u paid

include start full in
/-- The selected shift precedes both the analytic sector arguments
and the path from the normalized origin, and works for the whole fibre
of paths over the two given arguments. -/
theorem paid_nominated_room
    (first : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X) :
    let c₀ : ClearOver w.S.C w.S.c (RingHom.id w.S.A) :=
      fun _ hi ne => w.S.C.sep _ hc _ hi ne.symm
    ∃ (g : w.M.G) (hg : w.M.F.push g (w.γ 0).1 = (L₀).marking),
      (∀ (wet : w.Wet) (z₀ θ : Circle) (f : w.M.F.A),
        w.M.F.push g (Wire.lift wet z₀ θ 0) f =
          eval σ (w.palette (DiagramBounds.pair z₀ θ)) (w.s.run ((L₀).marking f))) ∧
      ∀ (τ : completedAt v.base →+* ℂ) (_q : ArchSlice.Wire.RootPath v τ d₀)
        (Q : (H).Above τ),
        let P := Wire.cuspRoom (L₀) hc g hg
        let s : Sol (a.vertex 0) w.M.F.A := ⟨a.sheet 0, fun _ => rfl⟩
        P.g = g⁻¹ ∧
        (∀ f : r.E, MvPowerSeries.constantCoeff (P.lift.δ f) = δ (res r c' f)) ∧
        (∀ f, sol (restrictLine (a.vertex 0) Q)
          (w.M.F.pushSol d.shift
            (s.map (atParameter τ (σ := v.cHom) (z := z) (B := C₀) inf_le_left))) f =
          τ (eval v.cHom w₁ (rename j (w.s.run (d.nom.1 f))))) ∧
        (∀ f : SheetAlgebras.Sheet r c₀,
          sol ((H).project τ Q) (((L₀).facePoint c₀).map (τ.comp v.cHom)) f =
            τ (eval v.cHom w₁ (rename j (w.s.run ((L₀).faceSeries ((L₀).faceSheet c₀ f)))))) := by
  intro c₀
  obtain ⟨g, hg, _, sectors⟩ := Wire.cusp_nomination (L₀) hc first arc
  refine ⟨g, hg, sectors, ?_⟩
  intro τ q Q
  exact d.through_nominated_room q a start u paid hc r c' δ centre g hg
    (a.absolute_of_full (L₀) full hc g hg) Q

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source
