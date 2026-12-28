import SectionConjecture.LogBound.SeedEstimates.FaceVertex
import SectionConjecture.LogBound.SeedEstimates.PlacedCusp

/-!
# One marked cusp sheet in the two continuations

Trmark 188–215, 397–425. Start at the specified algebraic sheet,
follow its root on the normalized and punctured charts and then use
one path for the horizontal sheet and the punctured frame. No choice
of translation uses the final argument or the coefficient embedding.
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
    {τ : completedAt v.base →+* ℂ} {d₀ : completedAt v.base}
    (q : ArchSlice.Wire.RootPath v τ d₀) (a : w.Placed ψ D v j e h z w₁)
    (start : z ∘ j = Pi.single (w.s.ι none) d₀)
    {I : Type} (u : I → w.S.Aˣ) {N : ℕ}
    (paid : PaidUnits w.U w.M N u w.w)

local notation "C₀" => (absoluteRing v.cHom z ⊓ absoluteRing v.cHom w₁)
local notation "x" => atParameter τ (σ := v.cHom) (z := z) (B := C₀) inf_le_left

open SheetAlgebras MarkedChart.RoomLift

variable [IsDomain w.S.A] [ConnectedSpace (PrimeSpectrum w.S.C.B)]
    (hc : w.S.c ∈ w.S.C.holes)
    (r : Room w.S.c w.M.F w.M.e)
    {A : Type} [CommRing A] {β : w.S.A →+* A} (c' : ClearOver w.S.C w.S.c β)
    {χ : A →+* qbar} (δ : Sol χ (Sheet r c')) (centre : w.M.q = χ.comp β)

local notation "L₀" => fromSheet w.U w.M r c' δ centre
omit [Current] in
private theorem cuspClear {S : Bottom} (h : S.c ∈ S.C.holes) :
    ClearOver S.C S.c (RingHom.id S.A) :=
  fun _ hi ne => S.C.sep _ h _ hi ne.symm

local notation "c₀" => cuspClear (S := w.S) hc
local notation "H" => a.chart (RingHom.id w.S.A)
  u paid

omit [IsDomain w.S.A] in
include q start in
/-- Transport to the end of a placed wire, reading the nominated
frame in its original coordinates. -/
private theorem frame_end
    (P : w.AtRoom 0) [ConnectedSpace (PrimeSpectrum P.lift.r.D)]
    (Q : (a.chart (RingHom.id w.S.A) u paid).Above τ) :
    let s : Sol (a.vertex 0) w.M.F.A := ⟨a.sheet 0, fun _ => rfl⟩
    ∀ f, sol (restrictLine (a.vertex 0) Q) (w.M.F.pushSol d.shift (s.map x)) f =
      τ (eval v.cHom w₁ (rename j (w.s.run (d.nom.1 f)))) := by
  intro s f
  have path := d.at_placed_cusp P q a start (RingHom.id w.S.A) u paid Q
  rw [path.2.2.2.2.1]
  exact path.2.2.2.2.2.1 f

include q start in
/-- The nominated sheet and original punctured frame land over the
same path. The vertex passed to `at_placed_cusp` has this precise
centre and this shift, fixed before the choice of path. -/
theorem through_nominated_room
    (g : w.M.G) (hg : w.M.F.push g (w.γ 0).1 = (L₀).marking)
    (wet : ∀ f, Absolute v.cHom w₁ (rename j (w.s.run ((L₀).faceSeries f))))
    (Q : (a.chart (RingHom.id w.S.A) u paid).Above τ) :
    let P := Wire.cuspRoom (L₀) hc g hg
    let s : Sol (a.vertex 0) w.M.F.A := ⟨a.sheet 0, fun _ => rfl⟩
    P.g = g⁻¹ ∧
    (∀ f : r.E, MvPowerSeries.constantCoeff (P.lift.δ f) = δ (res r c' f)) ∧
    (∀ f, sol (restrictLine (a.vertex 0) Q) (w.M.F.pushSol d.shift (s.map x)) f =
      τ (eval v.cHom w₁ (rename j (w.s.run (d.nom.1 f))))) ∧
    (∀ f : SheetAlgebras.Sheet r c₀,
      sol ((H).project τ Q) (((L₀).facePoint c₀).map (τ.comp v.cHom)) f =
        τ (eval v.cHom w₁ (rename j (w.s.run ((L₀).faceSeries ((L₀).faceSheet c₀ f)))))) := by
  intro P s
  have : IsDomain r.D := SheetAlgebras.isDomain r
  have : ConnectedSpace (PrimeSpectrum P.lift.r.D) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum r.D))
  exact ⟨rfl, (fun f => ((L₀).facePoint_res c₀ f).symm.trans
    (fromSheet_res w.U w.M c₀ r c' δ centre f)),
    d.frame_end q a start u paid P Q,
    a.through_sheet u paid (L₀) c₀ wet τ Q⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source
