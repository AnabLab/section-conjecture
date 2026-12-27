import SectionConjecture.LogBound.SeedEstimates.IssuedReturn
import SectionConjecture.LogBound.SeedEstimates.RootWire

/-!
# Transport of the nominated source on the placed wire

Trmark 190–218 and 397–425. The room translates the original vertex
by its issued label. Apply the shift of the rooted source after that
translation, and retain it along the given horizontal path.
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

local instance placedCuspDigit : Digit := ⟨2, Nat.prime_two⟩

local instance placedCuspConnected {S : Bottom} {c : S.A} [ConnectedSpace (PrimeSpectrum S.C.B)] :
    ConnectedSpace (PrimeSpectrum (S.withVertex c).C.B) :=
  inferInstanceAs (ConnectedSpace (PrimeSpectrum S.C.B))

variable [Tangent.Current] {R₀ W : Type} [CommRing R₀] [CommRing W] {E : Edge R₀ W}
    {b₀ : R₀ →+* ℂ} {u₀ : W →+* ℂ} {a₀ : Ray E.A}
    {C : Extension E} {h₀ : E.Runs a₀ b₀ u₀}
    {O : VariationTuple} {B : TensorBand} {V : TensorPresentation O B.n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire B ℓ σ} {l : w.Letters} {α : l.Program}
    {Z : Hall} {X : ArithmeticSystem 2 Z B.n} {integral : X.Integral}
    {tower : ArithmeticSystem.TorsorFrame integral} {n : ℕ}
    (d : Source C h₀ V tower n α) (r : w.AtRoom 0)
    {K : Type} [Field K] [NumberField K] {ψ : K →+* qbar}
    {D : ℕ} {v : Emb qbar} {J : Type} [Fintype J] {j : w.A ↪ J}
    {e : J → ℕ+} {h : J → ℝ} {z w₁ : J → completedAt v.base}
    {τ : completedAt v.base →+* ℂ} {d₀ : completedAt v.base}
    (q : ArchSlice.Wire.RootPath v τ d₀) (a : w.Placed ψ D v j e h z w₁)
    (start : z ∘ j = Pi.single (w.s.ι none) d₀)
    {R I : Type} [CommRing R] (φ : R →+* w.S.A) (u : I → Rˣ) {N : ℕ}
    (paid : PaidUnits w.U w.M N (fun i => Units.map φ.toMonoidHom (u i)) w.w)

local notation "ξ" => (fun _ : Unit => d₀)
local notation "x₀" => τ.comp (evalRingHom v.cHom (0 : Unit → completedAt v.base))
local notation "x₁" => q.α.comp (Subring.subtype (absoluteRing v.cHom ξ))
local notation "C₀" => (absoluteRing v.cHom z ⊓ absoluteRing v.cHom w₁)
local notation "x" => atParameter τ (σ := v.cHom) (z := z) (B := C₀) inf_le_left
local notation "y" => atParameter τ (σ := v.cHom) (z := w₁) (B := C₀) inf_le_right

/-- Pass through the chosen room into the nominated source and continue
on the very path projected to the horizontal chart. The root argument
is nonzero by `a.both.first_ne` and `start`. -/
theorem at_placed_cusp [ConnectedSpace (PrimeSpectrum r.lift.r.D)]
    [ConnectedSpace (PrimeSpectrum w.S.C.B)] (L : (a.chart φ u paid).Above τ) :
    let m := r.lift.normalized v.cHom
    let b := sol (restrictLine (r.lift.regularBase v.cHom) q.regular) (m.map x₀)
    let t := (r.lift.frameSection v.cHom ξ (r.absolute a start)).map x₁
    let t' := sol (restrictLine (r.lift.puncturedBase v.cHom ξ
      (r.absolute a start)) q.punctured) t
    let s : Sol (a.vertex 0) w.M.F.A := ⟨a.sheet 0, fun _ => rfl⟩
    (∀ f, m.map x₀ f = τ (v.cHom (MvPowerSeries.constantCoeff (r.lift.δ f)))) ∧
    (∃ h : b.toRingHom r.lift.r.peg ≠ 0, RoomMarks.mark r.lift.r b.toRingHom h = t.toRingHom) ∧
    d.nom.1 = w.M.F.push (d.shift * r.g) (vertexMarking
      (M := w.M.atVertex r.c r.clear r.order r.pitch) (U := w.U.withVertex r.c) r.lift) ∧
    w.M.F.push (d.shift * r.g) t'.toRingHom = (w.M.F.pushSol d.shift (s.map x)).toRingHom ∧
    sol (restrictLine (a.vertex 0) L) (w.M.F.pushSol d.shift (s.map x)) =
      w.M.F.pushSol d.shift (s.map y) ∧
    (∀ f, w.M.F.pushSol d.shift (s.map y) f =
      τ (eval v.cHom w₁ (rename j (w.s.run (d.nom.1 f))))) ∧
    HEq ((a.chart φ u paid).project τ L)
      (restrictLine φ (restrictLine (algebraMap w.S.A w.S.C.B) (restrictLine (a.vertex 0) L))) := by
  intro m b t t' s
  have ht := r.through q a start L
  refine ⟨ht.1, ht.2.1, ?_, ?_, ?_, ?_, a.project_vertex φ u paid τ L 0⟩
  · exact d.initial_shift.symm.trans ((congrArg (w.M.F.push d.shift) r.marked).trans
      (w.M.F.push_mul d.shift r.g _).symm)
  · exact (w.M.F.push_mul d.shift r.g t'.toRingHom).trans
      (congrArg (w.M.F.push d.shift) ht.2.2.1)
  · exact (sol_comp (restrictLine (a.vertex 0) L) (s.map x)
      (w.M.F.act d.shift⁻¹).toAlgHom).trans
        (congrArg (w.M.F.pushSol d.shift) ht.2.2.2)
  · intro f
    exact congrArg (fun z' => τ (eval v.cHom w₁ (rename j (w.s.run z'))))
      (DFunLike.congr_fun d.initial_shift f)

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source
