import SectionConjecture.LogBound.SeedEstimates.AlgebraicCap
import SectionConjecture.LogBound.SeedEstimates.RootWire

/-!
# Reading the full frame on the punctured line

At each place restrict its own continued section to the issued vertex.
Only at the complex place with the actual palette do we compare this
calculation with the value on the analytic cap.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit HodgeBounds PuiseuxBounds
open DiagramBounds FourierGates VolumeComparison Puiseux Arith ArchSlice
open MarkedCharts LevelFactors EtalePathAction PointEndpoint
open scoped Alphabet Classical

local instance issuedEndpointDigit : Digit := ⟨2, Nat.prime_two⟩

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
    {D : ℕ} {J : Type} [Fintype J] {j : w.A ↪ J}
    {e : J → ℕ+} {h : J → ℝ}

section Local

variable {v : Emb qbar} {z w₁ : J → completedAt v.base}
    (τ : completedAt v.base →+* ℂ) (a : w.Placed ψ D v j e h z w₁)

local notation "C₀" => (absoluteRing v.cHom z ⊓ absoluteRing v.cHom w₁)
local notation "x" => atParameter τ (σ := v.cHom) (z := z) (B := C₀) inf_le_left
local notation "y" => atParameter τ (σ := v.cHom) (z := w₁) (B := C₀) inf_le_right

/-- Project a full frame on the punctured line to the issued vertex
along the given local path. The first equality is supplied by the
root passage of `at_placed_cusp`. -/
theorem placed_reading [ConnectedSpace (PrimeSpectrum w.S.C.B)]
    (line : w.S.C.B →+* Z.A)
    (square : d.read.comp (algebraMap w.S.C.B w.M.F.A) =
      (algebraMap Z.A (tower.T n)).comp line)
    {b c : Z.A →+* ℂ} (ib : b.comp line = (x).comp (a.vertex 0))
    (ic : c.comp line = (y).comp (a.vertex 0))
    (L : Line x y) (Q : Line b c) (along : send line ib ic Q = restrictLine (a.vertex 0) L)
    (t : Sol b (tower.T n)) :
    let s : Sol (a.vertex 0) w.M.F.A := ⟨a.sheet 0, fun _ => rfl⟩
    (w.M.F.pushSol d.shift (s.map x)).toRingHom = t.toRingHom.comp d.read →
    ∀ f, sol Q t (d.read f) = τ (eval v.cHom w₁ (rename j (w.s.run (d.nom.1 f)))) := by
  intro s start
  have h₁ := EtalePathAction.natural line (seat _ ib) (seat _ ic)
    d.read square Q (w.M.F.pushSol d.shift (s.map x)) t start
  change (sol (send line ib ic Q) _).toRingHom = _ at h₁
  rw [along] at h₁
  have : IsDomain (Puiseux J qbar) := CompositeHeights.coreDomain J qbar
  have h₂ : sol (restrictLine (a.vertex 0) L) (w.M.F.pushSol d.shift (s.map x)) =
      w.M.F.pushSol d.shift (s.map y) :=
    (sol_comp (restrictLine (a.vertex 0) L) (s.map x)
      (w.M.F.act d.shift⁻¹).toAlgHom).trans
        (congrArg (w.M.F.pushSol d.shift) (restrictLine_sol _ _ _ L _ s))
  rw [h₂] at h₁
  intro f
  refine (RingHom.congr_fun h₁.symm f).trans ?_
  exact congrArg (fun a' => τ (eval v.cHom w₁ (rename j (w.s.run a'))))
    (DFunLike.congr_fun d.initial_shift f)

end Local

/-- At the complex argument the projected reading determines the
entire continued frame, since the level was chosen before reduction.
This uses no embedding of a finite completion into ℂ. -/
theorem arch_frame [ConnectedSpace (PrimeSpectrum E.A)] {b : R₀ →+* ℂ} {u : W →+* ℂ} {r : Ray E.A}
    {φ : Transit.Move} {x θ : Circle} {run : E.Runs r b u}
    {m : Sol u C.K} (he : d.Evaluates run x θ m φ)
    (faithful : Function.Injective d.deck) (j₀ : w.A ↪ J)
    (z : J → ℂ) (palette : z ∘ j₀ = w.palette (DiagramBounds.pair x θ))
    (g : Sol (u.comp d.map) (tower.T n))
    (read : ∀ f, g (d.read f) = eval σ z (rename j₀ (w.s.run (d.nom.1 f)))) :
    g.toRingHom = m.toRingHom.comp d.lift := by
  let g' : Sol (u.comp d.map) (tower.T n) :=
    ⟨m.toRingHom.comp d.lift, fun c => by
      rw [RingHom.comp_apply, show d.lift (algebraMap _ _ c) = _ from
        RingHom.congr_fun d.map_lift c]
      exact m.commutes _⟩
  suffices g = g' from congrArg Sol.toRingHom this
  apply RoomCap.read_injective w.M.F (tower.T n) d.read d.deck faithful d.push
  refine RingHom.ext fun f => ?_
  change g (d.read f) = m (d.lift (d.read f))
  rw [read, eval_rename, palette]
  exact he.2 f

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source
