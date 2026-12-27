import SectionConjecture.LogBound.SeedEstimates.PlacedWire
import SectionConjecture.LogBound.MarkedCharts.RootTransport

/-!
# The chosen sheet of a wire at its nonzero cusp start

Trmark 397–425. Keep the original choice of frame translating the
sampled vertex. The same one-root argument serves every vertex. Its
value is independent of the positions used in the horizontal tuple.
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
    {p : Wire b ℓ σ} {K : Type} [Field K] [NumberField K] {ψ : K →+* qbar}
    {D : ℕ} {v : Emb qbar} {J : Type} [Fintype J] {j : p.A ↪ J}
    {e : J → ℕ+} {h : J → ℝ} {z w : J → completedAt v.base}
    {i : Fin (p.r.n + 1)}

/-- The room and translation used in the original formal marking
at this occurrence, before specializing the horizontal tuple. -/
structure AtRoom (p : Wire b ℓ σ) (i : Fin (p.r.n + 1)) where
  c : p.S.A
  clear : Clear p.S.C c p.M.q
  order : ℕ+
  pitch : Pitch p.S.C c p.M.G order
  lift : (p.M.atVertex c clear order pitch).RoomLift (p.U.withVertex c)
  g : p.M.G
  marked : (p.γ i).1 = p.M.F.push g
    (vertexMarking (M := p.M.atVertex c clear order pitch) (U := p.U.withVertex c) lift)

namespace AtRoom

variable (r : p.AtRoom i)

theorem original :
    vertexMarking r.lift = p.M.F.push r.g⁻¹ (p.γ i).1 := by
  erw [r.marked, ← p.M.F.push_mul r.g⁻¹ r.g, inv_mul_cancel, p.M.F.push_one]

variable (a : p.Placed ψ D v j e h z w)
    {d : completedAt v.base} (start : z ∘ j = Pi.single (p.s.ι none) d)
local notation "ξ" => (fun _ : Unit => d)

include a start in
theorem ray (f : p.M.F.A) :
    let y := p.M.F.act r.g f
    Absolute v.cHom ξ (r.lift.vertexPass (r.lift.r.take f)) ∧
      eval v.cHom ξ (r.lift.vertexPass (r.lift.r.take f)) =
        eval v.cHom z (rename j (p.marks i y)) := by
  have hz (k) (hk : k ≠ p.s.ι none) : (z ∘ j) k = 0 := by
    rw [start, Pi.single_eq_of_ne hk]
  have hd : (z ∘ j) (p.s.ι none) = d := by rw [start, Pi.single_eq_same]
  intro y
  have ha := p.issued_absolute ψ a.both.cover a.both.inputs D v a.both.first
    a.both.first_ne i y
  have ht := TateSeeds.fibre_at_start (U := p.U) p.s p.fits.kept v.cHom (z ∘ j)
    hz a.both.first_ne ((p.γ i).1 y) ha
  dsimp only at ht
  rw [hd] at ht
  erw [r.lift.vertexPass_take f, r.original, Torsor.push_apply, inv_inv, eval_rename]
  exact ht

include a start in
theorem absolute (f : p.M.F.A) :
    Absolute v.cHom ξ (r.lift.vertexPass (r.lift.r.take f)) :=
  (r.ray a start f).1

include a start in
theorem translated (f : p.M.F.A) :
    eval v.cHom ξ ((TateSeeds.fibre (p.U.withVertex r.c)).run
      (vertexMarking r.lift (p.M.F.act r.g⁻¹ f))) =
      eval v.cHom z (rename j (p.marks i f)) := by
  erw [eval_rename, ← r.lift.vertexPass_take (p.M.F.act r.g⁻¹ f)]
  have eq := (r.ray a start (p.M.F.act r.g⁻¹ f)).2
  simpa only [eval_rename, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel,
    map_one, AlgEquiv.one_apply] using eq

end AtRoom
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
