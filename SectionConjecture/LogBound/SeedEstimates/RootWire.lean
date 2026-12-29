import SectionConjecture.LogBound.SeedEstimates.WireRoom

/-!
# From the limiting sheet through the cusp and along the issued wire

Trmark 190–218, 397–425. First choose the two paths of the root
direction, then project them at each room. At the horizontal start
the original translation of the sampled vertex gives exactly the
initial section of the placed wire. Append its horizontal path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts TraceCharts EndpointBase LevelFactors EtalePathAction
open scoped Grid Alphabet Classical

variable {v : Emb qbar} (τ : completedAt v.base →+* ℂ) (d : completedAt v.base)
local notation "ξ" => (fun _ : Unit => d)
local notation "A₀" => absoluteRing v.cHom (0 : Unit → completedAt v.base)
local notation "A₁" => absoluteRing v.cHom ξ
local notation "x₀" => τ.comp (evalRingHom v.cHom (0 : Unit → completedAt v.base))
local notation "y₁" => τ.comp (evalRingHom v.cHom ξ)

/-- A single pair of paths chosen before the wire and the vertex. -/
structure RootPath (v : Emb qbar) (τ : completedAt v.base →+* ℂ) (d : completedAt v.base) where
  α : Puiseux Unit qbar →+* ℂ
  inj : Function.Injective α
  fixed : ∀ x, α (HahnSeries.C x) = τ (v.cHom x)
  regular : Line (τ.comp (evalRingHom v.cHom (0 : Unit → completedAt v.base)))
    (α.comp (absoluteRing v.cHom (0 : Unit → completedAt v.base)).subtype)
  punctured : Line (α.comp (absoluteRing v.cHom (fun _ : Unit => d)).subtype)
    (τ.comp (evalRingHom v.cHom (fun _ : Unit => d)))

theorem rootPath : Nonempty (RootPath v τ d) := by
  obtain ⟨α, hi, hf, ⟨q⟩, ⟨q'⟩⟩ := through_root v.cHom τ ξ
  exact ⟨α, hi, hf, q, q'⟩

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {p : Wire b ℓ σ} {K : Type} [Field K] [NumberField K] {ψ : K →+* qbar}
    {D : ℕ} {J : Type} [Fintype J] {j : p.A ↪ J}
    {e : J → ℕ+} {h : J → ℝ} {z w : J → completedAt v.base}
    {i : Fin (p.r.n + 1)} (r : p.AtRoom i)

namespace AtRoom
local instance {S : Bottom} {c : S.A} [ConnectedSpace (PrimeSpectrum S.C.B)] :
    ConnectedSpace (PrimeSpectrum (S.withVertex c).C.B) :=
  inferInstanceAs (ConnectedSpace (PrimeSpectrum S.C.B))

variable {τ d} (q : RootPath v τ d) (a : p.Placed ψ D v j e h z w)
    (start : z ∘ j = Pi.single (p.s.ι none) d)

local notation "x₁" => q.α.comp (Subring.subtype A₁)
local notation "C₀" => (absoluteRing v.cHom z ⊓ absoluteRing v.cHom w)
local notation "x" => atParameter τ (σ := v.cHom) (z := z) (B := C₀) inf_le_left
local notation "y" => atParameter τ (σ := v.cHom) (z := w) (B := C₀) inf_le_right

theorem fixed (f : p.S.A) :
    q.α (r.lift.vertexPass (r.lift.r.take
      (algebraMap p.S.C.B p.M.F.A (algebraMap p.S.A p.S.C.B f)))) = τ (v.cHom (p.M.q f)) :=
  (congrArg q.α (r.lift.vertexPass_base f)).trans (q.fixed _)

/-- The section at the nonzero cusp start, and its transport along
the horizontal path. The same translation is used at every stage. -/
theorem through [ConnectedSpace (PrimeSpectrum r.lift.r.D)]
    [ConnectedSpace (PrimeSpectrum p.S.C.B)] (u : Line x y) :
    let n := r.lift.normalized v.cHom
    let b := sol (restrictLine (r.lift.regularBase v.cHom) q.regular) (n.map x₀)
    let t := (r.lift.frameSection v.cHom ξ (r.absolute a start)).map x₁
    let t' := sol (restrictLine (r.lift.puncturedBase v.cHom ξ
      (r.absolute a start)) q.punctured) t
    let s : Sol (a.vertex i) p.M.F.A := ⟨a.sheet i, fun _ => rfl⟩
    (∀ f, n.map x₀ f = τ (v.cHom (MvPowerSeries.constantCoeff (r.lift.δ f)))) ∧
    (∃ h : b.toRingHom r.lift.r.peg ≠ 0, RoomMarks.mark r.lift.r b.toRingHom h = t.toRingHom) ∧
    p.M.F.push r.g t'.toRingHom = (s.map x).toRingHom ∧
    sol (restrictLine (a.vertex i) u) (s.map x) = s.map y := by
  intro n b t t' s
  have : IsDomain (Puiseux J qbar) := CompositeHeights.coreDomain J qbar
  have ht := r.lift.carried v.cHom τ q.α ξ (r.absolute a start) q.regular q.punctured
  refine ⟨ht.1, ht.2.1, RingHom.ext fun f => ?_, restrictLine_sol _ _ _ u _ s⟩
  exact (ht.2.2 (p.M.F.act r.g⁻¹ f)).trans (congrArg τ (r.translated a start f))

end AtRoom
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
