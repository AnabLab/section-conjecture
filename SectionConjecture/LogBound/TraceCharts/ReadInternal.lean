import SectionConjecture.LogBound.TraceCharts.ReadFrozen
import SectionConjecture.LogBound.TraceCharts.FreeInputs
import SectionConjecture.LogBound.InternalSheets.RaySlots

/-!
# The common Taylor identity on the chosen row

Trmean 316–323. Use the actual root slots of the internal list
on the original palette. The free roots agree on the full ray,
with no restriction on the phases of the cusp and sigma.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.Perturbation

open SAV AV Filter Topology Vertical Vertical.Family Trace TraceRows Projection.Geometry
open Counterexample.Coordinates LocalSplitting.Receiver InverseChart
open OAI.NumberTheory.Transcendence

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p} [Algebra P.F ℂ] [Algebra k ℂ]
  (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)
  (D : Perturbation P) {T : OriginChart (target P)} {σ : Type} {u : σ → T.R}
  (ν : Parameters T.origin u)
  {den : T.R} (B : PairPatch T den (u ∘ ν.index) ν.coord)
  (v : D.W.R →ₐ[k] B.A)
  (hpoint : (target P).map v (chartPoint D.W) = (target P).map B.right (chartPoint T))

open MovingGates LocalSplitting Specialize VolumeComparison Puiseux
open LocalSplitting.Receiver.Pullback
open scoped Classical

variable (H : B.RightData) (e : ν.J ≃ Fin P.a)
  (he : ∀ i, H.args (.inr i) = v (D.params (e i)))
  (E : Type) [CommRing E] [Algebra (Localization.Away den) E]
  [Algebra.Etale (Localization.Away den) E]
  {J : Type} [Fintype J] {d : Axes J}
  {F : IntermediateField ℚ qbar} (τ : qbar →+* ℂ)
local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC
local notation "baseR" => Localization.Away den

open OAI.Analysis.Harmonic PriceRows RowLaws SignedSamples InternalSheets
open scoped OAI.Analysis.Harmonic

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n : ℕ} {q₀ : ℝ} {c : RowLaws.Parameters} {A : Type}
  {m : A → MarkedRows hk b j n q₀ (c.ordinary + c.privateDim)} {K : ℝ}
  (p₀ : CommonAxes m P.a K) (o : p₀.slots.Outer b) (t : UnitAddTorus (Fin P.a)) (i : A)
  (ψ : J ↪ (m i).L) {e₀ : J → ℕ+} (he₀ : (m i).e ∘ ψ = e₀)
  (δ : ν.J → J) (hd : ∀ i, δ i ∈ d.free)
  (hδ : ∀ j, ψ (δ (e.symm j)) = p₀.axis i j)

local notation "phases" => Prod.snd (palette (m i) (p₀.slots.recover b (o, i, t)))
local notation "args" => Axes.common F e₀ δ hd

include he hpoint he₀ hδ in
set_option maxHeartbeats 400000 in
/-- The input of `assigned_ordered` at the displaced common point.
The same observation determines both the point and the chosen slots. -/
theorem read_internal {q : ringC →+* qbar}
    (y : J → ℂ) (hy : ∀ j ∈ d.free, y j = tint (m i).e (m i).S phases (ψ j))
    (x : B.A →ₐ[k] ℂ)
    (hx : (τ.comp q).comp inc = x.toRingHom)
    (hr : x.comp B.right = T.atZero ℂ)
    {f : T.R} (hchart : (algebraMap k (Localization.Away f)).FormalChart
      (algebraMap T.R (Localization.Away f) ∘ (u ∘ ν.index))) (hx₀ : x (B.left f) ≠ 0)
    (a : Space P.a) (ha : T.point (x.comp B.left) = pointAt hincl (targetCart P) D.q.lie a) :
    letI := Pullback.coordinates (k := k) B.plus.toRingHom E H.args
    ∀ l : Receiver.Lift k q (freeze (X := ν.J)), ∀ᶠ z : ℂ in 𝓝 0,
      (((readPoint l args τ (z • y)).comp (fromCover B.plus.toRingHom E)).comp
        (algebraMap baseR E)).comp (algebraMap T.R baseR) =
          chartValue T (pointAt hincl (targetCart P) D.q.lie (a + D.q.κ (p₀.ray o t i z))) := by
  let := Pullback.coordinates (k := k) B.plus.toRingHom E H.args
  intro l
  have h := read_frozen hincl D ν B v hpoint H e he E args τ
    (fun j => finite_power e₀ (δ j)) x hx hr hchart hx₀ a ha l
  have hray := p₀.eval_ray o t i d ψ he₀ (δ ∘ e.symm) (fun i => hd _) hδ y hy τ
  have ht : Tendsto (fun z : ℂ => z • y) (𝓝 0) (𝓝 0) := by
    have hz : Continuous (fun z : ℂ => z • y) := continuous_id.smul continuous_const
    simpa only [zero_smul] using hz.tendsto (0 : ℂ)
  filter_upwards [ht.eventually h] with z hz
  rw [← congrFun hray z]
  exact hz

end SectionConjecture.LogBound.TraceCharts.Perturbation
