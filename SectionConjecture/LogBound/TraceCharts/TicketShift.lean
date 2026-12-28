import SectionConjecture.LogBound.TraceCharts.SeedRoute

/-!
# Frame changes on the original joint tickets

In the H comparison (trmark 189–220, trmean 217–250), the preparation
uses a fixed diagram. Its coordinates in the issued frames can depend on
the raw ticket. A single change at each vertex must serve all visits to
that vertex. This file states the properties used on the analytic side.
The choice of the diagram and the verification on matched pairs are separate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Polynomial MovingGates

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open VolumeComparison Puiseux
open scoped Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "Towers" => AtOrder.joint a F levels e₀ he₀
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

/-- One change of frame per named vertex, at its own seed level. -/
abbrev VertexChanges := ∀ i, J i → GL (F i).I (ZMod (2 ^ levels i))

/-- The analytic data of a simultaneous normalization. The full raw ticket
is retained, even when different tickets give the same normalized frames. -/
structure TicketShift where
  /-- Changes used in the arithmetic wires, before either belt is prepared. -/
  raw : (AtOrder.joint a F levels e₀ he₀ →+* qbar) → a.VertexChanges F levels
  /-- Changes used when evaluating the tags on the joint cover. -/
  read : (AtOrder.joint a F levels e₀ he₀ →+* ℂ) → a.VertexChanges F levels
  /-- The complex and arithmetic descriptions agree on every embedded ticket. -/
  map (τ : qbar →+* ℂ) (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) :
    read (τ.comp u) = raw u
  /-- A change of constants preserving the base and rooms preserves the changes. -/
  same {u v} : a.SameReadings F levels e₀ he₀ u v → raw u = raw v
  /-- The same changes apply near a point of a continuous lift. -/
  local_read {X : Type} [TopologicalSpace X]
      (u : X → AtOrder.joint a F levels e₀ he₀ →+* ℂ) (x : X)
      (hu : ∀ y, ContinuousAt (fun w => u w y) x) :
    ∀ᶠ w in 𝓝 x, read (u w) = read (u x)

variable {a F levels e₀ he₀}

/-- The changes are constant along the germ used to evaluate an issued wire.
The lift may begin at a rebase of the arithmetic ticket. -/
theorem TicketShift.on_ray (δ : a.TicketShift F levels e₀ he₀)
    {u v : Towers →+* qbar} (hv : a.SameReadings F levels e₀ he₀ u v)
    (τ : qbar →+* ℂ) {J₁ : Type} [Fintype J₁]
    (graph : (J₁ → ℂ) → Towers →+* ℂ) (hstart : graph 0 = τ.comp v)
    {D₀ : Set (J₁ → ℂ)} (hD : D₀ ∈ 𝓝 0)
    (hgraph : ∀ y, ContinuousOn (fun w => graph w y) D₀) (x : J₁ → ℂ) :
    ∀ᶠ t : ℂ in 𝓝 0, δ.read (graph (t • x)) = δ.raw u := by
  have h := δ.local_read graph 0 (fun y => (hgraph y).continuousAt hD)
  rw [hstart, δ.map, ← δ.same hv] at h
  have ht : Tendsto (fun t : ℂ => t • x) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℂ => t • x) := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  exact ht.eventually h

end SeedLines
end SectionConjecture.LogBound.TraceCharts
