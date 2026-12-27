import SectionConjecture.LogBound.TraceCharts.VertexSlice
import SectionConjecture.LogBound.TraceCharts.GateHolo

/-!
# Holomorphic gates along a route of the joint graph

Read the same central sheet at every occurrence of a vertex. The
continued markings depend holomorphically on a lift of the graph.
Frame relabellings, angular samples and shears stay fixed on that lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ) (vertices : Λ₀ → J)

local notation "N₁" => C.P.Cover B.ring
local notation "rAt" i => R.room (frames i) (levels i) (vertices i)
local notation "cmAt" i => R.centreMap (frames i) (levels i) (vertices i)
local notation "sheetAt" i => R.sheet (frames i) (levels i) (vertices i)
local notation "Joint" => (⨂[N₁] i, sheetAt i)

local notation "xb" => R.coverReading paths frames levels vertices
local notation "cb" => R.chartReading paths frames levels vertices
local notation "δb" i => R.roomReading paths frames levels vertices i
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))

local notation "levelAt" i => R.lineLevel (frames i) (levels i)

variable {I₀ Λ : Type} [Fintype I₀] [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ ρ₀ : ℝ} {V₀ : Set (I₀ → ℂ)}

/-- The single-disc conditions on a point of the joint graph. -/
def discAt (H₀ L₀ : ℝ) (b : (Joint →+* ℂ) → ℂ → R.M.D.R →+* ℂ) (u : Joint →+* ℂ) :
    Prop :=
  b u 0 = (cb u).comp R.M.D.ev ∧
    ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) →
      (∀ a, b u s (algebraMap R.M.A.R[X] R.M.D.R a) = eval₂ (cb u) s a) ∧
      (∀ t, AnalyticAt ℂ (fun s => b u s t) s) ∧
      VertexBounds R.M.centre R.M.line.holes H₀ L₀ (b u s)

omit [DecidableEq Λ₀] in
/-- Choose one disc per point of the translated cover. It is then
shared by all the room readings over that point. The same growth
bound remains available to estimate the entries of the gates. -/
theorem exists_graphDiscs [Finite J] (i : Λ₀)
    {P₀ : ℝ → (N₁ →+* ℂ) → Prop} (hP : Growth P₀) :
    ∃ H₀ ≥ (1 : ℝ), ∃ Q₀ : ℝ → (R.M.D.R →+* ℂ) → Prop, Growth Q₀ ∧
      ∀ L₀ ≥ (0 : ℝ), ∃ b : (N₁ →+* ℂ) → ℂ → R.M.D.R →+* ℂ,
        ∀ u : Joint →+* ℂ, P₀ L₀ (xb u) →
          R.discAt paths frames levels vertices H₀ L₀ (b ∘ xb) u ∧
          ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → Q₀ L₀ (b (xb u) s) := by
  have := R.M.D.etale
  let incl := (C.P.fromSpread B.ring).comp R.M.A.incl
  have clear (j) (t) (ht : t ∈ R.M.line.holes) (hne : t ≠ R.M.centre j) :
      IsUnit (incl (R.M.D.ev (R.M.centre j - t))) := by
    change IsUnit (R.coverBase (R.M.centre j - t))
    rw [map_sub]
    exact R.clear_vertex (frames i) (levels i) j t ht hne
  obtain ⟨H, hH, Q, hQ, h⟩ := EtaleLift.moving_vertices R.M.D.ev R.M.D.zero
    incl hP R.M.centre R.M.line.holes clear
  refine ⟨H, hH, Q, hQ, ?_⟩
  intro L hL
  let b (x : N₁ →+* ℂ) := if hx : P₀ L x then (h L hL x hx).choose
    else fun _ : ℂ => x.comp R.coverBase
  refine ⟨b, fun u hu => ?_⟩
  have he : b (xb u) = (h L hL (xb u) hu).choose := dite_eq_left hu
  obtain ⟨h₀, hs⟩ := (h L hL (xb u) hu).choose_spec
  unfold discAt
  simp only [Function.comp_apply, he]
  exact ⟨⟨h₀, fun s h => ⟨(hs s h).1, (hs s h).2.1, (hs s h).2.2.2⟩⟩,
    fun s h => (hs s h).2.2.1⟩

omit [DecidableEq Λ₀] in
/-- Restrict the projection condition of a holomorphic lift to the
translated cover, so its growth hypothesis applies. -/
theorem coverReading_over (u : Joint →+* ℂ) {ξ : Localization.Away C.P.d →+* ℂ}
    (hu : ∀ r, u (algebraMap (Localization.Away C.P.d) Joint r) = ξ r)
    (r : Localization.Away C.P.d) :
    xb u (algebraMap (Localization.Away C.P.d) N₁ r) = ξ r := by
  change u (algebraMap N₁ Joint _) = _
  rw [← IsScalarTower.algebraMap_apply]
  exact hu r

/-- The marking read by a moving gate at this angular sample. -/
def sampleMark (b : (Joint →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ) (i : Λ₀)
    (ζ : Circle) (θ : Λ → Circle) (q₀ : (levelAt i).A →+* ℂ) (u : Joint →+* ℂ) :
    (levelAt i).A →+* ℂ :=
  let rot : ℂ := if R.M.centre (vertices i) ∈ R.M.line.holes then ζ else 0
  let t := fun w => rot * scale e W iκ w
  let P := RoomMarks.baseFamily (rAt i) (b u ∘ scale e W iσ) t ((xb u).comp (cmAt i))
  RoomMarks.continued (rAt i) P ρ ((δb i) u) q₀ (ray θ 1)

local notation "sm" => R.sampleMark paths frames levels vertices

theorem differentiableOn_sampleMark (u : (I₀ → ℂ) → Joint →+* ℂ)
    (b : (Joint →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hV : IsOpen V₀) (hu : ∀ z ∈ V₀, ∀ d, AnalyticAt ℂ (fun w => u w d) z)
    (hb : ∀ z ∈ V₀, R.discAt paths frames levels vertices H₀ L₀ b (u z))
    (hρ : 1 < ρ) (hlt : ρ < ρ₀)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ₀, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (i : Λ₀) (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    (ζ : Circle) (θ : Λ → Circle) (q₀ : (levelAt i).A →+* ℂ) (f : (levelAt i).A) :
    DifferentiableOn ℂ (fun z => sm b e W iσ iκ ρ i ζ θ q₀ (u z) f) V₀ := by
  intro z hz
  refine (R.differentiableAt_sample paths frames levels vertices i u (b ∘ u)
    ?_ ?_ ?_ hρ hlt hr hσ hκ hs hk ζ θ q₀ f).differentiableWithinAt
  · filter_upwards [hV.mem_nhds hz] with w hw d
    exact hu w hw (algebraMap N₁ Joint (C.P.fromSpread B.ring (R.M.A.incl d)))
  · intro d
    exact (hu z hz (R.roomToJoint paths frames levels vertices i d)).continuousAt
  · filter_upwards [hV.mem_nhds hz] with w hw
    exact hb w hw

section Route

variable {S : Bottom} {M : MarkedChart S} {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {l : ℕ}

/-- Holomorphy of a moving gate on a lift of the joint graph.
The fixed maps `pull` can change the marking by any frame element
at any occurrence of the same vertex. -/
theorem holo_sampleGate (u : (I₀ → ℂ) → Joint →+* ℂ)
    (b : (Joint →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hV : IsOpen V₀) (hu : ∀ z ∈ V₀, ∀ d, AnalyticAt ℂ (fun w => u w d) z)
    (hb : ∀ z ∈ V₀, R.discAt paths frames levels vertices H₀ L₀ b (u z))
    (hρ : 1 < ρ) (hlt : ρ < ρ₀)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ₀, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (idx : Fin (l + 1) → Λ₀)
    (hκ : ∀ j, (e iκ).val = Nat.card (Γ (levels (idx j))))
    (ζ : Fin (l + 1) → Circle) (θ : Λ → Circle)
    (q₀ : ∀ j, (levelAt (idx j)).A →+* ℂ)
    (pull : ∀ j, M.F.A →+* (levelAt (idx j)).A)
    (τ : qbar →+* ℂ) (act : M.G → Equiv.Perm Y₀) (d m : ℕ)
    (shear : Fin (l + 1) → Equiv.Perm Y₀) :
    Holo V₀ fun z => (gate (M := M) τ act d m shear fun j =>
      (sm b e W iσ iκ ρ (idx j) (ζ j) θ (q₀ j) (u z)).comp (pull j)).val := by
  exact holo_gate (M := M) act d m shear τ
    (fun j z => (sm b e W iσ iκ ρ (idx j) (ζ j) θ (q₀ j) (u z)).comp (pull j))
    (fun j f => R.differentiableOn_sampleMark paths frames levels vertices u b
      hV hu hb hρ hlt hr hσ hs hk (idx j) (hκ j) (ζ j) θ (q₀ j) (pull j f))

end Route

section Tower

variable [DecidableEq J] {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {l b₀ : ℕ}

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))
local notation "sample" => R.sampleMark allPaths allFrames allLevels Prod.snd

/-- For the product of the frame tower with the named vertices, all
slots along a route have the same torsor. Read those slots with the
chosen frame changes on the actual marked block. -/
theorem holo_markedGate (u : (I₀ → ℂ) → Towers →+* ℂ)
    (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hV : IsOpen V₀) (hu : ∀ z ∈ V₀, ∀ d, AnalyticAt ℂ (fun w => u w d) z)
    (hb : ∀ z ∈ V₀, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b (u z))
    (hρ : 1 < ρ) (hlt : ρ < ρ₀)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ₀, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (i : Λ₀) (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i) (v : R.M.D.R →+* qbar)
    (pr : Fin (l + 1) → J) (g : J → (Γ (levels i)))
    (ζ : Fin (l + 1) → Circle) (θ : Λ → Circle) (q₀ : (levelAt i).A →+* ℂ)
    (τ : qbar →+* ℂ) (act : (Γ (levels i)) → Equiv.Perm Y₀) (d m : ℕ)
    (shear : Fin (l + 1) → Equiv.Perm Y₀) :
    Holo V₀ fun z =>
      (gate (M := R.marked (frames i) h₀ hi v) τ act d m shear fun j =>
        (levelAt i).push (g (pr j)) (sample b e W iσ iκ ρ (i, pr j) (ζ j) θ q₀ (u z))).val := by
  exact R.holo_sampleGate (M := R.marked (frames i) h₀ hi v)
    allPaths allFrames allLevels Prod.snd u b hV hu hb hρ hlt hr hσ hs hk
    (fun j => (i, pr j)) (fun _ => hκ) ζ θ (fun _ => q₀)
    (fun j => ((levelAt i).act (g (pr j))⁻¹).toAlgHom.toRingHom) τ act d m shear

end Tower

end BlockModel
end SectionConjecture.LogBound.TraceCharts
