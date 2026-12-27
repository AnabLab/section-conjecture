import SectionConjecture.LogBound.TraceCharts.ContinuedRay
import SectionConjecture.LogBound.TraceCharts.RouteSample
import SectionConjecture.LogBound.TraceCharts.BlockWindow

/-!
# Changing the angular variables of a moving gate

Trperiod 981–1013 and trmean 316–323. The level marking on the
graph depends only on the actual two sampled values. The polydisks
supporting the two continuations may have different dimensions.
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

variable {Λ Λ' : Type} [Fintype Λ] [Fintype Λ'] {e : Λ → ℕ+} {W : Λ → ℝ}
  {e' : Λ' → ℕ+} {W' : Λ' → ℝ} {iσ iκ : Λ} {jσ jκ : Λ'} {H₀ L₀ ρ ρ' : ℝ}

local notation "sm" => R.sampleMark paths frames levels vertices

/-- The actual sigma and cusp arguments along the ray determine the
marking at a vertex, independently of all unused variables. -/
theorem sampleMark_congr (u : Joint →+* ℂ) (b : (Joint →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : R.discAt paths frames levels vertices H₀ L₀ b u)
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hρ' : 1 < ρ')
    (hr' : ∀ z ∈ ball (0 : Λ' → ℂ) ρ', ∀ l, H₀ * (1 + L₀) < W' l →
      ‖scale e' W' l z‖ ^ (e' l).val < exp (-H₀ * (1 + L₀)))
    (hσ' : e' jσ = 1) (hs' : H₀ * (1 + L₀) < W' jσ) (hk' : H₀ * (1 + L₀) < W' jκ)
    (i : Λ₀) (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    (hκ' : (e' jκ).val = Nat.card (Γ (levels i)))
    (ζ : Circle) (θ : Λ → Circle) (θ' : Λ' → Circle)
    (hsame : tint e W θ iσ = tint e' W' θ' jσ) (ht : tint e W θ iκ = tint e' W' θ' jκ)
    (q₀ : (levelAt i).A →+* ℂ) :
    sm b e W iσ iκ ρ i ζ θ q₀ u = sm b e' W' jσ jκ ρ' i ζ θ' q₀ u := by
  let inc : (sheetAt i) →ₐ[N₁] Joint := PiTensorProduct.singleAlgHom (R := N₁)
    (A := fun t => R.sheet (frames t) (levels t) (vertices t)) i
  let δ : Sol (xb u) (sheetAt i) :=
    ⟨u.comp inc.toRingHom, fun x => congrArg u (inc.commutes x)⟩
  have h := R.sampled_room (frames i) (levels i) (vertices i) δ hb.1
    (fun s h => (hb.2 s h).2) hρ hr hσ hκ hs hk ζ
  have h' := R.sampled_room (frames i) (levels i) (vertices i) δ hb.1
    (fun s h => (hb.2 s h).2) hρ' hr' hσ' hκ' hs' hk' ζ
  refine RoomMarks.continued_ray_congr (rAt i) h.2.2.2.1.some h'.2.2.2.1.some
    hρ hρ' ((δb i) u) h.2.2.2.2.1 h'.2.2.2.2.1 q₀ θ θ' ?_
  intro t _
  simp only [RoomMarks.baseFamily, Function.comp_apply, scale_ray, hsame, ht]

end BlockModel
end SectionConjecture.LogBound.TraceCharts
