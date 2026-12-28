import SectionConjecture.LogBound.TraceCharts.RouteSample

/-!
# The joint graph lift along a prescribed cover reading

Trmean 243–250. Lift a point through the whole product of sheets
over the period chart. The projection along any continuous
displacement agrees locally with the prescribed cover point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open Filter Topology Trace TraceRows
open scoped TensorProduct

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace JointRead

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d

variable (Joint : Type) [CommRing Joint] [Algebra (C.P.Cover B.ring) Joint]
  [Algebra (Localization.Away C.P.d) Joint]
  [IsScalarTower (Localization.Away C.P.d) (C.P.Cover B.ring) Joint]
  [Algebra.Etale (Localization.Away C.P.d) Joint]

local notation "xb" => (fun u => RingHom.comp u (algebraMap N₁ Joint))

variable {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
  (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S)

omit [CharZero k] in
/-- A holomorphic lift through the given joint point. Its pullback by
`v` has exactly the translated reading `χ` near the initial parameter. -/
theorem exists_sheetLift_along (hS : IsOpen S)
    {Y₀ : Type} [TopologicalSpace Y₀] {y₀ : Y₀}
    (v : Y₀ → Space g) (hv : ContinuousAt v y₀) (hs : v y₀ ∈ S)
    (χ : Y₀ → N₁ →+* ℂ) (hχ : ∀ x, ContinuousAt (fun y => χ y x) y₀)
    (hρ : ∀ᶠ y in 𝓝 y₀, ∀ r, χ y (algebraMap R₁ N₁ r) = ev.ρ hx (v y) r)
    (u : Joint →+* ℂ) (hu : xb u = χ y₀) :
    ∃ Q : Space g → Joint →+* ℂ, Q (v y₀) = u ∧
      (∀ᶠ z in 𝓝 (v y₀), (∀ r, Q z (algebraMap R₁ Joint r) = ev.ρ hx z r) ∧
        ∀ d, AnalyticAt ℂ (fun w => Q w d) z) ∧
      ∀ᶠ y in 𝓝 y₀, xb (Q (v y)) = χ y := by
  have hu₀ (r : R₁) : u (algebraMap R₁ Joint r) = ev.ρ hx (v y₀) r := by
    rw [IsScalarTower.algebraMap_apply R₁ N₁ Joint]
    change xb u (algebraMap R₁ N₁ r) = _
    rw [hu, hρ.self_of_nhds]
  have hp : ∀ᶠ z in 𝓝 (v y₀), ∀ r, AnalyticAt ℂ (fun w => ev.ρ hx w r) z :=
    (hS.eventually_mem hs).mono fun _ hz r => ev.ρ_analyticAt hx r hz
  obtain ⟨Q, hQ, ha, -⟩ := EtaleLift.exists_lift (p := ev.ρ hx) hp u hu₀
  refine ⟨Q, hQ, ha, ?_⟩
  have := C.P.etale B.ring
  obtain ⟨_, -, -, huniq⟩ := EtaleLift.exists_lift (P := R₁) (T := N₁)
    (p := ev.ρ hx) hp (χ y₀) hρ.self_of_nhds
  have hq (x : N₁) : ContinuousAt (fun y => xb (Q (v y)) x) y₀ :=
    (ha.self_of_nhds.2 (algebraMap N₁ Joint x)).continuousAt.comp hv
  have hbase : ∀ᶠ y in 𝓝 y₀, ∀ r, xb (Q (v y)) (algebraMap R₁ N₁ r) = ev.ρ hx (v y) r :=
    (hv.eventually ha).mono fun y hy =>
      fun r => by
        change Q (v y) (algebraMap N₁ Joint _) = _
        rw [← IsScalarTower.algebraMap_apply]
        exact hy.1 r
  have h₁ := huniq v (fun y => xb (Q (v y))) y₀ hv rfl hq (by rw [hQ]; exact hu) hbase
  have h₂ := huniq v χ y₀ hv rfl hχ rfl hρ
  filter_upwards [h₁, h₂] with y hy hy' using hy.trans hy'.symm

end JointRead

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
local notation "R₁" => Localization.Away C.P.d
local notation "Joint" => (⨂[N₁] i, R.sheet (frames i) (levels i) (vertices i))
local notation "xb" => R.coverReading paths frames levels vertices

variable [Fintype Λ₀] [FiniteDimensional K L] {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
  (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S) (nWindows : ℕ)

local notation "Dg" => R.sheetGraph paths frames levels vertices ev hx nWindows

include nWindows in
/-- A holomorphic lift through the given joint point. Its pullback by
`v` has exactly the translated reading `χ` near the initial parameter. -/
theorem exists_sheetLift_along (hS : IsOpen S)
    {Y₀ : Type} [TopologicalSpace Y₀] {y₀ : Y₀}
    (v : Y₀ → Space g) (hv : ContinuousAt v y₀) (hs : v y₀ ∈ S)
    (χ : Y₀ → N₁ →+* ℂ) (hχ : ∀ x, ContinuousAt (fun y => χ y x) y₀)
    (hρ : ∀ᶠ y in 𝓝 y₀, ∀ r, χ y (algebraMap R₁ N₁ r) = ev.ρ hx (v y) r)
    (u : Joint →+* ℂ) (hu : xb u = χ y₀) :
    ∃ Q : Space g → Joint →+* ℂ, Q (v y₀) = u ∧
      (∀ᶠ z in 𝓝 (v y₀), (∀ r, Q z (algebraMap R₁ Joint r) = ev.ρ hx z r) ∧
        ∀ d, AnalyticAt ℂ (fun w => Q w d) z) ∧
      ∀ᶠ y in 𝓝 y₀, xb (Q (v y)) = χ y :=
  let _ : Algebra.Etale R₁ Joint :=
    (R.sheetGraph paths frames levels vertices ev hx nWindows).etale
  JointRead.exists_sheetLift_along Joint ev hx hS v hv hs χ hχ hρ u hu

end BlockModel
end SectionConjecture.LogBound.TraceCharts
