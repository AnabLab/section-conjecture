import SectionConjecture.LogBound.TraceCharts.SampleCongr
import SectionConjecture.LogBound.InternalSheets.SharedSlot

/-!
# One complex moving factor for every label

Trmean 217–250 and 316–323. Freeze the two outer samples. The
resulting matrix is holomorphic on every graph lift. Reading the
level through any other block with the same samples gives the same
matrix, also at a different algebraic centre of the marked chart.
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
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))
local notation "levelAt" i => R.lineLevel (frames i) (levels i)
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H₀ L₀ : ℝ}

variable [DecidableEq J] {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {l b₀ : ℕ}

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))
local notation "sample" => R.sampleMark allPaths allFrames allLevels Prod.snd

variable (b : ((⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
  (i : Λ₀) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i) (v : R.M.D.R →+* qbar)
  (pr : Fin (l + 1) → J) (g : J → Γ (levels i))
  (q₀ : (R.lineLevel (frames i) (levels i)).A →+* ℂ) (τ : qbar →+* ℂ)
  (act : (Γ (levels i)) → Equiv.Perm Y₀)
  (d m : ℕ) (shear : Fin (l + 1) → Equiv.Perm Y₀) (ω : Circle)
  (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ) (θ : Λ → Circle)
  {N₀ d₀ : ℕ}

/-- A single entry of the table of complex moving factors. -/
def movingSample (u : Towers →+* ℂ) (a : Fin N₀) (r : Fin d₀) :
    (Matrix (Y₀ × Bool × Fin d) (Y₀ × Bool × Fin d) ℂ)ˣ :=
  gate (M := R.marked (frames i) h₀ hi v) τ act d m shear fun j =>
    (levelAt i).push (g (pr j)) (sample b e W iσ iκ ρ (i, pr j)
      (ω ^ r.val) (angles iσ a θ) q₀ u)

local notation "value" => R.movingSample paths frames levels b i h₀ hi v pr g q₀ τ act d m shear ω

/-- The same moving factor works on all holomorphic graph lifts. -/
theorem holo_movingSample {I₀ : Type} [Fintype I₀] {V₀ : Set (I₀ → ℂ)} {ρ₀ : ℝ}
    (u : (I₀ → ℂ) → Towers →+* ℂ) (hV : IsOpen V₀)
    (hu : ∀ z ∈ V₀, ∀ y, AnalyticAt ℂ (fun w => u w y) z)
    (hb : ∀ z ∈ V₀, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b (u z))
    (hρ : 1 < ρ) (hlt : ρ < ρ₀)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ₀, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = Nat.card (Γ (levels i))) (a : Fin N₀) (r : Fin d₀) :
    Holo V₀ fun z => (value e W iσ iκ ρ θ (u z) a r).val :=
  R.holo_markedGate paths frames levels u b hV hu hb hρ hlt hr hσ hs hk i hκ h₀ hi v
    pr g (fun _ => ω ^ r.val) (angles iσ a θ) q₀ τ act d m shear

/-- A different row layout with the same two actual arguments can
use the moving factor already fixed on the graph. -/
theorem movingSample_eq {Λ' : Type} [Fintype Λ'] [DecidableEq Λ']
    (v' : R.M.D.R →+* qbar) (e' : Λ' → ℕ+) (W' : Λ' → ℝ)
    (jσ jκ : Λ') (ρ' : ℝ) (θ' : Λ' → Circle)
    (u : Towers →+* ℂ) (hb : R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b u)
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hρ' : 1 < ρ')
    (hr' : ∀ z ∈ ball (0 : Λ' → ℂ) ρ', ∀ l, H₀ * (1 + L₀) < W' l →
      ‖scale e' W' l z‖ ^ (e' l).val < exp (-H₀ * (1 + L₀)))
    (hσ' : e' jσ = 1) (hs' : H₀ * (1 + L₀) < W' jσ) (hk' : H₀ * (1 + L₀) < W' jκ)
    (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    (hκ' : (e' jκ).val = Nat.card (Γ (levels i)))
    (hne : iσ ≠ iκ) (hne' : jσ ≠ jκ)
    (hsame : tint e W θ iσ = tint e' W' θ' jσ) (ht : tint e W θ iκ = tint e' W' θ' jκ)
    (a : Fin N₀) (r : Fin d₀) :
    value e W iσ iκ ρ θ u a r =
      R.movingSample paths frames levels b i h₀ hi v' pr g q₀ τ act d m shear ω
        e' W' jσ jκ ρ' θ' u a r := by
  obtain ⟨h₁, h₂⟩ := angles_tint_eq hne hne' hsame ht a
  have he (j : Fin (l + 1)) := R.sampleMark_congr allPaths allFrames allLevels Prod.snd u b hb
    hρ hr hσ hs hk hρ' hr' hσ' hs' hk' (i, pr j) hκ hκ'
    (ω ^ r.val) _ _ h₁ h₂ q₀
  unfold movingSample
  simp_rw [he]
  rfl

end BlockModel
end SectionConjecture.LogBound.TraceCharts
