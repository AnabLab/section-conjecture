import SectionConjecture.LogBound.TraceCharts.MovingSample
import SectionConjecture.LogBound.TraceCharts.GraphRay

/-!
# Fourier readings in the shared moving factor

Trmean 217–250 and 316–323. Compare a row germ with a fixed
complex moving factor from another row. The two layouts use their
own radii and their own coordinates for the angular samples.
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
variable {H₀ L₀ : ℝ}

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
  {N₀ d₀ : ℕ}


open OAI.Analysis.Harmonic PriceRows RowLaws SignedSamples TraceRows FullRows
open scoped OAI.Analysis.Harmonic

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk₀ : 2 ≤ κ} {B₁ j₁ n₁ g₁ : ℕ} {q₁ : ℝ} {c₁ : RowLaws.Parameters}
  {slots : Slots c₁ g₁} (o : slots.Outer B₁) {A₁ : Type} (a₁ a₂ : A₁)
  (t₁ t₂ : UnitAddTorus (Fin g₁))
  {m₁ m₂ : MarkedRows hk₀ B₁ j₁ n₁ q₁ (c₁.ordinary + c₁.privateDim)}
  {js jc : m₁.L} {js' jc' : m₂.L} {ρ ρ' : ℝ}

local notation "p₁" => palette m₁ (slots.recover B₁ (o, a₁, t₁))
local notation "p₂" => palette m₂ (slots.recover B₁ (o, a₂, t₂))
local notation "w₂" => tint m₂.e m₂.S (Prod.snd p₂)
local notation "ref" => R.movingSample paths frames levels b i h₀ hi v pr g q₀ τ act d m shear ω

/-- A ray identity on the local tape gives the ray identity for the
fixed moving matrix on the reference layout. Only the two outer
slots are compared. -/
theorem movingSample_read_shared
    (hsig : SharedSlot slots m₁ m₂ js js') (hcusp : SharedSlot slots m₁ m₂ jc jc')
    (hne : js ≠ jc) (hne' : js' ≠ jc')
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : m₁.L → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < m₁.S l →
      ‖scale m₁.e m₁.S l z‖ ^ (m₁.e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : m₁.e js = 1) (hs : H₀ * (1 + L₀) < m₁.S js) (hk : H₀ * (1 + L₀) < m₁.S jc)
    (hρ' : 1 < ρ') (hr' : ∀ z ∈ ball (0 : m₂.L → ℂ) ρ', ∀ l, H₀ * (1 + L₀) < m₂.S l →
      ‖scale m₂.e m₂.S l z‖ ^ (m₂.e l).val < exp (-H₀ * (1 + L₀)))
    (hκ : (m₁.e jc).val = Nat.card (Γ (levels i)))
    (u : ℂ → Towers →+* ℂ)
    (hb : ∀ᶠ z in 𝓝 0, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b (u z))
    (v' : R.M.D.R →+* qbar) {J₁ : Type} [Fintype J₁]
    (d₁ : Axes J₁) (ψ : J₁ ↪ m₂.L) (G₀ : Air J₁ qbar (Y₀ × Bool × Fin d))
    (hloc : ∀ᶠ z in 𝓝 0, ∀ a : Fin N₀, ∀ r : Fin d₀,
      let y := ordinaryRay d₁ (FourierPump.read js' jc' ω w₂ a r ∘ ψ) z
      ∃ hg : AbsoluteGate τ y G₀,
        (gate (M := R.marked (frames i) h₀ hi v') τ act d m shear fun j =>
          (levelAt i).push (g (pr j)) (sample b m₂.e m₂.S js' jc' ρ' (i, pr j)
            (ω ^ r.val) (angles js' a (p₂).2) q₀ (u z))) = evalUnit τ y G₀ hg)
    (a : Fin N₀) (r : Fin d₀) :
    ∀ᶠ z in 𝓝 0,
      let y := ordinaryRay d₁ (FourierPump.read js' jc' ω w₂ a r ∘ ψ) z
      ∃ hg : AbsoluteGate τ y G₀,
        ref m₁.e m₁.S js jc ρ (p₁).2 (u z) a r = evalUnit τ y G₀ hg := by
  have h₁ := hsig.tint_eq o a₁ a₂ t₁ t₂
  have h₂ := hcusp.tint_eq o a₁ a₂ t₁ t₂
  obtain ⟨-, -, -, -, he, hS⟩ := hsig
  obtain ⟨-, -, -, -, he', hS'⟩ := hcusp
  filter_upwards [hb, hloc] with z hz h
  obtain ⟨hg, hgate⟩ := h a r
  refine ⟨hg, ?_⟩
  exact (R.movingSample_eq paths frames levels b i h₀ hi v pr g q₀ τ act d m shear ω
    m₁.e m₁.S js jc ρ (p₁).2 v' m₂.e m₂.S js' jc' ρ' (p₂).2 (u z) hz
    hρ hr hσ hs hk hρ' hr' (he.symm.trans hσ) (hs.trans_eq hS) (hk.trans_eq hS')
    hκ (by rw [← he']; exact hκ) hne hne' h₁ h₂ a r).trans hgate

end BlockModel
end SectionConjecture.LogBound.TraceCharts
