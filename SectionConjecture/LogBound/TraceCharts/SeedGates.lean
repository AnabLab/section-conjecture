import SectionConjecture.LogBound.TraceCharts.SeedMark
import SectionConjecture.LogBound.TraceCharts.VertexSlice
import SectionConjecture.LogBound.TraceCharts.GateHolo
import SectionConjecture.LogBound.InternalSheets.SharedSlot

/-!
# Moving gates on the joint marking cover of all the seed lines

Trmean 217–250 and 316–323. One point of the full graph is read at
the seed and vertex of each visit. The gate and its inverse are
holomorphic in this point. Changing the ambient slots preserves the
full gate if both sampled arguments agree.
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
local notation "N₁" => C.P.Cover B.ring

/-- One disc per seed on the translated cover, independent of the
marking in the fibre. -/
abbrev Discs := ∀ i, (N₁ →+* ℂ) → ℂ → (a.line i).M.D.R →+* ℂ

variable {Λ : Type} [Fintype Λ] {H₀ L₀ : ℝ} (b : a.Discs)


/-- All the lines satisfy the same radius condition at the given lift. -/
def onDiscs (H₀ L₀ : ℝ) (u : Towers →+* ℂ) : Prop :=
  ∀ i, (a.line i).seedDiscAt H₀ L₀ (AtOrder.base a F levels e₀ he₀ u)
    (b i (AtOrder.base a F levels e₀ he₀ u))

/-- The continuation at a named vertex of a specific seed. -/
def readAt (i : S) (j : J i) (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ)
    (ζ : Circle) (θ : Λ → Circle)
    (q₀ : ((a.line i).seedLevel (F i) (levels i)).A →+* ℂ) (u : Towers →+* ℂ) :
    ((a.line i).seedLevel (F i) (levels i)).A →+* ℂ :=
  (a.line i).seedSample (he₀ i) j (AtOrder.point a F levels e₀ he₀ u ⟨i, j⟩)
    (b i (AtOrder.base a F levels e₀ he₀ u)) e W iσ iκ ρ ζ θ q₀

variable {I₀ : Type} [Fintype I₀] {V₀ : Set (I₀ → ℂ)}
  {ρ ρ₀ : ℝ} {e : Λ → ℕ+} {W : Λ → ℝ} {iσ iκ : Λ}

/-- Composition with a graph lift only evaluates holomorphic coordinates
of that lift before applying the single-line continuation theorem. -/
theorem readAt_holo (u : (I₀ → ℂ) → Towers →+* ℂ)
    (hV : IsOpen V₀) (hu : ∀ z ∈ V₀, ∀ y, AnalyticAt ℂ (fun w => u w y) z)
    (hb : ∀ z ∈ V₀, a.onDiscs F levels e₀ he₀ b H₀ L₀ (u z))
    (hρ : 1 < ρ) (hlt : ρ < ρ₀)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ₀, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = e₀.val) (i : S) (j : J i)
    (ζ : Circle) (θ : Λ → Circle)
    (q₀ : ((a.line i).seedLevel (F i) (levels i)).A →+* ℂ)
    (f : ((a.line i).seedLevel (F i) (levels i)).A) :
    DifferentiableOn ℂ (fun z => a.readAt F levels e₀ he₀ b i j e W iσ iκ ρ ζ θ q₀ (u z) f) V₀ := by
  intro z hz
  refine ((a.line i).seedDifferentiableAt_sample (he₀ i) j
    (fun w => AtOrder.base a F levels e₀ he₀ (u w))
    (fun w => AtOrder.point a F levels e₀ he₀ (u w) ⟨i,j⟩)
    (fun w => b i (AtOrder.base a F levels e₀ he₀ (u w)))
    ?_ ?_ ?_ hρ hlt hr hσ hκ hs hk ζ θ q₀ f).differentiableWithinAt
  · filter_upwards [hV.mem_nhds hz] with w hw d
    exact hu w hw (algebraMap N₁ Towers (C.P.fromSpread B.ring ((a.line i).M.A.incl d)))
  · intro d
    exact (hu z hz (PiTensorProduct.singleAlgHom (R := N₁) (A := AtOrder.sheet a F levels e₀ he₀)
      ⟨i,j⟩ ((a.line i).seedRes (he₀ i) j d))).continuousAt
  · filter_upwards [hV.mem_nhds hz] with w hw
    exact hb w hw i

variable [DecidableEq Λ] {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀] {l b₀ : ℕ}
  (i : S) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i) (v : (a.line i).M.D.R →+* qbar)
  (pr : Fin (l + 1) → J i) (g : J i → GL (F i).I (ZMod (2 ^ levels i)))
  (q₀ : ((a.line i).seedLevel (F i) (levels i)).A →+* ℂ) (τ : qbar →+* ℂ)
  (act : GL (F i).I (ZMod (2 ^ levels i)) → Equiv.Perm Y₀)
  (d m : ℕ) (shear : Fin (l + 1) → Equiv.Perm Y₀) (ω : Circle)
  (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ) (θ : Λ → Circle)
  {N₀ d₀ : ℕ}

local notation "M₀" => SeedLine.seedMarked (a.line i) (he₀ i) h₀ hi v
local notation "level₀" => SeedLine.seedLevel (a.line i) (F i) (levels i)

/-- One factor on the actual moving page, with all intermediate shears. -/
def movingSample (u : Towers →+* ℂ) (p : Fin N₀) (r : Fin d₀) :
    (Matrix (Y₀ × Bool × Fin d) (Y₀ × Bool × Fin d) ℂ)ˣ :=
  gate (M := M₀) τ act d m shear fun j =>
    (level₀).push (g (pr j)) (a.readAt F levels e₀ he₀ b i (pr j) e W iσ iκ ρ
      (ω ^ r.val) (angles iσ p θ) q₀ u)

local notation "value" => a.movingSample F levels e₀ he₀ b i h₀ hi v pr g q₀ τ act d m shear ω

/-- Both directions of the moving gate are holomorphic at the same
pair of phases on every lift of the common graph. -/
theorem movingSample_holo {ρ₀ : ℝ}
    (u : (I₀ → ℂ) → Towers →+* ℂ) (hV : IsOpen V₀)
    (hu : ∀ z ∈ V₀, ∀ y, AnalyticAt ℂ (fun w => u w y) z)
    (hb : ∀ z ∈ V₀, a.onDiscs F levels e₀ he₀ b H₀ L₀ (u z))
    (hρ : 1 < ρ) (hlt : ρ < ρ₀)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ₀, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = e₀.val) (p : Fin N₀) (r : Fin d₀) :
    (Holo V₀ fun z => (value e W iσ iκ ρ θ (u z) p r).val) ∧
      (Holo V₀ fun z => (value e W iσ iκ ρ θ (u z) p r)⁻¹.val) := by
  let γ := fun (j : Fin (l + 1)) z =>
    (level₀).push (g (pr j)) (a.readAt F levels e₀ he₀ b i (pr j) e W iσ iκ ρ
      (ω ^ r.val) (angles iσ p θ) q₀ (u z))
  have hγ (j : Fin (l + 1)) (f : (level₀).A) :
      DifferentiableOn ℂ (fun z => γ j z f) V₀ :=
    a.readAt_holo F levels e₀ he₀ b u hV hu hb hρ hlt hr hσ hs hk hκ i (pr j)
      (ω ^ r.val) (angles iσ p θ) q₀ ((level₀).act (g (pr j))⁻¹ f)
  exact ⟨holo_gate (M := M₀) act d m shear τ γ hγ, holo_gate_inv (M := M₀) act d m shear τ γ hγ⟩

/-- A different row layout with the same two actual arguments can
use the moving factor already fixed on the graph. -/
theorem movingSample_eq {Λ' : Type} [Fintype Λ'] [DecidableEq Λ']
    (v' : (a.line i).M.D.R →+* qbar) (e' : Λ' → ℕ+) (W' : Λ' → ℝ)
    (jσ jκ : Λ') (ρ' : ℝ) (θ' : Λ' → Circle)
    (u : Towers →+* ℂ) (hb : a.onDiscs F levels e₀ he₀ b H₀ L₀ u)
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hρ' : 1 < ρ')
    (hr' : ∀ z ∈ ball (0 : Λ' → ℂ) ρ', ∀ l, H₀ * (1 + L₀) < W' l →
      ‖scale e' W' l z‖ ^ (e' l).val < exp (-H₀ * (1 + L₀)))
    (hσ' : e' jσ = 1) (hs' : H₀ * (1 + L₀) < W' jσ) (hk' : H₀ * (1 + L₀) < W' jκ)
    (hκ : (e iκ).val = e₀.val)
    (hκ' : (e' jκ).val = e₀.val)
    (hne : iσ ≠ iκ) (hne' : jσ ≠ jκ)
    (hsame : tint e W θ iσ = tint e' W' θ' jσ) (ht : tint e W θ iκ = tint e' W' θ' jκ)
    (p : Fin N₀) (r : Fin d₀) :
    value e W iσ iκ ρ θ u p r =
      a.movingSample F levels e₀ he₀ b i h₀ hi v' pr g q₀ τ act d m shear ω
        e' W' jσ jκ ρ' θ' u p r := by
  obtain ⟨h₁, h₂⟩ := angles_tint_eq hne hne' hsame ht p
  have he (j : Fin (l + 1)) :
      a.readAt F levels e₀ he₀ b i (pr j) e W iσ iκ ρ (ω ^ r.val) (angles iσ p θ) q₀ u =
        a.readAt F levels e₀ he₀ b i (pr j) e' W' jσ jκ ρ' (ω ^ r.val) (angles jσ p θ') q₀ u :=
    (a.line i).seedSample_congr (he₀ i) (pr j) (AtOrder.point a F levels e₀ he₀ u ⟨i,pr j⟩)
      (b i (AtOrder.base a F levels e₀ he₀ u)) (hb i) hρ hr hσ hs hk hρ' hr' hσ' hs' hk' hκ hκ'
      (ω ^ r.val) _ _ h₁ h₂ q₀
  unfold movingSample
  simp_rw [he]
  rfl

end SeedLines
end SectionConjecture.LogBound.TraceCharts
