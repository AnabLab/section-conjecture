import SectionConjecture.LogBound.TraceCharts.SeedGates
import SectionConjecture.LogBound.PriceChange.ArithmeticMoving

/-!
# Moving tags with one frame group per seed

Trmean 217–250. The page, the program at each position and all shears
are fixed before an observation. Tags on both lists read one point of
the joint graph. The cusp slot has the same order on every page.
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

variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ} {b₀ : ℕ}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open SeedEstimates.ArchSlice (Moving)
open scoped Grid Alphabet

local instance beltSky : InterpolationSystem := recovery.sky

/-- The data of the walk prior to a choice of sheet or of the substitution
at a particular lift. All the intermediate permutations are retained. -/
structure BeltSource (b₀ : ℕ) (D : TensorBand) where
  /-- The factor of the joint marking used for this shot. -/
  i : S
  /-- Its level projects to the bottom. -/
  hi : b₀ ≤ levels i
  /-- A centre of the marked chart. -/
  v : (a.line i).M.D.R →+* qbar
  /-- The fallback for the marking outside the continuation region. -/
  q : ((a.line i).seedLevel (F i) (levels i)).A →+* ℂ
  /-- The number of steps. -/
  l : ℕ
  /-- The ordered list of vertices. -/
  pr : Fin (l + 1) → J i
  /-- The translation at every named vertex. -/
  g : J i → GL (F i).I (ZMod (2 ^ levels i))
  /-- Multiplier of the jet order. -/
  jets : ℕ
  /-- The representation on the page. -/
  act : ∀ a r, GL (F i).I (ZMod (2 ^ levels i)) →* Equiv.Perm (D.area a r)
  /-- The shears on that same page. -/
  sh : ∀ a r, Fin (l + 1) → Equiv.Perm (D.area a r)

variable {a F levels} {e₀ he₀}
  {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
  {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε) (η : ℝ) (n₀ r : ℕ)
  (f : ∀ j, a.BeltSource F levels b₀ (SeedEstimates.band ι₀ v.p j))
  (h₀ : 1 ≤ b₀) (b : a.Discs) (τ : qbar →+* ℂ) [DecidableEq Λ]
  (θ : Λ → Circle) {N₀ : ℕ}

local notation "page₀" => TensorBand.span n₀
local notation "tone₀" => TensorBand.tone κ η n₀ r

/-- The actual Fourier indices of a page, before preparation. -/
def beltTags (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ)
    (θ : Λ → Circle) (u : Towers →+* ℂ) (p : Fin N₀) :
    Tags (counter κ (melodies κ η) n₀) r (v.p.inputsOf ι₀) ℂ :=
  fun j => a.movingSample F levels e₀ he₀ b (f j).i h₀ (f j).hi (f j).v (f j).pr (f j).g
    (f j).q τ ((f j).act page₀ r) tone₀ ((f j).jets * tone₀) ((f j).sh page₀ r)
    1 e W iσ iκ ρ θ u p (0 : Fin 1)

local notation "tags₀" => beltTags (he₀ := he₀) v η n₀ r f h₀ b τ e W iσ iκ ρ θ

/-- Holomorphicity at each tag on every local lift of the joint cover. -/
theorem beltTags_holo {I₀ : Type} [Fintype I₀] {V₀ : Set (I₀ → ℂ)} {ρ₀ : ℝ}
    (u : (I₀ → ℂ) → Towers →+* ℂ) (hV : IsOpen V₀)
    (hu : ∀ z ∈ V₀, ∀ y, AnalyticAt ℂ (fun w => u w y) z)
    (hb : ∀ z ∈ V₀, a.onDiscs F levels e₀ he₀ b H₀ L₀ (u z))
    (hρ : 1 < ρ) (hlt : ρ < ρ₀)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ₀, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = e₀.val)
    (p : Fin N₀) (j : B₀ × Fin v.N) :
    (Holo V₀ fun z => ((tags₀) (u z) p j).val) ∧
      (Holo V₀ fun z => ((tags₀) (u z) p j)⁻¹.val) :=
  a.movingSample_holo F levels e₀ he₀ b (f j).i h₀ (f j).hi (f j).v (f j).pr (f j).g
    (f j).q τ ((f j).act page₀ r) tone₀ ((f j).jets * tone₀) ((f j).sh page₀ r)
    1 e W iσ iκ ρ θ u hV hu hb hρ hlt hr hσ hs hk hκ p (0 : Fin 1)

set_option maxHeartbeats 400000 in
/-- Transfer the whole tag family, including the inverse matrices,
using only the two common phases and the given sheet. -/
theorem beltTags_shared {Λ' : Type} [Fintype Λ'] [DecidableEq Λ']
    {e' : Λ' → ℕ+} {W' : Λ' → ℝ} {jσ jκ : Λ'} {ρ' : ℝ} (θ' : Λ' → Circle)
    (u : Towers →+* ℂ) (hb : a.onDiscs F levels e₀ he₀ b H₀ L₀ u)
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hρ' : 1 < ρ')
    (hr' : ∀ z ∈ ball (0 : Λ' → ℂ) ρ', ∀ l, H₀ * (1 + L₀) < W' l →
      ‖scale e' W' l z‖ ^ (e' l).val < exp (-H₀ * (1 + L₀)))
    (he : e iσ = e' jσ) (he' : e iκ = e' jκ) (hw : W iσ = W' jσ) (hw' : W iκ = W' jκ)
    (hκ : (e iκ).val = e₀.val)
    (hne : iσ ≠ iκ) (hne' : jσ ≠ jκ)
    (hsame : tint e W θ iσ = tint e' W' θ' jσ) (ht : tint e W θ iκ = tint e' W' θ' jκ)
    (p : Fin N₀) :
    (tags₀) u p = beltTags (he₀ := he₀) v η n₀ r f h₀ b τ e' W' jσ jκ ρ' θ' u p := by
  funext j
  exact a.movingSample_eq F levels e₀ he₀ b (f j).i h₀ (f j).hi (f j).v (f j).pr (f j).g
    (f j).q τ ((f j).act page₀ r) tone₀ ((f j).jets * tone₀) ((f j).sh page₀ r)
    1 e W iσ iκ ρ θ (f j).v e' W' jσ jκ ρ' θ' u hb hρ hr hσ hs hk
    hρ' hr' (he.symm.trans hσ) (hs.trans_eq hw) (hk.trans_eq hw')
    hκ ((congrArg PNat.val he'.symm).trans hκ) hne hne' hsame ht p (0 : Fin 1)

end SeedLines
end SectionConjecture.LogBound.TraceCharts
