import SectionConjecture.LogBound.TraceCharts.SeedBelt
import SectionConjecture.LogBound.TraceCharts.TicketShift

/-!
# Moving tags after a ticket-dependent change of frame

Normalize each raw joint ticket before the fixed translations of the
shot. The same vertex change is used for every visit and for both
embeddings of the common slots. On an open lift, freeze the changes
locally to apply the holomorphicity of the original tags and inverses.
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

local instance ticketSky : InterpolationSystem := recovery.sky

variable {a F levels e₀ he₀}

/-- Normalize the raw marking first, then apply the prescribed translation
of the shot. The order of multiplication is that of `Torsor.push_mul`. -/
def BeltSource.translate {D₀ : TensorBand} (w : a.BeltSource F levels b₀ D₀)
    (h : a.VertexChanges F levels) : a.BeltSource F levels b₀ D₀ :=
  { w with g := fun j => w.g j * h w.i j }

/-- Freeze one tuple of changes locally in the entries of a matrix. -/
private theorem TicketShift.holo {I₀ M : Type} [Fintype I₀] {V₀ : Set (I₀ → ℂ)}
    (δ : a.TicketShift F levels e₀ he₀) (u : (I₀ → ℂ) → Towers →+* ℂ)
    (hu : ∀ z ∈ V₀, ∀ y, AnalyticAt ℂ (fun w => u w y) z)
    (T : a.VertexChanges F levels → (I₀ → ℂ) → Matrix M M ℂ)
    (hT : ∀ g, Holo V₀ (T g)) :
    Holo V₀ (fun z => T (δ.read (u z)) z) := by
  intro i j z hz
  refine (hT (δ.read (u z)) i j z hz).congr_of_eventuallyEq_of_mem ?_ hz
  have h := δ.local_read u z fun y => (hu z hz y).continuousAt
  filter_upwards [mem_nhdsWithin_of_mem_nhds h] with w hw
  exact congrArg (fun g => T g w i j) hw

variable (δ : a.TicketShift F levels e₀ he₀)
  {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
  {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε) (η : ℝ) (n₀ r : ℕ)
  (f : ∀ j, a.BeltSource F levels b₀ (SeedEstimates.band ι₀ v.p j))
  (h₀ : 1 ≤ b₀) (b : a.Discs) (τ : qbar →+* ℂ) [DecidableEq Λ]
  (θ : Λ → Circle) {N₀ : ℕ}

local notation "page₀" => TensorBand.span n₀
local notation "tone₀" => TensorBand.tone κ η n₀ r

/-- The full tag family at a complex point of the joint graph. -/
def ticketTags (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ)
    (θ : Λ → Circle) (u : Towers →+* ℂ) (p : Fin N₀) :
    Tags (counter κ (melodies κ η) n₀) r (v.p.inputsOf ι₀) ℂ :=
  beltTags (he₀ := he₀) v η n₀ r (fun j => (f j).translate (δ.read u)) h₀ b τ e W iσ iκ ρ θ u p

local notation "tags₀" => ticketTags δ v η n₀ r f h₀ b τ e W iσ iκ ρ θ

/-- Holomorphicity at each tag on every local lift of the joint cover. -/
theorem ticketTags_holo {I₀ : Type} [Fintype I₀] {V₀ : Set (I₀ → ℂ)} {ρ₀ : ℝ}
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
      (Holo V₀ fun z => ((tags₀) (u z) p j)⁻¹.val) := by
  have hh := fun g : a.VertexChanges F levels =>
    beltTags_holo (e := e) (iσ := iσ) (iκ := iκ) v η n₀ r (fun j => (f j).translate g)
      h₀ b τ θ u hV hu hb hρ hlt hr hσ hs hk hκ p j
  exact ⟨δ.holo u hu _ (fun g => (hh g).1), δ.holo u hu _ (fun g => (hh g).2)⟩

set_option maxHeartbeats 400000 in
/-- Transfer the whole tag family, including the inverse matrices,
using only the two common phases and the given sheet. -/
theorem ticketTags_shared {Λ' : Type} [Fintype Λ'] [DecidableEq Λ']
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
    (tags₀) u p = ticketTags δ v η n₀ r f h₀ b τ e' W' jσ jκ ρ' θ' u p := by
  exact beltTags_shared v η n₀ r (fun j => (f j).translate (δ.read u)) h₀ b τ θ θ'
    u hb hρ hr hσ hs hk hρ' hr' he he' hw hw' hκ hne hne' hsame ht p

end SeedLines
end SectionConjecture.LogBound.TraceCharts
