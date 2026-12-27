import SectionConjecture.LogBound.TraceCharts.PeriodAtoms
import SectionConjecture.LogBound.TraceCharts.SheetMatrices

/-!
# The physical window on the joint graph

Trmean 217–250. On a single observation use all sampled moving
matrices above the actual period point, together with the fixed
seed matrices from that observation. The analytic condition is
verified simultaneously for every window and point atom.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith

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
variable {H₀ L₀ : ℝ}

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

open AlgebraicGeometry CategoryTheory PeriodBoxes Trace TraceRows
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.Pairing Schanuel.Circuit Pivot

variable {F : Type} [Field F] [Algebra F ℂ] {A₀ : AbVar F} {incl : F →+* k}
  (α : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
  {g : ℕ} (o : Origin A₀ g) {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀)
  (hg : 0 < g) (i : ι₀)
  [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
  {Λ' : Trace.Basis g} {S : Set (Space g)} (ev : Evaluation C Λ' S)
  {x₀ : Space g} (hx : x₀ ∈ S)
  (hT : α.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
  (c₀ : Coordinates A₀ (2 * g))
  (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
  (hE : ∀ u ∈ S, ev.u u = chartValue O (pointAt hincl α o.lie u))
  (b : ((C.P.Cover B.ring) →+* ℂ) → ℂ → R.M.D.R →+* ℂ)

local notation "R₁" => Localization.Away C.P.d
local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable [Fintype Λ₀] [Fintype J] [FiniteDimensional K L]
  {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀)
  {X I₁ J₁ : Type} [Fintype X] [DecidableEq X] {bank : Scored.Bank X}
  (leaf : Fin w₀ → I₁ → R.SheetLeaf paths frames levels b₀ N₀ d₀ bank.Leg)
  {κ : ℝ} {hk : 2 ≤ κ} {b₁ j₁ n₁ : ℕ} {q₁ : ℝ} {c₁ : RowLaws.Parameters} {ι₁ : Type}
  (m : MarkedRows hk b₁ j₁ n₁ q₁ (c₁.ordinary + c₁.privateDim))
  (a₁ : Arch c₁ b₁ ι₁) [NeZero d₀] {ζ : m.K} (hζ : IsPrimitiveRoot ζ d₀)
  (jσ jκ : m.L) {ρ ρ₀ : ℝ}
  (hb : ∀ χ, overPeriod o cuts hg (periodProjection α C) L₀ χ → R.coverDisc H₀ L₀ b χ)
  (hρ : 1 < ρ) (hlt : ρ < ρ₀)
  (hr : ∀ z ∈ ball (0 : m.L → ℂ) ρ₀, ∀ j, H₀ * (1 + L₀) < m.S j →
    ‖scale m.e m.S j z‖ ^ (m.e j).val < exp (-H₀ * (1 + L₀)))
  (hσ : m.e jσ = 1) (hs : H₀ * (1 + L₀) < m.S jσ) (hk' : H₀ * (1 + L₀) < m.S jκ)
  (hκ : ∀ i c, (m.e jκ).val =
    Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (leaf i c).moving.i))))

local notation "graph₀" => R.sheetGraph allPaths allFrames allLevels Prod.snd ev hx w₀

omit [DecidableEq X] in
include hT hdom hE hb hρ hlt hr hσ hs hk' hκ in
/-- Holomorphicity on each actual graph lift in the period domain. -/
theorem sheet_holo (U₀ : Set (Space g)) (hU : IsOpen U₀) (hu : U₀ ⊆ S)
    (u : Space g → (graph₀).D →+* ℂ)
    (he : ∀ z ∈ U₀, (∀ f, u z (algebraMap (graph₀).R (graph₀).D f) = (graph₀).ρ z f) ∧
      ∀ f, AnalyticAt ℂ (fun z => u z f) z)
    (j : Fin w₀) (c : I₁) (a : Fin N₀) (r : Fin d₀) :
    Holo U₀ fun z =>
      ((leaf j c).movingValue m a₁ hζ h₀ jσ jκ ρ (b ∘ xb) (u z) a r).val :=
  R.moving_atom_holo paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b h₀ hb
    (leaf j c).moving m.e m.S jσ jκ hρ hlt hr hσ hs hk' (hκ j c)
    (palette m a₁).1.1 (cuspPhase m a₁ hζ) (palette m a₁).2 U₀ hU hu u he a r

variable {U₁ : Fin w₀ → I₁ → Type} [∀ j c, Fintype (U₁ j c)]
  (ψ : ∀ j c, U₁ j c ↪ m.L) (ψ' : Unit ↪ m.L) (hψ : ψ' () = jκ)
  (series : ∀ j c, Air (U₁ j c) qbar (leaf j c).moving.Port)
  (p₀ : Fin w₀ → I₁ → GrowthBudget m.K (m.e ∘ ψ'))
  (hseed : ∀ j c, Stored m.ι (p₀ j c) (leaf j c).seed)
  (hprice : ∀ j c i, (p₀ j c).h none ((palette m a₁).1.1.comp m.ι) i ≤ m.S (ψ' i))

variable {left right : Branch (Atom I₁ J₁)} {t : ℝ}
  (perm : Fin w₀ → J₁ → Equiv.Perm bank.Leg) (r : X ≃ bank.Leg)
  (present future : Fin w₀ → Set bank.Leg) (C₁ C₂ : Fin w₀ → ℝ) (strike : ℝ)
  (fallback : Fin w₀ → Stack.Window bank t left right)
  (hS : IsOpen S) (hw : 0 < w₀)

/-- Degree of the joint cover with its window multiplicity. -/
abbrev sheetCount (w : ℕ) : ℕ :=
  Module.finrank K L * (∏ t : Λ₀ × J,
    let room := R.room (frames t.1) (levels t.1) t.2
    Module.finrank room.D room.E) * w

local notation "count₀" => R.sheetCount paths frames levels w₀

set_option maxHeartbeats 400000 in
/-- The cover rooted at one physical observation. The seed and
the moving matrix are evaluated at the same branch of the cusp.
One window is kept for each index at each joint marking. -/
def sheetCover : InternalSheets.Cover (graph₀).Point count₀ Λ' S bank t left right := by
  let : NeZero count₀ :=
    ⟨(R.degree_pos allPaths allFrames allLevels Prod.snd w₀ hw).ne'⟩
  let points := fun (j : Fin w₀) (c : I₁) => (leaf j c).point (ψ j c) ψ' (series j c)
  exact (graph₀).leafCover points
    (fun u j c => (leaf j c).movingValue m a₁ hζ h₀ jσ jκ ρ (b ∘ xb) u)
    (fun j c => (leaf j c).seedValue m a₁ hζ hψ (hseed j c) (hprice j c))
    perm r present future C₁ C₂ strike fallback hS
    (R.sheetGraph_adjoin allPaths allFrames allLevels Prod.snd ev hx w₀)
    (fun f _ hz => ev.ρ_analyticAt hx f hz)
    (R.sheet_holo paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b h₀
      leaf m a₁ hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ)

end BlockModel
end SectionConjecture.LogBound.TraceCharts
