import SectionConjecture.LogBound.TraceCharts.SheetCover
import SectionConjecture.LogBound.TraceCharts.WindowEstimates

/-!
# Uniform control of the physical cover

Trmean 217–250. Apply the window, rate and fibre comparisons to
the physical cover. The two operator estimates have exactly the
order of quantifiers over the graph used in the gate estimates.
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

local notation "count₀" => R.sheetCount paths frames levels w₀

set_option maxHeartbeats 400000 in
/-- At every point over the period domain, both operator bounds and
the score bound hold at the same rate. -/
theorem sheetCover_bounds [NeZero count₀]
    (estimate : (graph₀).WindowEstimates bank left right t)
    (e : Level) (ma sa : Fin w₀ → ℝ) (rate : ℝ)
    (h₁ : ∀ j, 0 ≤ ma j + sa j) (h₂ : ∀ j, ma j + sa j ≤ rate)
    (hpair : ∀ z ∈ S, ∀ u : Towers →+* ℂ, (∀ f, u (algebraMap R₁ Towers f) = ev.ρ hx z f) →
      ∀ j c (l : Fin N₀) (k : Fin d₀),
      let sm := (leaf j c).movingValue m a₁ hζ h₀ jσ jκ ρ (b ∘ xb) u l k
      let ss := (leaf j c).seedValue m a₁ hζ hψ (hseed j c) (hprice j c) l k
      let a := exp (ma j * e.R / e.lam)
      let b := exp (sa j * e.R / e.lam)
      (Op sm.val a ∧ Op sm⁻¹.val a) ∧ (Op ss.val b ∧ Op ss⁻¹.val b))
    (hwire : Op bank.W.gen.mat (exp (rate * e.R / e.lam)))
    (hl : ∀ l, |(Stack.Window.labels left right l).2 / t| ≤ rate * e.R / e.lam)
    (h₃ : ∀ j, |C₁ j / t| ≤ rate * e.R / e.lam)
    (h₄ : ∀ j, |(C₂ j - strike) / t| ≤ rate * e.R / e.lam) :
    let F := R.sheetCover paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b h₀ leaf m
      a₁ hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ ψ ψ' hψ series p₀ hseed hprice
      perm r present future C₁ C₂ strike fallback hS hw
    let p := rate * e.R / e.lam
    ∀ z ∈ S, ∀ y, F.π y = TraceRows.project Λ' z → Bounds (F.W y) (exp p) (exp p) p := by
  exact (graph₀).leafCover_bounds
    (fun (j : Fin w₀) (c : I₁) => (leaf j c).point (ψ j c) ψ' (series j c))
    (fun u j c => (leaf j c).movingValue m a₁ hζ h₀ jσ jκ ρ (b ∘ xb) u)
    (fun j c => (leaf j c).seedValue m a₁ hζ hψ (hseed j c) (hprice j c))
    perm r present future C₁ C₂ strike fallback hS
    (R.sheetGraph_adjoin allPaths allFrames allLevels Prod.snd ev hx w₀)
    (fun f _ hz => ev.ρ_analyticAt hx f hz)
    (R.sheet_holo paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b h₀
      leaf m a₁ hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ)
    estimate e ma sa rate h₁ h₂ hpair hwire hl h₃ h₄

end BlockModel
end SectionConjecture.LogBound.TraceCharts
