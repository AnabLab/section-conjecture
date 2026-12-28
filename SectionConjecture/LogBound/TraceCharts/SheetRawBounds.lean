import SectionConjecture.LogBound.TraceCharts.AllWindowBounds
import SectionConjecture.LogBound.TraceCharts.SheetBounds
import SectionConjecture.LogBound.TraceCharts.RawScores

/-!
# Uniform bounds on the actual sheet cover at an H strike

The rates on the two factors are those of `sheet_gates`. The two
branches and both fill scores are compared with the same strike
as the stored rows. No sign or positive part has been applied.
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
  (m : MarkedRows hk b₁ j₁ n₁ ((units hk b₁ j₁).R * q₁)
    (c₁.ordinary + c₁.privateDim))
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

variable (u v : Term (Atom I₁ J₁))


variable (perm : Fin w₀ → J₁ → Equiv.Perm bank.Leg) (r : X ≃ bank.Leg)
  (present future : Fin w₀ → Set bank.Leg) (C₁ C₂ : Fin w₀ → ℝ)
  (fallback : Fin w₀ → Stack.Window bank (units hk b₁ j₁).lam (Branch.compile u)
    (SignalTerms.scores 1 (-((units hk b₁ j₁).R * q₁)) (Branch.compile v)))
  (hS : IsOpen S) (hw : 0 < w₀)

local notation "count₀" => R.sheetCount paths frames levels w₀

set_option maxHeartbeats 400000 in
/-- Both factors, both inverse matrices, and both sets of scores
are controlled throughout the continuation region. -/
theorem sheetCover_raw_bounds [NeZero count₀] (ma sa rate : ℝ)
    (h₁ : 0 ≤ ma + sa) (h₂ : ma + sa ≤ rate)
    (hpair : ∀ z ∈ S, ∀ u : Towers →+* ℂ, (∀ f, u (algebraMap R₁ Towers f) = ev.ρ hx z f) →
      ∀ j c (l : Fin N₀) (k : Fin d₀),
      let sm := (leaf j c).movingValue m a₁ hζ h₀ jσ jκ ρ (b ∘ xb) u l k
      let ss := (leaf j c).seedValue m a₁ hζ hψ (hseed j c) (hprice j c) l k
      let a := exp (ma * (units hk b₁ j₁).R / (units hk b₁ j₁).lam)
      let b := exp (sa * (units hk b₁ j₁).R / (units hk b₁ j₁).lam)
      (Op sm.val a ∧ Op sm⁻¹.val a) ∧ (Op ss.val b ∧ Op ss⁻¹.val b))
    (hwire : bank.W.Plain r) {N M : ℝ}
    (hu : ∀ l, |((Branch.compile u).label l).2| ≤ (units hk b₁ j₁).R * (N - M))
    (hv : ∀ l, |((Branch.compile v).label l).2| ≤ (units hk b₁ j₁).R * (N - M))
    (hC₁ : ∀ j, |C₁ j| ≤ (units hk b₁ j₁).R * (N - M))
    (hC₂ : ∀ j, |C₂ j| ≤ (units hk b₁ j₁).R * (N - M))
    (hq : |q₁| ≤ M) (hM : N ≤ rate) :
    let F₀ := R.sheetCover paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b
      h₀ leaf m
      a₁ hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ ψ ψ' hψ series p₀ hseed hprice
      perm r present future C₁ C₂ ((units hk b₁ j₁).R * q₁) fallback hS hw
    let p := rate * (units hk b₁ j₁).R / (units hk b₁ j₁).lam
    ∀ z ∈ S, ∀ y, F₀.π y = TraceRows.project Λ' z → Bounds (F₀.W y) (exp p) (exp p) p := by
  have h (j : Fin w₀) := raw_scores u v (units hk b₁ j₁) hu hv (hC₁ j) (hC₂ j) hq hM
  exact R.sheetCover_bounds paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b
    h₀ leaf m a₁ hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ ψ ψ' hψ series p₀ hseed hprice
    perm r present future C₁ C₂ ((units hk b₁ j₁).R * q₁) fallback hS hw
    ((graph₀).windowEstimates bank (Branch.compile u)
      (SignalTerms.scores 1 (-((units hk b₁ j₁).R * q₁)) (Branch.compile v)) (units hk b₁ j₁).lam)
    (units hk b₁ j₁) (fun _ => ma) (fun _ => sa) rate (fun _ => h₁) (fun _ => h₂)
    hpair (raw_wire bank r hwire (units hk b₁ j₁) (h₁.trans h₂))
    (h ⟨0, hw⟩).1 (fun j => (h j).2.1) (fun j => (h j).2.2)

end BlockModel
end SectionConjecture.LogBound.TraceCharts
