import SectionConjecture.LogBound.TraceCharts.SheetGates
import SectionConjecture.LogBound.TraceCharts.SheetLimits
import SectionConjecture.LogBound.TraceCharts.SheetRawBounds

/-!
# A single cutoff for all the sheets of an H key

Trmark 465–483 and trmean 217–250. The cutoff is uniform over the
period evaluations on the translated cover. Use the original gate
block at the raw strike and bound every window in the continuation
region by the same rate, including the inverse matrices.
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

variable {F : Type} [Field F] [Algebra F ℂ] {A₀ : AbVar F} {incl : F →+* k}
  (α : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
  {g : ℕ} (o : Origin A₀ g) {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀)
  (hg : 0 < g) (i : ι₀)
  (hT : α.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
  (b : ((C.P.Cover B.ring) →+* ℂ) → ℂ → R.M.D.R →+* ℂ)

local notation "over" => overPeriod o cuts hg (periodProjection α C)
local notation "R₁" => Localization.Away C.P.d
local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

open CompositeHeights (Wage)

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable [Fintype Λ₀] [Fintype J] [FiniteDimensional K L]
  {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hi : ∀ i, b₀ ≤ levels i)
  (v : R.M.D.R →+* qbar)

open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.Pairing Schanuel.Circuit Pivot

attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

include hT hi v in
set_option maxHeartbeats 400000 in
/-- Compare the marked sheet with the price required in
`PacketBlocks.covers_of_sheet`. The bounds hold on every fibre,
including sheets over points other than the two observations. -/
theorem sheet_bound_cutoff {P₀ : ℝ → (R.M.D.R →+* ℂ) → Prop} (hP : Growth P₀)
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀)
    (hb : ∀ χ, over L₀ χ → R.coverDisc H₀ L₀ b χ ∧
      ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ L₀ (b χ s))
    {κ : ℕ} {C₀ : ℝ} (hk : 2 ≤ (κ : ℝ)) (hl : L₀ ≤ κ) (hC : 0 ≤ C₀) (hk' : K₀ ≤ C₀ * κ)
    (V₁ L₁ : ℕ) (B₁ F₁ rate : ℝ)
    (hrate : movingRate H₀ C₀ (V₁ + 1) L₁ + seedRate C₀ V₁ L₁ ≤ rate) :
    ∀ᶠ b₁ in atTop,
    ∀ [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
      {Λ' : Trace.Basis g} {S : Set (Space g)} (ev : Evaluation C Λ' S)
      {x₀ : Space g} (hx : x₀ ∈ S) (c₀ : Coordinates A₀ (2 * g))
      (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
      (hE : ∀ u ∈ S, ev.u u = chartValue O (pointAt hincl α o.lie u)),
    ∀ {v₀ : RowLaws.Parameters} {band : Scales.Band} {N : ℕ}
      (P : ProgramModes v₀ band N κ) (y : band.ProgramMode N) (hy : P.orders.start ≤ b₁) (j : ℕ),
    let D := (2 : ℕ) ^ (P.cutoffs y hy j).moving
    ∀ {w₀ N₀ d₀ : ℕ} [NeZero d₀] {q₁ M : ℝ} {ι₁ X I₁ J₁ : Type}
      [Fintype X] [DecidableEq X] {bank : Scored.Bank X}
      (leaf : Fin w₀ → I₁ → R.SheetLeaf paths frames levels b₀ N₀ d₀ bank.Leg)
      (gate : GateBlock hk b₁ j (R.sheetCount paths frames levels w₀)
        (v₀.ordinary + v₀.privateDim) M) (A₁ W : ℝ) (hq : |q₁| ≤ M),
    let m := gate.marked A₁ W hq
    ∀ (a₁ : Arch v₀ b₁ ι₁) {ζ : m.K} (hζ : IsPrimitiveRoot ζ d₀)
      (jσ jκ : m.L) {ρ ρ₀ : ℝ} (hρ : 1 < ρ) (hlt : ρ < ρ₀)
      (hr : ∀ z ∈ ball (0 : m.L → ℂ) ρ₀, ∀ j, H₀ * (1 + L₀) < m.S j →
        ‖scale m.e m.S j z‖ ^ (m.e j).val < exp (-H₀ * (1 + L₀)))
      (hσ : m.e jσ = 1) (hs : H₀ * (1 + L₀) < m.S jσ) (he : m.S jκ = K₀)
      (hκ : ∀ i c, (m.e jκ).val = Nat.card (Γ (levels (leaf i c).moving.i)))
      {U₁ : Fin w₀ → I₁ → Type} [∀ j c, Fintype (U₁ j c)]
      (ψ : ∀ j c, U₁ j c ↪ m.L) (ψ' : Unit ↪ m.L) (hψ : ψ' () = jκ)
      (series : ∀ j c, Air (U₁ j c) qbar (leaf j c).moving.Port)
      (s₁ l₁ f₁ : Fin w₀ → I₁ → ℕ) (w : Fin w₀ → I₁ → Wage m.K),
    let p₀ := fun j c => paid (w j c) (m.e ∘ ψ') ()
      (2 * (30 * l₁ j c * ((s₁ j c + 1) * D)) + f₁ j c)
    ∀ (hseed : ∀ j c, Stored m.ι (p₀ j c) (leaf j c).seed)
      (hprice : ∀ j c i, (p₀ j c).h none ((palette m a₁).1.1.comp m.ι) i ≤ m.S (ψ' i))
      (u v' : Term (Atom I₁ J₁)) (perm : Fin w₀ → J₁ → Equiv.Perm bank.Leg)
      (r : X ≃ bank.Leg) (present future : Fin w₀ → Set bank.Leg) (C₁ C₂ : Fin w₀ → ℝ)
      (fallback : Fin w₀ → Stack.Window bank (units hk b₁ j).lam (Branch.compile u)
        (SignalTerms.scores 1 (-((units hk b₁ j).R * q₁)) (Branch.compile v')))
      (hS : IsOpen S) (hw : 0 < w₀) {μ : Type}
      (order : Fin (R.sheetCount paths frames levels w₀) ≃ μ × Fin w₀)
      (row : Fin (R.sheetCount paths frames levels w₀) → SheetRow bank u v' gate.L gate.K),
      (∀ i, gate.rows i = (row i).data) →
      (∀ i, (row i).C₁ = C₁ (order i).2) → (∀ i, (row i).C₂ = C₂ (order i).2) →
      bank.W.Plain r → gate.N ≤ rate →
      (∀ i c, (leaf i c).moving.l ≤ L₁ ∧ (leaf i c).moving.d = D ∧
        (∃ n ≤ V₁, (leaf i c).moving.m = n * D) ∧
        s₁ i c ≤ V₁ ∧ l₁ i c ≤ L₁ ∧ (f₁ i c : ℝ) ≤ F₁ ∧
        (w i c).b none ((palette m a₁).1.1.comp m.ι) ≤ B₁) →
    let F₀ := R.sheetCover paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b
      h₀ leaf m a₁ hζ jσ jκ (fun χ h => (hb χ h).1) hρ hlt hr hσ hs (hK.trans_eq he.symm) hκ
      ψ ψ' hψ series p₀ hseed hprice perm r present future C₁ C₂ ((units hk b₁ j).R * q₁)
      fallback hS hw
    let cost := rate * (units hk b₁ j).R / (units hk b₁ j).lam
    ∀ z ∈ S, ∀ y, F₀.π y = TraceRows.project Λ' z →
      Bounds (F₀.W y) (exp cost) (exp cost) cost := by
  filter_upwards [R.sheet_gates paths frames levels α o cuts hg i hT b h₀ hi v hP hH hL hK hb
    hk hl hC hk' V₁ L₁ B₁ F₁] with b₁ h
  intro _ hincl Λ' S ev x₀ hx c₀ hdom hE v₀ band N P y hy j D w₀ N₀ d₀ _ q₁ M ι₁ X I₁ J₁
    _ _ bank leaf gate A₁ W hq m a₁ ζ hζ jσ jκ ρ ρ₀ hρ hlt hr hσ hs he hκ U₁ _ ψ ψ' hψ
    series s₁ l₁ f₁ w p₀ hseed hprice u v' perm r present future C₁ C₂ fallback hS hw
    μ order row hrow h₁ h₂ hwire hN hleaf
  let : NeZero (R.sheetCount paths frames levels w₀) := ⟨gate.pos.ne'⟩
  obtain ⟨hu, hv, hC₁, hC₂⟩ := gate.sheet_limits order row hrow C₁ C₂ h₁ h₂
  refine R.sheetCover_raw_bounds paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b
    h₀ leaf m a₁ hζ jσ jκ (fun χ h => (hb χ h).1) hρ hlt hr hσ hs (hK.trans_eq he.symm) hκ
    ψ ψ' hψ series p₀ hseed hprice u v' perm r present future C₁ C₂ fallback hS hw
    _ _ rate ?_ hrate ?_ hwire hu hv hC₁ hC₂ hq hN
  · refine add_nonneg (zero_le_one.trans (movingRate_one hH hC (by positivity) L₁)) ?_
    unfold seedRate
    positivity
  intro z hz a ha l c
  obtain ⟨hl', hd, ⟨n, hn, hm⟩, hs', hl₁, hf, hb'⟩ := hleaf l c
  exact h hincl ev hx c₀ hdom hE P y hy j m a₁ hζ jσ jκ ρ hρ
    (fun z hz => hr z (ball_subset_ball hlt.le hz)) hσ hs he (leaf l c) (hκ l c)
    hl' hd n hn hm (s₁ l c) (l₁ l c) (f₁ l c) hs' hl₁ hf ψ' hψ (w l c) hb'
    (hseed l c) (hprice l c) z hz a ha

end BlockModel
end SectionConjecture.LogBound.TraceCharts
