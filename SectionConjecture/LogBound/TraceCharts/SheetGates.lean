import SectionConjecture.LogBound.TraceCharts.PeriodAtoms
import SectionConjecture.LogBound.TraceCharts.SheetMatrices

/-!
# Uniform estimates on the physical point leaves

Trmark 465–483 and trchoice 89–97. Choose one cloud cutoff for
the finite set of levels and the two fixed offsets of the Tate
seeds. Both factors are read at the same observation. The bound
applies on the entire period domain, before selecting endpoints.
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

variable [Finite Λ₀] {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hi : ∀ i, b₀ ≤ levels i)
  (v : R.M.D.R →+* qbar)

include hT hi v in
set_option maxHeartbeats 400000 in
/-- At every replica and every mode after one common cutoff,
the actual moving and seed matrices satisfy both bounds required
for the corresponding window. The cutoff is chosen before the period
evaluation: it serves every complex embedding of `k` over the ground
embedding, every evaluation over the same translated cover and every
system of period coordinates (doubt 4a of #3672). -/
theorem sheet_gates {P₀ : ℝ → (R.M.D.R →+* ℂ) → Prop} (hP : Growth P₀)
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀)
    (hb : ∀ χ, over L₀ χ → R.coverDisc H₀ L₀ b χ ∧
      ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ L₀ (b χ s))
    {κ : ℕ} {C₀ : ℝ} (hk : 2 ≤ (κ : ℝ)) (hl : L₀ ≤ κ) (hC : 0 ≤ C₀) (hk' : K₀ ≤ C₀ * κ)
    (C₁ L₁ : ℕ) (B₁ F₁ : ℝ) :
    ∀ᶠ b₁ in atTop,
    ∀ [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
      {Λ' : Trace.Basis g} {S : Set (Space g)} (ev : Evaluation C Λ' S)
      {x₀ : Space g} (hx : x₀ ∈ S) (c₀ : Coordinates A₀ (2 * g)),
      S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀ →
      (∀ u ∈ S, ev.u u = chartValue O (pointAt hincl α o.lie u)) →
    ∀ {v : RowLaws.Parameters} {band : Scales.Band} {N : ℕ}
      (P : ProgramModes v band N κ) (y : band.ProgramMode N) (hy : P.orders.start ≤ b₁) (j : ℕ),
    let D := (2 : ℕ) ^ (P.cutoffs y hy j).moving
    ∀ {n N₀ d₀ : ℕ} [NeZero d₀] {q : ℝ} {ι₁ Port : Type}
      (m : MarkedRows hk b₁ j n q (v.ordinary + v.privateDim))
      (a₁ : Arch v b₁ ι₁) {ζ : m.K} (hζ : IsPrimitiveRoot ζ d₀)
      (jσ jκ : m.L) (ρ : ℝ), 1 < ρ →
      (∀ z ∈ ball (0 : m.L → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < m.S l →
        ‖scale m.e m.S l z‖ ^ (m.e l).val < exp (-H₀ * (1 + L₀))) →
      m.e jσ = 1 → H₀ * (1 + L₀) < m.S jσ → m.S jκ = K₀ →
      ∀ (x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port),
      (m.e jκ).val = Nat.card (Γ (levels x.moving.i)) → x.moving.l ≤ L₁ →
      x.moving.d = D → ∀ c ≤ C₁, x.moving.m = c * D →
      ∀ (s l f : ℕ), s ≤ C₁ → l ≤ L₁ → (f : ℝ) ≤ F₁ →
      ∀ (ψ : Unit ↪ m.L) (hψ : ψ () = jκ) (w : Wage m.K),
        w.b none ((palette m a₁).1.1.comp m.ι) ≤ B₁ →
      ∀ (hg₀ : Stored m.ι (paid w (m.e ∘ ψ) () (2 * (30 * l * ((s + 1) * D)) + f)) x.seed)
        (hs₀ : ∀ t, w.a none ((palette m a₁).1.1.comp m.ι) ≤ m.S (ψ t)),
      ∀ z ∈ S, ∀ u : Towers →+* ℂ, (∀ f, u (algebraMap R₁ Towers f) = ev.ρ hx z f) →
      ∀ (a : Fin N₀) (r : Fin d₀),
      let sm := x.movingValue m a₁ hζ h₀ jσ jκ ρ (b ∘ xb) u a r
      let ss := x.seedValue m a₁ hζ hψ hg₀ hs₀ a r
      let ma := exp (movingRate H₀ C₀ (C₁ + 1) L₁ * (units hk b₁ j).R / (units hk b₁ j).lam)
      let sa := exp (seedRate C₀ C₁ L₁ * (units hk b₁ j).R / (units hk b₁ j).lam)
      (Op sm.val ma ∧ Op sm⁻¹.val ma) ∧ (Op ss.val sa ∧ Op ss⁻¹.val sa) := by
  filter_upwards [R.moving_modes paths frames levels α o cuts hg i hT b
    h₀ hi v hP hH hL hK hb hk hl hC hk' C₁ L₁, seed_modes hk hC C₁ L₁ B₁ F₁] with b₁ h₁ h₂
  intro _ hincl Λ' S ev x₀ hx c₀ hdom hE v' band N P y hy j D n N₀ d₀ _ q ι₁ Port m a₁ ζ hζ
    jσ jκ ρ hρ hr hσ hs he x hκ hx₁ hd c hc hm s l f hs₁ hl₁ hf ψ hψ w hw hg₀ hs₀ z hz u hu a r
  refine ⟨h₁ hincl ev hx c₀ hdom hE P y hy j m.e m.S jσ jκ ρ hρ hr hσ hs he z hz u hu x.moving
    hκ hx₁ hd c hc hm
    (palette m a₁).1.1 (cuspPhase m a₁ hζ) (palette m a₁).2 a r, ?_⟩
  have hcusp := (congrArg m.S hψ).trans he
  subst jκ
  exact h₂ P y hy j s l f hs₁ hl₁ hf m a₁ ψ w x.seed (hcusp.le.trans hk') hw hg₀ hs₀ hζ r

end BlockModel
end SectionConjecture.LogBound.TraceCharts
