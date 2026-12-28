import SectionConjecture.LogBound.TraceCharts.ShotFamily
import SectionConjecture.LogBound.TraceCharts.OrderedSheets
import SectionConjecture.LogBound.PriceChange.IssuedSlotsBelt

/-!
# Collect the physical H rows from the ordered sheets

Trmark 269–273, 309–318 and trmean 190–268. Choose a single mark and lift
for all the shots at a position. Keep the window order, coefficients and
last actions of the paid bank. This constructs either side of the comparison
in `MarkedCentres.ordered_germs` before taking a trace observation.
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

variable [DecidableEq J] {b₀ : ℕ}

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

variable {h₀ : 1 ≤ b₀}
  {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {η : X₁ → Option I₁} {π : C.P.Cover B.ring →+* A₁}
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  {u₁ : Axes.Inputs d₁ E₁ I₁}

open SeedEstimates.ArchSlice
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet

variable {R paths frames levels} {ℓ : PrescribedBranch ℂ}
variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₀ v.p j))
    (σ₁ : qbar →+* ℂ)
    {Γ₁ Ω Y₁ : Type} [Fintype Γ₁] [Nonempty Γ₁] [Fintype Ω] [Fintype Y₁]
    {b₂ : Localization.Away C.P.d →+* k} {χ : k →+* qbar}
    {r₁ : MarkingOrder Γ₁ (fun x : Sol b₂ (C.P.Cover B.ring) => Sol x.toRingHom
      (⨂[C.P.Cover B.ring] t : Λ₀ × J, R.sheet (frames t.1) (levels t.1) t.2))}
    (labels : Ω ≃ Fin r₁.marks)
    {p₁ : Γ₁ → A₁ →+* qbar} {lifts : ∀ g, Receiver.Lift k₁ (p₁ g) η}
    (e₁ : Y₁ → ℕ+) (W : Y₁ → ℝ) (θ : Y₁ → Circle)
    (ψ : J₁ ↪ Y₁) (ax : Bool ↪ Y₁)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = ax b)
    (hs₁ : W (ψ d₁.sigma) = ℓ.S true) (hc₁ : W (ψ d₁.cusp) = ℓ.S false)

variable (prices : ∀ (x : Ω) (j : B₀ × Fin v.N),
    R.ShotPrice paths frames levels (orderedSheet b₂ χ r₁ (labels x))
      (f j).i h₀ (f j).hi (lifts (r₁.lift (labels x))) π u₁ (e₁ ∘ ψ) ℓ)

open CostedLists OperandSheets PriceChange LeafTemplates Groups
open ShearCalibration AnnularComparison
local instance orderedBeltSky : InterpolationSystem := recovery.sky

variable {η₀ η' : ℝ} {s₀ : SeedEstimates.Program κ η' J₀ ε} {n₀ : ℕ} {M : Reg ℕ}
  {w₀ : ℕ} [NeZero w₀] {d : ℕ → ℕ} [∀ i, NeZero (d i)]
  {R₀ : Type} {m m' : Menu} {hm : v.prep.meal.menu = m} {hm' : s₀.prep.meal.menu = m'}
  {t C₁ ζ : ℝ} {r : R₀ → List ℝ} {fit : Fits (Sum.elim (pairSites κ m m') r) t}
  {F : SignalTerms.Tree R₀} {q₀ : ℕ} {hc : 0 < C₁} {K₀ : ℝ} {hz : 0 < ζ}
  {D₀ : DigitLayout (v.page η₀ n₀) M (scalarPage s₀ n₀) (pairSites κ m m') r}
  {hw : ((v.page η₀ n₀).prod (M.prod (scalarPage s₀ n₀))).Dyadic}
  {i j N₀ : ℕ} {c₀ : RowLaws.Parameters} {hk : 2 ≤ κ} {cap δ : ℝ} {env : Envelope}

open PriceRows PriceBounds Window OperandLetters
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable {L₂ : Type} [Field L₂] [NumberField L₂]
    (φ : L₂ →+* qbar) (units₀ : Ω → Air Y₁ L₂ (M i × scalarPage s₀ n₀ i))
    (last : GrowthBudget L₂ e₁) (slot : Y₁ ↪ Fin (c₀.ordinary + c₀.privateDim))
    (wind : Y₁ → ℕ+) (shift : Y₁ → Circle) (order : Fin N₀ ≃ Ω × Fin w₀)
    (ξ : Bool ↪ Y₁)
    (term : Fin N₀ → Bool →
      (Block (hBank v η₀ s₀ n₀ M w₀ d fit F q₀ hc K₀ hz D₀ hw i).bank.W.gen.portLayout Y₁ L₂)ˣ)
    (paid : (lastRows (c₀ := c₀) v η₀ s₀ n₀ M w₀ d hm hm' fit F q₀ hc K₀ hz D₀ hw i
      (fun x => beltRead v f (prices x) σ₁ (W ∘ ψ) hs₁ hc₁ (θ ∘ ψ))
      (fun x => beltChart v f σ₁ e₁ W θ ψ ax hψ (prices x) hs₁ hc₁)
      φ units₀ W last slot wind shift order ξ term).Fits
      hk i j (cap + δ / (units hk i j).R) env)
    (routes : ∀ x,
      ↑(beltRead v f (prices x) σ₁ (W ∘ ψ) hs₁ hc₁ (θ ∘ ψ)).moving.routeTest ⊆ Set.range φ)
    (inputs : ∀ x y,
      ((beltRead v f (prices x) σ₁ (W ∘ ψ) hs₁ hc₁ (θ ∘ ψ)).moving.r y).InputsOver φ)
    (cover : ↑s₀.o.2.1 ⊆ Set.range φ)
    (mesh : e₁ ∘ ξ = CompositeHeights.mesh s₀.P.e)

/-- The full occurrence table, indexed by the given bijection to the
ordered marked fibre. All windows of one occurrence use its same lift. -/
def orderedBelt :
    BeltRows v η₀ s₀ n₀ M w₀ d hm hm' fit F q₀ hc K₀ hz D₀ hw i c₀ N₀ hk j cap δ env where
  A := Ω
  Y := Y₁
  L := L₂
  p x := beltRead v f (prices x) σ₁ (W ∘ ψ) hs₁ hc₁ (θ ∘ ψ)
  b x := beltChart v f σ₁ e₁ W θ ψ ax hψ (prices x) hs₁ hc₁
  φ := φ
  u := units₀
  depth := e₁
  S := W
  last := last
  slot := slot
  wind := wind
  shift := shift
  order := order
  ξ := ξ
  T := term
  paid := paid
  ax := ax
  axis _ := rfl
  order_eq _ := rfl
  routes := routes
  inputs := inputs
  cover := cover
  mesh := mesh

/-- The observed reading and the placement form one dependent pair,
with the actual price family at this marking. -/
theorem orderedBelt_entry :
    let a := orderedBelt v f σ₁ labels e₁ W θ ψ ax hψ hs₁ hc₁ prices φ units₀ last slot wind shift
      order ξ term paid routes inputs cover mesh
    ∀ x : Ω, ∃ pay : (∀ t, R.ShotPrice paths frames levels (orderedSheet b₂ χ r₁ (labels x))
        (f t).i h₀ (f t).hi (lifts (r₁.lift (labels x))) π u₁ (a.depth ∘ ψ) ℓ),
      (⟨a.p x, a.b x⟩ : Σ p : HRead v, p.moving.Chart a.Y) =
        (⟨beltRead v f pay σ₁ (a.S ∘ ψ) hs₁ hc₁ (θ ∘ ψ),
          beltChart v f σ₁ a.depth a.S θ ψ a.ax hψ pay hs₁ hc₁⟩ :
            Σ p : HRead v, p.moving.Chart a.Y) :=
  fun x => ⟨prices x, rfl⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
