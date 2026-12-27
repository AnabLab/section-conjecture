import SectionConjecture.LogBound.TraceCharts.MovingAtom
import SectionConjecture.LogBound.TraceCharts.LeafVariables

/-!
# A point leaf with a moving factor on the joint graph

Trmean 217–250. The complex moving gate, the stationary seed and
the port bijections stay fixed when reading a new row. Use the
formal moving gate and variables of that row in the construction
of the corresponding point leaf.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows FullRows Schanuel.Presentation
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

variable {Λ₀ : Type}
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

/-- Fixed data of one atom across the two physical observations. -/
structure SheetLeaf (b₀ N₀ d₀ : ℕ) (Port : Type) where
  /-- The gate on the joint graph. -/
  moving : R.MovingAtom paths frames levels b₀
  /-- The ports of the stationary seed. -/
  XS : Type
  [fintypeXS : Fintype XS]
  [decXS : DecidableEq XS]
  /-- The one-variable Tate seed. -/
  seed : Air Unit qbar XS
  /-- Spectator registers. -/
  rest : Type
  [fintypeRest : Fintype rest]
  [decRest : DecidableEq rest]
  /-- The identification with the physical ports. -/
  eM : Pump.Hub N₀ d₀ (moving.Port × XS) × rest ≃ Port
  /-- The permutation on the physical ports. -/
  perm : Equiv.Perm Port

namespace SheetLeaf

attribute [instance] fintypeXS decXS fintypeRest decRest

variable {R paths frames levels} {b₀ N₀ d₀ : ℕ} {Port : Type}
  (x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port)

/-- Supply the formal moving series and the renamings in one row.
The size of the two gates is fixed by the sheet leaf. -/
def point {U₀ V₀ : Type} [Fintype U₀] (ψ : U₀ ↪ V₀) (ψ' : Unit ↪ V₀)
    (g : Air U₀ qbar x.moving.Port) : PointLeaf N₀ d₀ V₀ Port where
  I := U₀
  I' := Unit
  XM := x.moving.Port
  XS := x.XS
  A := x.rest
  ψM := ψ
  ψS := ψ'
  gM := g
  gS := x.seed
  eM := x.eM
  τ := x.perm

/-- Changing row variables in a point leaf agrees with constructing
the point leaf directly for that row. -/
theorem point_inVariables {U₀ V₀ U₁ V₁ : Type} [Fintype U₀] [Fintype U₁]
    (ψ : U₀ ↪ V₀) (ψ' : Unit ↪ V₀) (g : Air U₀ qbar x.moving.Port)
    (δ : U₁ ↪ V₁) (δ' : Unit ↪ V₁) (h : Air U₁ qbar x.moving.Port) :
    (x.point ψ ψ' g).inVariables δ δ' h x.seed = x.point δ δ' h := rfl

end SheetLeaf
end BlockModel
end SectionConjecture.LogBound.TraceCharts
