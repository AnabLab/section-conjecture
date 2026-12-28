import SectionConjecture.LogBound.TraceCharts.OrderedMenus
import SectionConjecture.LogBound.TraceCharts.ShotFamily
import SectionConjecture.LogBound.PriceChange.MovingBudget

/-!
# Prices for the actual H wires before the draw

Trchoice 34–60, 89–97. Both menus price the entire marked diagram.
Their moving entries give the prices of the physical wires before the
accepted region or any complex embedding has been chosen. The lead
menu reserves the time variable above the distinguished prime.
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

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
variable {b₀ : ℕ}

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

open OperandSheets HSlots

variable [Finite J] {Ω : Type} (h₀ : 1 ≤ b₀)
  (mark : Ω → (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  {A₁ X₁ I₁ : Type} [CommRing A₁] [Algebra (MvPolynomial X₁ k) A₁]
  [Algebra.Etale (MvPolynomial X₁ k) A₁]
  [Fintype I₁] {p₁ : Ω → A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : ∀ a, Receiver.Lift k (p₁ a) η)
  (π : C.P.Cover B.ring →+* A₁)
  {Z : Type} [Fintype Z] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z}
  (u₁ : Axes.Inputs d₁ E₁ I₁) (e₁ : Z → ℕ+) (B₁ : CompositeHeights.Airy qbar) (n₁ : ℕ)
  (T₁ : Option Nat.Primes → Finset Z) (hT : ∀ p, T₁ p ⊆ d₁.free)
  (small : (Emb qbar → ℝ) → Prop)
  {ι' : Type} (seed : ι' → SeedBase)

open SeedEstimates.ArchSlice Schanuel.Presentation Schanuel.Circuit
open DiagramBounds Seating Arena SeedCompilation Transport Adapter
open Construction BoundaryCosts LeafGates
open scoped Grid Alphabet

variable {R paths frames levels} {h₀ mark L₁ π u₁ e₁ B₁ n₁ T₁ hT small seed}
    {D₀ : TensorBand} (x : R.BeltSource paths frames levels b₀ D₀)
    {ℓ : PrescribedBranch ℂ}

/-- A menu tests all sheet leaves. The test for an individual moving atom
can use the identity on the stationary registers, since only the index of
the moving block enters the diagram price. -/
private def testLeaf (a : R.MovingAtom paths frames levels b₀) :
    R.SheetLeaf paths frames levels b₀ 0 0 (Pump.Hub 0 0 (a.Port × Unit) × Unit) where
  moving := a
  XS := Unit
  seed := 1
  rest := Unit
  eM := Equiv.refl _
  perm := Equiv.refl _

/-- Use the moving table for this marked position. The order argument
allows the pullback of the issued order along a wire embedding. -/
theorem listed_shot {menu : FareMenu Z}
    (prices : R.ListedPrices paths frames levels h₀ mark L₁ π u₁ e₁ B₁ n₁ T₁ hT small seed menu)
    (o : Ω) (e : Z → ℕ+) (he : e = e₁)
    (hc : (e₁ d₁.cusp).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels x.i))))
    (hd : e₁ d₁.cusp = ℓ.d) :
    ∃ a : R.ShotPrice paths frames levels (mark o) x.i h₀ x.hi (L₁ o) π u₁ e ℓ,
      a.slots = T₁ ∧ a.lifts = B₁ ∧ a.degree = n₁ ∧
      a.change = ((L₁ o).feasible (R.M.D.coords R.M.line R.M.cusp ((frames x.i).level b₀))
        (π.comp R.coverBase)).lowest ∧
      small (fun v => a.change v + a.ink.s v) := by
  subst e
  let W := R.M.D.coords R.M.line R.M.cusp ((frames x.i).level b₀)
  obtain ⟨w, hl, hf, hs, _⟩ := prices.2 o (testLeaf (x.atom 0 0 0 0)) hc
  exact ⟨⟨w, hl, ((L₁ o).feasible W (π.comp R.coverBase)).lowest, B₁, n₁, T₁,
    hf, (Subtype.ext hc).symm.trans hd⟩, rfl, rfl, rfl, rfl, hs⟩

section Wire

variable [DecidableEq Z]

variable {k' X' I' A' : Type} [CommRing k'] [CommRing A'] [Algebra (MvPolynomial X' k') A']
    [Fintype I'] {p' : A' →+* qbar} {η' : X' → Option I'} {l : Receiver.Lift k' p' η'}
    {π' : C.P.Cover B.ring →+* A'} {arg : Axes.Inputs d₁ E₁ I'}
    {u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
      R.sheet (frames t.1) (levels t.1) t.2) →+* qbar}
    (a : R.ShotPrice paths frames levels u x.i h₀ x.hi l π' arg e₁ ℓ)
    (σ₁ : qbar →+* ℂ) (W : Z → ℝ) (hs : W d₁.sigma = ℓ.S true)
    (hc : W d₁.cusp = ℓ.S false) (θ : Z → Circle)

omit [Finite J] in
/-- All designated zero coordinates, including the reserved time slot on
the corrected chart, have zero cost on every page and coefficient field. -/
theorem BeltSource.wire_zero (free : ∀ p, a.slots p ⊆ d₁.free)
    {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)
    (D : ℕ) (p : Option Nat.Primes) (τ : F →+* completedAt p) (i : Z)
    (hi : i ∈ a.slots p) :
    ((x.wire a σ₁ W hs hc θ).wireBudget φ D).h p τ i = 0 := by
  let V := R.M.D.coords R.M.line R.M.cusp ((frames x.i).level b₀)
  have zero := arg.plug_zero (l.increments V (π'.comp R.coverBase))
    a.ink a.change a.lifts a.degree a.slots free
  apply Wire.wireBudget_zero
  · intro h
    exact zero.2 p (h ▸ hi)
  · exact fun v hv => zero.1 v i (hv.symm ▸ hi)

end Wire
end BlockModel
end SectionConjecture.LogBound.TraceCharts
