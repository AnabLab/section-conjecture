import SectionConjecture.LogBound.TraceCharts.SeedListed
import SectionConjecture.LogBound.TraceCharts.SeedShotFamily
import SectionConjecture.LogBound.PriceChange.MovingBudget

/-!
# Issuing the moving wires from the joint price list

Trchoice 34–60 and 89–97. One menu covers all marked positions before either
physical ordering is chosen. Reserved coordinates are read directly from the
substituted ink, without assumptions about a measured embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith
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

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver
open OperandSheets HSlots

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W) (levels : S → ℕ)
  [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
  {b₀ : ℕ} {Ω : Type} [Finite Ω] (h₀ : 1 ≤ b₀)
  (mark : Ω → AtOrder.joint a F levels e₀ he₀ →+* qbar)
  {A₁ X₁ I₁ : Type} [CommRing A₁] [Algebra (MvPolynomial X₁ k) A₁]
  [Algebra.Etale (MvPolynomial X₁ k) A₁]
  [Fintype I₁] {p₁ : Ω → A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : ∀ a, Receiver.Lift k (p₁ a) η)
  (π : C.P.Cover B.ring →+* A₁)
  {Z : Type} [Fintype Z] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z}
  (u₁ : Axes.Inputs d₁ E₁ I₁) (e₁ : Z → ℕ+) (B₁ : CompositeHeights.Airy qbar) (n₁ : ℕ)
  (T₁ : Option Nat.Primes → Finset Z) (hT : ∀ p, T₁ p ⊆ d₁.free)
  (small : (Emb qbar → ℝ) → Prop)
  {ι' : Type} [Finite ι'] (seed : ι' → SeedBase)


open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open SeedEstimates.ArchSlice Schanuel.Presentation Schanuel.Circuit
open DiagramBounds Seating Arena SeedCompilation Transport Adapter
open Construction BoundaryCosts LeafGates
open CompositeHeights (Airy)
open scoped Grid Alphabet

variable {a F levels e₀ he₀} {h₀ mark L₁ π u₁ e₁ B₁ n₁ T₁ hT small seed}
    {D₀ : TensorBand} (x : a.BeltSource F levels b₀ D₀)
    {ℓ : PrescribedBranch ℂ}

/-- A test at one page suffices because the price quantifies over all
routes and all shear permutations at this seed. -/
private def priceAtom : a.MovingAtom F levels b₀ where
  i := x.i
  hi := x.hi
  v := x.v
  l := x.l
  pr := x.pr
  g := x.g
  q₀ := x.q
  Y₀ := D₀.area (TensorBand.span 0) 0
  act := x.act (TensorBand.span 0) 0
  d := 0
  m := 0
  shear := x.sh (TensorBand.span 0) 0

private def testLeaf (y : a.MovingAtom F levels b₀) :
    a.SheetLeaf F levels b₀ 0 0 (Pump.Hub 0 0 (y.Port × Unit) × Unit) where
  moving := y
  XS := Unit
  seed := 1
  rest := Unit
  eM := Equiv.refl _
  perm := Equiv.refl _

variable [DecidableEq Z]

omit [Finite Ω] [Finite ι'] [DecidableEq Z] in
/-- Extract the price at a mark, retaining the same order at every seed. -/
theorem listed_shot {menu : FareMenu Z}
    (prices : a.ListedPrices F levels e₀ he₀ h₀ mark L₁ π u₁ e₁ B₁ n₁ T₁ hT small seed menu)
    (o : Ω) (e : Z → ℕ+) (he : e = e₁)
    (hc : (e₁ d₁.cusp).val = e₀.val) (hd : e₁ d₁.cusp = ℓ.d) :
    ∃ p : a.ShotPrice F levels e₀ he₀ (mark o) x.i h₀ x.hi (L₁ o) π u₁ e ℓ,
      p.slots = T₁ ∧ p.lifts = B₁ ∧ p.degree = n₁ ∧
      p.change = ((L₁ o).feasible ((a.line x.i).seedCoords (F x.i) b₀)
        (π.comp (a.coverBase x.i))).lowest ∧
      small (fun v => p.change v + p.ink.s v) := by
  subst e
  let W := (a.line x.i).seedCoords (F x.i) b₀
  obtain ⟨w, hl, hf, hs, _⟩ := prices.2 o (testLeaf (priceAtom x)) hc
  exact ⟨⟨w, hl, ((L₁ o).feasible W (π.comp (a.coverBase x.i))).lowest, B₁, n₁, T₁,
    hf, (Subtype.ext hc).symm.trans hd⟩, rfl, rfl, rfl, rfl, hs⟩

private theorem mem_wire_zero {σ₁ : qbar →+* ℂ} (w : Wire D₀ ℓ σ₁)
    (q : Option Nat.Primes) (i : w.A) (hne : i ≠ w.s.ι none)
    (hv : ∀ v : Emb qbar, v.base = q → w.v.h v i = 0) :
    i ∈ w.zeroSlots q :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hv⟩

section Wire

variable {k' X' I' A' : Type} [CommRing k'] [CommRing A'] [Algebra (MvPolynomial X' k') A']
    [Fintype I'] {p' : A' →+* qbar} {η' : X' → Option I'} {l : Receiver.Lift k' p' η'}
    {π' : C.P.Cover B.ring →+* A'} {arg : Axes.Inputs d₁ E₁ I'}
    {u : AtOrder.joint a F levels e₀ he₀ →+* qbar}
    (p : a.ShotPrice F levels e₀ he₀ u x.i h₀ x.hi l π' arg e₁ ℓ)
    (σ₁ : qbar →+* ℂ) (W : Z → ℝ) (hs : W d₁.sigma = ℓ.S true)
    (hc : W d₁.cusp = ℓ.S false) (θ : Z → Circle)

/-- Use the local zero set on the actual wire. This applies to the reserved
clock even before any domain of convergence is given. -/
theorem BeltSource.wire_zero (free : ∀ q, p.slots q ⊆ d₁.free)
    (q : Option Nat.Primes) (i : Z) (hi : i ∈ p.slots q) :
    i ∈ (x.wire p σ₁ W hs hc θ).zeroSlots q := by
  let V := (a.line x.i).seedCoords (F x.i) b₀
  have zero := arg.plug_zero (l.increments V (π'.comp (a.coverBase x.i)))
    p.ink p.change p.lifts p.degree p.slots free
  refine mem_wire_zero (x.wire p σ₁ W hs hc θ) q i ?_ ?_
  · intro h
    exact zero.2 q (h ▸ hi)
  · intro v hv
    subst q
    exact zero.1 v i hi

/-- Pay a wire only at the places where this axis can contribute. The
hypotheses are on its issued ink and lifts, before any accepted embedding. -/
theorem BeltSource.wire_bound (free : ∀ q, p.slots q ⊆ d₁.free)
    (i : Z) (pay : Airy qbar)
    (bound : ∀ v : Emb qbar, i ∉ p.slots v.base →
      newRate I' p.ink p.change p.lifts p.degree v ≤ pay v)
    (v : Emb qbar) (active : i ∉ (x.wire p σ₁ W hs hc θ).zeroSlots v.base) :
    (x.wire p σ₁ W hs hc θ).v.s v ≤ pay v :=
  bound v (fun h => active (x.wire_zero p σ₁ W hs hc θ free v.base i h))

end Wire
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
