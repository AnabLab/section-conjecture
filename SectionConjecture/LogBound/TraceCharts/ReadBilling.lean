import SectionConjecture.LogBound.TraceCharts.OrderedReading

/-!
# The depth and wire costs of the ordered reading

Trchoice 61–107 and 371–425. Read these data before the test at the
measured place. The translation on a ticket only acts on the frames.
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

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open Arith LocalSplitting FullRows Specialize EndpointBase

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

variable {Λ : Type} [Fintype Λ] {b₀ : ℕ}
  (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (h₀ : 1 ≤ b₀)

open Receiver
open SeedEstimates.ArchSlice (Wire)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

open SeedEstimates.ArchSlice (HRead Moving issuedWire_onAxes)
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet

variable {a F levels e₀ he₀ u h₀ L₁ π u₁}
    {ℓ : PrescribedBranch ℂ} {e₁ : J₁ → ℕ+}
variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, a.BeltSource F levels b₀ (SeedEstimates.band ι₀ v.p j))

attribute [local instance] beltGateSky

variable [DecidableEq Λ] {W₁ : Type} [NormedField W₁]
    (δ : a.TicketShift F levels e₀ he₀)
    (ticket : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (level : 1 ≤ b₀) (lift : Receiver.Lift k₁ p₁ η) (incl : C.P.Cover B.ring →+* A₁)
    (input : Axes.Inputs d₁ E₁ I₁) (port : J₁ ↪ Λ)
    (ω : qbar →+* W₁) (y : Λ → W₁)
    (row : Σ p : HRead v, p.moving.Chart Λ) (j : B₀ × Fin v.N) (page r : ℕ)

variable {v f δ ticket level lift incl input port row}

omit [Fintype Λ] [DecidableEq Λ] in
/-- The cost of a translated occurrence uses the original length, jet
order and moving cusp depth. The chart keeps the entire depth function. -/
theorem OrderedReading.billing
    {e : Λ → ℕ+} {W : Λ → ℝ} {ax : Bool ↪ Λ}
    {br : PrescribedBranch ℂ} {σ₁ : qbar →+* ℂ} {θ : Λ → Circle}
    (issued : OrderedReading v f δ ticket level lift incl input port row e W ax br σ₁ θ) :
    W = row.2.S ∧ row.1.ℓ.S false = W (ax false) ∧
      ∀ z, (row.1.r z).r.n = (f z).l ∧ (row.1.r z).C = (f z).jets := by
  obtain ⟨axes, paid, hs, hc, eq⟩ := issued
  subst row
  refine ⟨rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
  exact hc.symm.trans (congrArg W (axes false))

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
