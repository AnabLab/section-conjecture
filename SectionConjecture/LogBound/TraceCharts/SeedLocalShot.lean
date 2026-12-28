import SectionConjecture.LogBound.TraceCharts.SeedGermShot
import SectionConjecture.LogBound.PriceChange.PointSlope
import SectionConjecture.LogBound.PriceChange.BeltRates
import SectionConjecture.LogBound.PriceChange.ChartStrict

/-!
# A second price for the same moving gate

Trmean 190–268. The registered gate belongs to a fixed slice. To
check convergence, use the local estimate at the specified embedding
without changing the formal series or its coefficient field.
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

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace SeedLines

variable {Seed : Type} {J I H : Seed → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (frames : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype Seed] (levels : Seed → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (frames i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq Seed] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "Towers" => AtOrder.joint a frames levels e₀ he₀
local notation "N₁" => C.P.Cover B.ring


variable {H₀ L₀ : ℝ}

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

open AlgebraicGeometry CategoryTheory PeriodBoxes Trace TraceRows
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.Pairing Schanuel.Circuit Pivot

open HodgeBounds.DiagramBounds BoundaryCosts LeafTemplates LeafPlacement LeafGates
open HodgeBounds.FourierGates (PrescribedBranch)
open Seating Arena SeedCompilation Adapter ShiftedLattice Construction
open CostedLists OperandSheets OperandLetters PriceChange SeedEstimates.ArchSlice
open OAI.Analysis.Harmonic
open scoped Grid Alphabet OAI.Analysis.Harmonic
local instance seedLocalSky : InterpolationSystem := recovery.sky

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

local notation "xb" => AtOrder.base a frames levels e₀ he₀

section Local

variable {a frames levels e₀ he₀}
  {u : AtOrder.joint a frames levels e₀ he₀ →+* qbar}
  {i : Seed} {b₀ : ℕ} {h₀ : 1 ≤ b₀} {hi : b₀ ≤ levels i}
  {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar} {η : X₁ → Option I₁}
  {L₁ : Receiver.Lift k₁ p₁ η} {π : C.P.Cover B.ring →+* A₁}
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar}
  {d₁ : Axes J₁} {u₁ : Axes.Inputs d₁ E₁ I₁} {e₁ : J₁ → ℕ+} {ℓ : PrescribedBranch ℂ}

/-- The two slope tests for a shot at one embedding. The second quantity
is definitionally the main slope of the substituted wire. -/
def ShotPrice.LocalAt
    (w : a.ShotPrice frames levels e₀ he₀ u i h₀ hi L₁ π u₁ e₁ ℓ)
    (τ : qbar →+* ℂ) (D₀ M : ℝ) : Prop :=
  w.ink.s (Emb.ofCompleted none τ) ≤ D₀ ∧
    newRate I₁ w.ink w.change w.lifts w.degree (Emb.ofCompleted none τ) < M

end Local

variable {a frames levels e₀ he₀}
    {B₀ : Type} [Fintype B₀] {ι₂ : B₀ → Type} [∀ z, Finite (ι₂ z)]
    {κ J₀ α₀ : ℝ} {v : Moving ι₂ κ J₀ α₀} {b₀ : ℕ}
    (h₀ : 1 ≤ b₀)
    (f : ∀ j, a.BeltSource frames levels b₀ (SeedEstimates.band ι₂ v.p j))

variable [FiniteDimensional K L]
    {g w₀ : ℕ} [NeZero w₀] {b₁ j₁ : ℕ} {hk : 2 ≤ κ}
    {c₁ : RowLaws.Parameters} {ι₁ : Type} {cap ε : ℝ} {env : Envelope}
    {Λ' : Trace.Basis g} {S : Set (Space g)} {ev : Evaluation C Λ' S}
    {x₀ : Space g} {hx : x₀ ∈ S}
    (b : a.Discs)

variable {η η' : ℝ}
    {s₀ : SeedEstimates.Program κ η' J₀ α₀} {M : Reg ℕ} {d : ℕ → ℕ}
    [∀ i, NeZero (d i)]
    {R₀ : Type} {m₁ m₂ : Menu} {hm : v.prep.meal.menu = m₁} {hm' : s₀.prep.meal.menu = m₂}
    {t₁ C₂ ζ : ℝ} {r₀ : R₀ → List ℝ} {fit : Fits (Sum.elim (pairSites κ m₁ m₂) r₀) t₁}
    {F₁ : SignalTerms.Tree R₀} {q₁ : ℕ} {hc₂ : 0 < C₂} {K₂ : ℝ} {hz : 0 < ζ}
    {D₀ : DigitLayout (v.page η (j₁ + 3)) M (scalarPage s₀ (j₁ + 3))
      (pairSites κ m₁ m₂) r₀}
    {hw : ((v.page η (j₁ + 3)).prod (M.prod (scalarPage s₀ (j₁ + 3)))).Dyadic}
    (row : BeltRows v η s₀ (j₁ + 3) M w₀ d hm hm' fit F₁ q₁ hc₂ K₂ hz
      D₀ hw b₁ c₁ (AtOrder.sheetCount a frames levels e₀ he₀ w₀) hk j₁ cap ε env)
section Occurrence

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
    [Fintype I₁] {p₁ : A₁ →+* qbar} {η₁ : X₁ → Option I₁}
    {Z : Type} [Fintype Z] [DecidableEq Z] {E₁ : IntermediateField ℚ qbar}
    {d₁ : Axes Z} {u₁ : Axes.Inputs d₁ E₁ I₁}
    {L₁ : Receiver.Lift k₁ p₁ η₁} {π : C.P.Cover B.ring →+* A₁}
    {u : AtOrder.joint a frames levels e₀ he₀ →+* qbar} {ℓ : PrescribedBranch ℂ}
    (ψ : Z ↪ row.Y)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = row.ax b)
    (σ₁ : qbar →+* ℂ) (θ : row.Y → Circle)
    (hs : row.S (ψ d₁.sigma) = ℓ.S true) (hc : row.S (ψ d₁.cusp) = ℓ.S false)


omit [FiniteDimensional K L] in
set_option maxHeartbeats 400000 in
/-- The chart forced by the physical order stores the same formal gate
with the local price at this observation. -/
theorem physical_row_moving (τ : qbar →+* ℂ)
    (a₂ : row.A) (issued analytic : ∀ j, a.ShotPrice frames levels e₀ he₀ u
      (f j).i h₀ (f j).hi L₁ π u₁ (row.depth ∘ ψ) ℓ)
    (hrow : (⟨row.p a₂, row.b a₂⟩ : Σ p : HRead v, p.moving.Chart row.Y) =
      (⟨beltRead v f issued σ₁ (row.S ∘ ψ) hs hc (θ ∘ ψ),
        beltChart v f σ₁ row.depth row.S θ ψ row.ax hψ issued hs hc⟩ :
        Σ p : HRead v, p.moving.Chart row.Y))
    {D₁ R₁ : ℝ} (localBounds : ∀ j, (analytic j).LocalAt τ D₁ R₁)
    (hS : ∀ y, R₁ ≤ row.S (ψ y)) :
    HRead.LocalData row τ ⟨row.p a₂, row.b a₂⟩ := by
  have stored : ∀ x : Σ p : HRead v, p.moving.Chart row.Y,
      x = ⟨row.p a₂, row.b a₂⟩ →
        ↑x.1.moving.routeTest ⊆ Set.range row.φ ∧
        ∀ j, (x.1.moving.r j).InputsOver row.φ := by
    rintro _ rfl
    exact ⟨row.routes a₂, row.inputs a₂⟩
  obtain ⟨hr, hi⟩ := stored _ hrow.symm
  rw [hrow]
  let localRead := beltRead v f analytic σ₁ (row.S ∘ ψ) hs hc (θ ∘ ψ)
  let localChart := beltChart v f σ₁ row.depth row.S θ ψ row.ax hψ analytic hs hc
  have hprice := Moving.Chart.local_strict (v := localRead.moving) localChart
    row.φ η (j₁ + 3) b₁ none τ row.S row.paid.depth
    (fun j y => (localBounds j).2.trans_le (hS y))
  exact HRead.localData_of_price row τ ⟨localRead, localChart⟩ hr hi rfl hprice

omit [FiniteDimensional K L] in
set_option maxHeartbeats 400000 in
/-- Use one price at the observed embedding for both the convergence
of the registered row and the small-disc comparison of its tags. The
marking and lifted coordinates are those of the given position. -/
theorem physical_row_prices (δ : a.TicketShift frames levels e₀ he₀) (τ : qbar →+* ℂ)
    (mark : row.A → AtOrder.joint a frames levels e₀ he₀ →+* qbar)
    (p₂ : row.A → A₁ →+* qbar) (lift : ∀ i, Receiver.Lift k₁ (p₂ i) η₁)
    (read : ∀ i : row.A, ∃ issued : (∀ j, a.ShotPrice frames levels e₀ he₀ (mark i)
      (f j).i h₀ (f j).hi (lift i) π u₁ (row.depth ∘ ψ) ℓ),
      (⟨row.p i, row.b i⟩ : Σ p : HRead v, p.moving.Chart row.Y) =
        (⟨beltRead v (fun j => (f j).translate (δ.raw (mark i)))
            issued σ₁ (row.S ∘ ψ) hs hc (θ ∘ ψ),
          beltChart v (fun j => (f j).translate (δ.raw (mark i)))
            σ₁ row.depth row.S θ ψ row.ax hψ issued hs hc⟩ :
          Σ p : HRead v, p.moving.Chart row.Y))
    {D₁ R₁ : ℝ} (hD : D₁ < R₁)
    (analytic : ∀ i : row.A, ∃ paid : (∀ j, a.ShotPrice frames levels e₀ he₀ (mark i)
      (f j).i h₀ (f j).hi (lift i) π u₁ (row.depth ∘ ψ) ℓ),
        ∀ j, (paid j).LocalAt τ D₁ R₁)
    (hS : ∀ y, R₁ ≤ row.S (ψ y)) :
    row.MovingAt τ ∧
    ∀ i : row.A, ∃ paid : (∀ j, a.ShotPrice frames levels e₀ he₀ (mark i)
      (f j).i h₀ (f j).hi (lift i) π u₁ (row.depth ∘ ψ) ℓ), ∃ D₂ : ℝ,
      (∀ j, (paid j).ink.s (Emb.ofCompleted none τ) ≤ D₂) ∧
        ∀ y, D₂ < row.S (row.ax y) := by
  constructor
  · apply row.movingAt_of_local
    intro i
    obtain ⟨issued, hrow⟩ := read i
    obtain ⟨paid, hp⟩ := analytic i
    exact physical_row_moving h₀ (fun j => (f j).translate (δ.raw (mark i)))
      row ψ hψ σ₁ θ hs hc τ i issued paid hrow hp hS
  · intro i
    obtain ⟨paid, hp⟩ := analytic i
    refine ⟨paid, D₁, fun j => (hp j).1, fun y => ?_⟩
    rw [← hψ y]
    exact hD.trans_le (hS _)

end Occurrence
end SeedLines
end SectionConjecture.LogBound.TraceCharts
