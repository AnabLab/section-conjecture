import SectionConjecture.LogBound.TraceCharts.SeedLocalShot
import SectionConjecture.LogBound.TraceCharts.SeedSheetFamily
import SectionConjecture.LogBound.TraceCharts.SheetGerm

/-!
# Read one ordered array on the common graph of all the seed lines

Trmean 217–268. The local bound may be chosen at the observed place.
It pays for the registered wire and reads the actual tags at every
position of the prescribed order.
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
  (pitch : ℕ+) (hpitch : ∀ i, Nat.card (GL (frames i).I (ZMod (2 ^ levels i))) ∣ pitch.val)

variable [DecidableEq Seed] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "Towers" => AtOrder.joint a frames levels pitch hpitch
local notation "N₁" => C.P.Cover B.ring


variable {H₀ L₀ : ℝ}

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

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
  (b : a.Discs)

local notation "R₁" => Localization.Away C.P.d
local notation "xb" => AtOrder.base a frames levels pitch hpitch

open HodgeBounds.DiagramBounds BoundaryCosts LeafTemplates LeafPlacement
open Seating Arena SeedCompilation Adapter ShiftedLattice Construction
open CostedLists OperandSheets OperandLetters PriceChange SeedEstimates.ArchSlice
open scoped Grid Alphabet
local instance observedRowSky : InterpolationSystem := recovery.sky

variable [FiniteDimensional K L]
  {w₀ : ℕ} [NeZero w₀] {b₁ j₁ : ℕ} {κ : ℝ} {hk : 2 ≤ κ}
  {c₁ : RowLaws.Parameters} {ι₁ : Type} {cap ε : ℝ} {env : Envelope}

local notation "graph₀" => AtOrder.graph a frames levels pitch hpitch ev hx w₀

variable {B₀ : Type} [Fintype B₀] {ι₂ : B₀ → Type} [∀ z, Finite (ι₂ z)]
    {J₀ α₀ η η' : ℝ} {v : Moving ι₂ κ J₀ α₀}
    {s₀ : SeedEstimates.Program κ η' J₀ α₀} {M : Reg ℕ} {d : ℕ → ℕ}
    [∀ i, NeZero (d i)]
    {R₀ : Type} {m₁ m₂ : Menu} {hm : v.prep.meal.menu = m₁} {hm' : s₀.prep.meal.menu = m₂}
    {t₁ C₂ ζ : ℝ} {r₀ : R₀ → List ℝ} {fit : Fits (Sum.elim (pairSites κ m₁ m₂) r₀) t₁}
    {F₁ : SignalTerms.Tree R₀} {q₁ : ℕ} {hc₂ : 0 < C₂} {K₂ : ℝ} {hz : 0 < ζ}
    {D₀ : DigitLayout (v.page η (j₁ + 3)) M (scalarPage s₀ (j₁ + 3))
      (pairSites κ m₁ m₂) r₀}
    {hw : ((v.page η (j₁ + 3)).prod (M.prod (scalarPage s₀ (j₁ + 3)))).Dyadic}
    (row : BeltRows v η s₀ (j₁ + 3) M w₀ d hm hm' fit F₁ q₁ hc₂ K₂ hz
      D₀ hw b₁ c₁ (AtOrder.sheetCount a frames levels pitch hpitch w₀) hk j₁ cap ε env)
    (cloud : BeltCloud v η (j₁ + 3) d b₁ (AtOrder.graph a frames levels pitch hpitch ev hx w₀))

open HodgeBounds.FourierGates (PrescribedBranch)
open OAI.Analysis.Harmonic

variable {slots : TraceRows.Slots c₁ g} (x : slots.Outer b₁) (a₁ : ι₁) (t' : UnitAddTorus (Fin g))
  {b₀ : ℕ} (h₀ : 1 ≤ b₀)
  (δ₀ : a.TicketShift frames levels pitch hpitch)
  (f : ∀ j, a.BeltSource frames levels b₀ (SeedEstimates.band ι₂ v.p j))

local notation "obs₁" => slots.recover b₁ (x, a₁, t')

open Receiver.Pullback
attribute [local instance] PairPatch.ring PairPatch.alg

variable {X₁ I₀ I₂ Z : Type} [Fintype I₂] [Fintype Z] [DecidableEq Z]
  {slot : X₁ → O.R} {δ : I₀ → O.R} (P₁ : PairPatch O C.P.d slot δ)
  {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z} (u₁ : Axes.Inputs d₁ E₁ I₂)
  {Γ₁ : Type} [Fintype Γ₁] [Nonempty Γ₁]
  (b₂ : Localization.Away C.P.d →+* k) (χ : k →+* qbar)
  (r₁ : MarkingOrder Γ₁ (fun x : Sol b₂ (C.P.Cover B.ring) => Sol x.toRingHom
    (AtOrder.joint a frames levels pitch hpitch)))
  {I₃ : Type} (w : I₃ → P₁.A) (η₁ : X₁ ⊕ I₃ → Option I₂)

local notation "ringC" => Receiver.Pullback.Cover P₁.plus.toRingHom N₁
local notation "mixed" => Sum.elim (P₁.left ∘ slot) w
local notation "π" => fromCover P₁.plus.toRingHom N₁
local notation "mark" => orderedSheet (D := Towers) (N := N₁) b₂ χ r₁
local notation "τ₀" => Prod.fst (Prod.fst x)

variable {ℓ : PrescribedBranch ℂ}
  (ψ : Z ↪ row.Y) (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = row.ax b)
  (σ₁ : qbar →+* ℂ) (θ : row.Y → Circle)
  (hs : row.S (ψ d₁.sigma) = ℓ.S true) (hc : row.S (ψ d₁.cusp) = ℓ.S false)

include hT hdom hE in
set_option maxHeartbeats 400000 in
/-- The local prices are indexed by the actual physical markings.
Neither the marked order nor the price depends on the path. -/
theorem observed_belt
    (ev₁ : Evaluation C Λ' S) (χ₁ : k →+* ℂ)
    (hχ : χ₁.comp incl = algebraMap F ℂ)
    (hE₁ : letI := χ₁.toAlgebra
           have hi : (algebraMap k ℂ).comp incl = algebraMap F ℂ := hχ
           ∀ v ∈ S, ev₁.u v = chartValue O (pointAt hi α o.lie v))
    (f₀ : R₁ ≃+* R₁) (j₀ : N₁ ≃+* N₁) (e₀ : Towers ≃+* Towers)
    (hj : ∀ r : R₁, j₀ (algebraMap R₁ N₁ r) = algebraMap R₁ N₁ (f₀ r))
    (he : ∀ x : N₁, e₀ (algebraMap N₁ Towers x) = algebraMap N₁ Towers (j₀ x))
    (hρ₁ : ∀ v ∈ S, (ev₁.ρ hx v).comp f₀.toRingHom = ev.ρ hx v)
    (hj₀ : ∀ t, j₀.toRingHom.comp (a.coverBase t) = a.coverBase t)
    (he₀ : ∀ φ : Towers →+* qbar, (xb φ).comp j₀.toRingHom = xb (φ.comp e₀.toRingHom) ∧
      a.SameReadings frames levels pitch hpitch φ (φ.comp e₀.toRingHom))
    (het : (MvPolynomial.aeval (R := k) mixed).toRingHom.Etale)
    (hS : IsOpen S)
    (hb : ∀ χ, overPeriod o cuts hg (periodProjection α C) L₀ χ →
      ∀ t, (a.line t).seedDiscAt H₀ L₀ χ (b t χ))
    (hf : ∀ j, (u₁.val j).support.Finite)
    (labels : row.A ≃ Fin r₁.marks)
    (p₁ : Γ₁ → ringC →+* qbar) (hbase : ∀ t, (p₁ t).comp π = χ.comp (r₁.base t).toRingHom)
    (hpair : ∀ t t', (p₁ t).comp (algebraMap P₁.A ringC) =
      (p₁ t').comp (algebraMap P₁.A ringC))
    {D₁ R₂ : ℝ} (hD : D₁ < R₂) (hdepth : ∀ y, R₂ ≤ row.S (ψ y)) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
    ∀ (lift : ∀ t, Receiver.Lift k (p₁ t) η₁)
    (_read : ∀ i : row.A, ∃ paid : (∀ j, a.ShotPrice frames levels pitch hpitch (mark (labels i))
      (f j).i h₀ (f j).hi (lift (r₁.lift (labels i))) π u₁ (row.depth ∘ ψ) ℓ),
      (⟨row.p i, row.b i⟩ : Σ p : HRead v, p.moving.Chart row.Y) =
        (⟨beltRead v (fun j => (f j).translate (δ₀.raw (mark (labels i))))
            paid σ₁ (row.S ∘ ψ) hs hc (θ ∘ ψ),
          beltChart v (fun j => (f j).translate (δ₀.raw (mark (labels i))))
            σ₁ row.depth row.S θ ψ row.ax hψ paid hs hc⟩ :
          Σ p : HRead v, p.moving.Chart row.Y))
    (_localBound : ∀ i : Fin r₁.marks, ∃ paid : (∀ j,
        a.ShotPrice frames levels pitch hpitch (mark i)
      (f j).i h₀ (f j).hi (lift (r₁.lift i)) π u₁ (row.depth ∘ ψ) ℓ),
        ∀ j, (paid j).LocalAt τ₀ D₁ R₂),
    (∀ y, H₀ * (1 + L₀) < row.S (row.ax y)) →
    (∃ ρ > (1 : ℝ),
      (∀ z ∈ ball (0 : row.Y → ℂ) ρ, ∀ t, H₀ * (1 + L₀) < row.S t →
        ‖scale row.depth row.S t z‖ ^ (row.depth t).val < exp (-H₀ * (1 + L₀))) ∧
      ∀ u : Towers →+* ℂ, a.onDiscs frames levels pitch hpitch b H₀ L₀ u →
      ∀ w l, cloud.tags u w l =
        ticketTags δ₀ v η (j₁ + 3) b₁ f h₀ b τ₀ row.depth row.S
          (row.ax true) (row.ax false) ρ (row.angles obs₁) u l) →
    row.MovingAt τ₀ ∧
    ∀ path : ℂ → Space g, (∀ᶠ z in 𝓝 0, path z ∈ S) →
    (letI := χ₁.toAlgebra
     have hi : (algebraMap k ℂ).comp incl = algebraMap F ℂ := hχ
     ∀ᶠ z : ℂ in 𝓝 0,
       (((readPoint (lift (r₁.lift (labels row.first))) u₁ τ₀
         (z • (row.point obs₁ ∘ ψ))).comp π).comp
         (algebraMap R₁ N₁)).comp (algebraMap O.R R₁) =
         chartValue O (pointAt hi α o.lie (path z))) →
    letI : NeZero (graph₀).w := inferInstanceAs (NeZero w₀)
    row.Germ graph₀ cloud obs₁ path := by
  let := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
  intro lift read localBound depth tags
  have prices := physical_row_prices h₀ f row ψ hψ σ₁ θ hs hc δ₀ τ₀
    (fun i => mark (labels i)) (fun i => p₁ (r₁.lift (labels i)))
    (fun i => lift (r₁.lift (labels i))) read hD (fun i => localBound (labels i)) hdepth
  refine ⟨prices.1, fun path hpath hsum => ?_⟩
  refine tags.elim fun ρ h => ?_
  let y := row.point obs₁ ∘ ψ
  refine (a.sheets frames levels pitch hpitch).physical_germ α o cuts hg i hincl ev hx hT c₀
    hdom hE (fun χ => ∀ t, (a.line t).seedDiscAt H₀ L₀ χ (b t χ)) row cloud obs₁
    P₁ u₁ b₂ χ r₁ w η₁ ev₁ χ₁ hχ hE₁ f₀ j₀ e₀ hj he hρ₁ he₀ het hS hb hf labels
    p₁ hbase hpair y path hpath lift (labels row.first) hsum ?_
  intro _ i₁ t moved π' hv graph start W hW cont hbase' hh disc w' j l
  have hπ (s) : (π).comp (a.coverBase s) = π'.comp (a.coverBase s) :=
    congrArg (fun d : (a.line s).M.D.R →+* N₁ => (π).comp d) (hj₀ s).symm
  obtain ⟨issued, hrow⟩ := read i₁
  obtain ⟨analytic, D₂, hw₁, hD₁⟩ := prices.2 i₁
  exact physical_germ_shot h₀ f δ₀ b row cloud x a₁ t' ψ hψ σ₁ θ hs hc i₁ issued analytic
    hrow y (fun _ _ => rfl) hf hw₁ hD₁ depth h.1 h.2.1 h.2.2 moved hv π' hπ graph start W
    hW cont hbase' hh disc w' j l

end SeedLines
end SectionConjecture.LogBound.TraceCharts
