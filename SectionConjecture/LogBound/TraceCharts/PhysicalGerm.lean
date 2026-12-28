import SectionConjecture.LogBound.PriceChange.BeltForms
import SectionConjecture.LogBound.TraceCharts.OrderedGerm
import SectionConjecture.LogBound.TraceCharts.RebaseRoute
import SectionConjecture.LogBound.TraceCharts.SheetCover

/-!
# An ordered physical germ for a collected bank

Trmark 437–483 and trmean 217–250. One Taylor identity at a lift
determines the graph for all occurrences. Relabel just the marking
component of the issued order, keeping each window in its own position.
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
variable {H₀ L₀ : ℝ}

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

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
  (b : ((C.P.Cover B.ring) →+* ℂ) → ℂ → R.M.D.R →+* ℂ)

local notation "R₁" => Localization.Away C.P.d
local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

open HodgeBounds.DiagramBounds BoundaryCosts LeafTemplates LeafPlacement
open Seating Arena SeedCompilation Adapter ShiftedLattice Construction
open CostedLists OperandSheets OperandLetters PriceChange SeedEstimates.ArchSlice
open scoped Grid Alphabet
local instance physicalGermSky : InterpolationSystem := recovery.sky

variable [Fintype Λ₀] [Fintype J] [FiniteDimensional K L]
  {w₀ : ℕ} [NeZero w₀] {b₁ j₁ : ℕ} {κ : ℝ} {hk : 2 ≤ κ}
  {c₁ : RowLaws.Parameters} {ι₁ : Type} {cap ε : ℝ} {env : Envelope}

local notation "graph₀" => R.sheetGraph allPaths allFrames allLevels Prod.snd ev hx w₀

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
      D₀ hw b₁ c₁ (R.sheetCount paths frames levels w₀) hk j₁ cap ε env)
    (cloud : BeltCloud v η (j₁ + 3) d b₁ (R.sheetGraph (fun t : Λ₀ × J => paths t.1)
      (fun t : Λ₀ × J => frames t.1) (fun t : Λ₀ × J => levels t.1) Prod.snd ev hx w₀))
    (x : PriceRows.Arch c₁ b₁ ι₁)

open Receiver.Pullback
attribute [local instance] PairPatch.ring PairPatch.alg

variable {X₁ I₀ I₂ Z : Type} [Fintype I₂] [Fintype Z]
  {slot : X₁ → O.R} {δ : I₀ → O.R} (P₁ : PairPatch O C.P.d slot δ)
  {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z} (u₁ : Axes.Inputs d₁ E₁ I₂)
  {Γ₁ : Type} [Fintype Γ₁] [Nonempty Γ₁]
  (b₂ : Localization.Away C.P.d →+* k) (χ : k →+* qbar)
  (r₁ : MarkingOrder Γ₁ (fun x : Sol b₂ (C.P.Cover B.ring) => Sol x.toRingHom
    (⨂[C.P.Cover B.ring] t : Λ₀ × J, R.sheet (frames t.1) (levels t.1) t.2)))
  {I₃ : Type} (w : I₃ → P₁.A) (η₁ : X₁ ⊕ I₃ → Option I₂)

local notation "ringC" => Receiver.Pullback.Cover P₁.plus.toRingHom N₁
local notation "mixed" => Sum.elim (P₁.left ∘ slot) w
local notation "π" => fromCover P₁.plus.toRingHom N₁
local notation "mark" => orderedSheet (D := Towers) (N := N₁) b₂ χ r₁
local notation "τ₀" => Prod.snd (Prod.fst (Prod.fst x))

include hT hdom hE in
set_option maxHeartbeats 400000 in
/-- Supply the whole marking graph to the individual shots of an actual row.
The remaining input is evaluated on a single occurrence of the original
list, with the unaltered wire, the rebased projection and the same lift
of the fixed coordinate inputs. -/
theorem physical_germ
    (ev₁ : Evaluation C Λ' S) (χ₁ : k →+* ℂ)
    (hχ : χ₁.comp incl = algebraMap F ℂ)
    (hE₁ : letI := χ₁.toAlgebra
           have hi : (algebraMap k ℂ).comp incl = algebraMap F ℂ := hχ
           ∀ v ∈ S, ev₁.u v = chartValue O (pointAt hi α o.lie v))
    (f₀ : R₁ ≃+* R₁) (j₀ : N₁ ≃+* N₁) (e₀ : Towers ≃+* Towers)
    (hj : ∀ r : R₁, j₀ (algebraMap R₁ N₁ r) = algebraMap R₁ N₁ (f₀ r))
    (he : ∀ x : N₁, e₀ (algebraMap N₁ Towers x) = algebraMap N₁ Towers (j₀ x))
    (hρ₁ : ∀ v ∈ S, (ev₁.ρ hx v).comp f₀.toRingHom = ev.ρ hx v)
    (hj₀ : j₀.toRingHom.comp R.coverBase = R.coverBase)
    (he₀ : ∀ φ : Towers →+* qbar, (xb φ).comp j₀.toRingHom = xb (φ.comp e₀.toRingHom) ∧
      R.SameReadings paths frames levels φ (φ.comp e₀.toRingHom))
    (het : (MvPolynomial.aeval (R := k) mixed).toRingHom.Etale)
    (hS : IsOpen S)
    (hb : ∀ χ, overPeriod o cuts hg (periodProjection α C) L₀ χ → R.coverDisc H₀ L₀ b χ)
    (hf : ∀ j, (u₁.val j).support.Finite)
    (labels : row.A ≃ Fin r₁.marks)
    (p₁ : Γ₁ → ringC →+* qbar) (hbase : ∀ t, (p₁ t).comp π = χ.comp (r₁.base t).toRingHom)
    (hpair : ∀ t t', (p₁ t).comp (algebraMap P₁.A ringC) =
      (p₁ t').comp (algebraMap P₁.A ringC))
    (y : Z → ℂ) (path : ℂ → Space g) (hpath : ∀ᶠ z in 𝓝 0, path z ∈ S) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
    ∀ (lift : ∀ t, Receiver.Lift k (p₁ t) η₁) (t₀ : Fin r₁.marks),
    (letI := χ₁.toAlgebra
     have hi : (algebraMap k ℂ).comp incl = algebraMap F ℂ := hχ
     ∀ᶠ z : ℂ in 𝓝 0,
       (((readPoint (lift (r₁.lift t₀)) u₁ τ₀ (z • y)).comp π).comp
         (algebraMap R₁ N₁)).comp (algebraMap O.R R₁) =
         chartValue O (pointAt hi α o.lie (path z))) →
    (Algebra.Etale (MvPolynomial (X₁ ⊕ I₃) k) ringC →
      ∀ a₁ : row.A,
      let t := labels a₁
      let moved := (mark t).comp e₀.toRingHom
      let π' := (π).comp j₀.toRingHom
      R.SameReadings paths frames levels (mark t) moved →
      (π).comp R.coverBase = π'.comp R.coverBase →
      ∀ graph : (Z → ℂ) → Towers →+* ℂ, graph 0 = (τ₀).comp moved →
      ∀ W : Set (Z → ℂ), W ∈ 𝓝 0 →
      (∀ c, ContinuousOn (fun z => graph z c) W) →
      (p₁ (r₁.lift t)).comp π' = xb moved →
      (∀ z ∈ W, (readPoint (lift (r₁.lift t)) u₁ τ₀ z).comp π' = xb (graph z)) →
      (∀ z ∈ W, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ (b ∘ xb) (graph z)) →
      ∀ (w' : Fin w₀) (j : B₀ × Fin v.N) (l : Fin (w₀ * d b₁)), ∀ᶠ z : ℂ in 𝓝 0,
        z • y ∈ W →
        let u' := ordinaryRay (beltAxes ((row.p a₁).moving.r j).axis)
          (FourierPump.read (row.ax true) (row.ax false) 1 (row.point x) l (0 : Fin 1) ∘
            (row.b a₁).wire j) z
        let g' := ((row.p a₁).moving.r j).full
          (TensorBand.span (j₁ + 3)) b₁ (TensorBand.tone κ η (j₁ + 3) b₁)
        ∃ h : AbsoluteGate τ₀ u' g',
          cloud.tags (graph (z • y)) w' l j = evalUnit τ₀ u' g' h) →
    letI : NeZero (graph₀).w := inferInstanceAs (NeZero w₀)
    row.Germ graph₀ cloud x path := by
  let := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
  have he₁ := C.P.etale B.ring
  have he₂ : Algebra.Etale (MvPolynomial (X₁ ⊕ I₃) k) ringC :=
    cover_etale P₁.plus.toRingHom N₁ mixed het
  intro lift t₀ hsum shots
  have hG := R.ordered_germ allPaths allFrames allLevels Prod.snd ev hx α hincl o P₁ u₁ τ₀
    b₂ χ r₁ w ev₁ χ₁ hχ hE₁ f₀ j₀ e₀ hj he hρ₁ het hS cuts hg i hT c₀
    hdom hE b hb hf p₁ hbase hpair η₁ y path hpath lift t₀ hsum
  let order := row.order.trans (Equiv.prodCongr labels (Equiv.refl (Fin w₀)))
  obtain ⟨Q', W, V₀, hW, hV, maps, start, cont, hh, hcont, inj⟩ := hG.2 order
  refine ⟨fun a z => Q' (order a).1 (z • y), V₀, hV, hcont, inj, ?_⟩
  intro a₁ j l
  let t := (order a₁).1
  let moved := (mark t).comp e₀.toRingHom
  let π' := (π).comp j₀.toRingHom
  have hπ : (π).comp R.coverBase = π'.comp R.coverBase :=
    congrArg (fun d : R.M.D.R →+* N₁ => (π).comp d) hj₀.symm
  have hp : (p₁ (r₁.lift t)).comp π' = xb moved :=
    (congrArg (fun c : N₁ →+* qbar => c.comp j₀.toRingHom) (hG.1 t)).trans (he₀ _).1
  have ray := shots he₂ (row.order a₁).1 (he₀ (mark t)).2 hπ (Q' t) (start t) W hW
    (cont t) hp (fun z hz => (hh t z hz).1) (fun z hz => (hh t z hz).2) (order a₁).2 j l
  filter_upwards [ray, hV] with z hz hv
  exact hz (maps hv)

end BlockModel
end SectionConjecture.LogBound.TraceCharts
