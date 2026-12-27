import SectionConjecture.LogBound.TraceCharts.AssignedObservation
import SectionConjecture.LogBound.TraceCharts.OrderedGerm

/-!
# Assigning a full physical list on a common evaluation

Use the Taylor identity of just one lift on the physical path.
The numbering of the arithmetic rows gives the assignment at the
endpoint, including the moving frequencies of the window. The
default period point can be chosen once for both lists.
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

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable [Fintype Λ₀] [Fintype J] [FiniteDimensional K L]
  {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀)
  {X I₁ J₁ : Type} [Fintype X] [DecidableEq X] {bank : Scored.Bank X}
  (leaf : Fin w₀ → I₁ → R.SheetLeaf paths frames levels b₀ N₀ d₀ bank.Leg)
  {κ : ℝ} {hk : 2 ≤ κ} {b₁ j₁ : ℕ} {q₁ : ℝ} {c₁ : RowLaws.Parameters} {ι₁ : Type}
  (m m' : MarkedRows hk b₁ j₁ (R.sheetCount paths frames levels w₀) q₁
    (c₁.ordinary + c₁.privateDim))
  [NeZero d₀] {ζ : m.K} (hζ : IsPrimitiveRoot ζ d₀)
  (jσ jκ : m.L) {ρ ρ₀ : ℝ}
  (hb : ∀ χ, overPeriod o cuts hg (periodProjection α C) L₀ χ → R.coverDisc H₀ L₀ b χ)
  (hρ : 1 < ρ) (hlt : ρ < ρ₀)
  (hr : ∀ z ∈ ball (0 : m.L → ℂ) ρ₀, ∀ j, H₀ * (1 + L₀) < m.S j →
    ‖scale m.e m.S j z‖ ^ (m.e j).val < exp (-H₀ * (1 + L₀)))
  (hσ : m.e jσ = 1) (hs : H₀ * (1 + L₀) < m.S jσ) (hk' : H₀ * (1 + L₀) < m.S jκ)
  (hκ : ∀ i c, (m.e jκ).val =
    Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (leaf i c).moving.i))))

local notation "graph₀" => R.sheetGraph allPaths allFrames allLevels Prod.snd ev hx w₀

open OAI.Analysis.Harmonic
open scoped OAI.Analysis.Harmonic

variable {s₀ : Slots c₁ g} (o₀ : s₀.Outer b₁) (a₀ a' : ι₁) (t t' : UnitAddTorus (Fin g))
  {U₁ : Fin w₀ → I₁ → Type} [∀ j c, Fintype (U₁ j c)]
  (ψ : ∀ j c, U₁ j c ↪ m.L) (ψ' : Unit ↪ m.L) (hψ : ψ' () = jκ)
  (series : ∀ j c, Air (U₁ j c) qbar (leaf j c).moving.Port)
  (p₀ : Fin w₀ → I₁ → GrowthBudget m.K (m.e ∘ ψ'))
  (hseed : ∀ j c, Stored m.ι (p₀ j c) (leaf j c).seed)
  (hprice : ∀ j c i, (p₀ j c).h none
    ((palette m (s₀.recover b₁ (o₀, a₀, t))).1.1.comp m.ι) i ≤ m.S (ψ' i))

variable {u v : Term (Atom I₁ J₁)} {right : Branch (Atom I₁ J₁)}
  (perm : Fin w₀ → J₁ → Equiv.Perm bank.Leg) (r : X ≃ bank.Leg)
  (present future : Fin w₀ → Set bank.Leg) (C₁ C₂ : Fin w₀ → ℝ)
  (fallback : Fin w₀ → Stack.Window bank (units hk b₁ j₁).lam (Branch.compile u) right)
  (hS : IsOpen S) (hw : 0 < w₀)

local notation "count₀" => R.sheetCount paths frames levels w₀
local notation "obs₁" => s₀.recover b₁ (o₀, a₀, t)
local notation "obs₂" => s₀.recover b₁ (o₀, a', t')
local notation "endpoint" => palette m' obs₂
local notation "point₀" => tint m'.e m'.S (Prod.snd (palette m' obs₂))

open Receiver.Pullback
attribute [local instance] PairPatch.ring PairPatch.alg

variable {X₁ I₀ I₂ Z : Type} [Fintype I₂] [Fintype Z]
  {slot : X₁ → O.R} {δ : I₀ → O.R} (P₁ : PairPatch O C.P.d slot δ)
  {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z} (u₁ : Axes.Inputs d₁ E₁ I₂)
  {Γ₁ : Type} [Fintype Γ₁] [Nonempty Γ₁]
  (b₂ : Localization.Away C.P.d →+* k) (χ : k →+* qbar)
  (r₁ : MarkingOrder Γ₁ (fun x : Sol b₂ (C.P.Cover B.ring) => Sol x.toRingHom
    (⨂[C.P.Cover B.ring] t : Λ₀ × J, R.sheet (frames t.1) (levels t.1) t.2)))
  {I₃ : Type} (w : I₃ → P₁.A) (η : X₁ ⊕ I₃ → Option I₂)

local notation "ringC" => Receiver.Pullback.Cover P₁.plus.toRingHom N₁
local notation "mixed" => Sum.elim (P₁.left ∘ slot) w
local notation "π" => fromCover P₁.plus.toRingHom N₁
local notation "mark" => orderedSheet (D := Towers) (N := N₁) b₂ χ r₁
local notation "τ₀" => (endpoint).1.1

set_option maxHeartbeats 400000 in
/-- The same sheet receives either list, with arbitrary choice of
the common reference label. No graph lift is assumed on the ray. -/
theorem assigned_ordered [NeZero N₀] [NeZero count₀]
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
    {U₂ : Set ℂ} (ho : IsOpen U₂) (hc : Convex ℝ U₂) (hz : 0 ∈ U₂) (h₁ : 1 ∈ U₂)
    (path : ℂ → Space g) (hp : DifferentiableOn ℂ path U₂) (hps : Set.MapsTo path U₂ S)
    (order : Fin count₀ ≃ Fin r₁.marks × Fin w₀)
    (p₁ : Γ₁ → ringC →+* qbar) (hbase : ∀ t, (p₁ t).comp π = χ.comp (r₁.base t).toRingHom)
    (hpair : ∀ t t', (p₁ t).comp (algebraMap P₁.A ringC) =
      (p₁ t').comp (algebraMap P₁.A ringC)) (y : Z → ℂ) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
    ∀ (lift : ∀ t, Receiver.Lift k (p₁ t) η) (t₀ : Fin r₁.marks),
    (letI := χ₁.toAlgebra
     have hi : (algebraMap k ℂ).comp incl = algebraMap F ℂ := hχ
     ∀ᶠ z : ℂ in 𝓝 0,
       (((readPoint (lift (r₁.lift t₀)) u₁ τ₀ (z • y)).comp π).comp
         (algebraMap R₁ N₁)).comp (algebraMap O.R R₁) =
         chartValue O (pointAt hi α o.lie (path z))) →
    (∀ j, (u₁.val j).support.Finite) → bank.W.Plain r →
    R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := η) (k₁ := k)
      paths frames levels h₀ leaf m m' jσ jκ o₀ a' t' u v perm present future C₁ C₂
      π u₁ order mark (fun t => p₁ (r₁.lift t)) (fun t => lift (r₁.lift t)) y →
    (R.sheetCover paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b h₀ leaf m
      obs₁ hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ ψ ψ' hψ series p₀ hseed hprice
      perm r present future C₁ C₂ q₁ fallback hS hw).Assigned m' obs₂ v (path 1) := by
  let := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
  have he₁ := C.P.etale B.ring
  have he₂ : Algebra.Etale (MvPolynomial (X₁ ⊕ I₃) k) ringC :=
    cover_etale P₁.plus.toRingHom N₁ mixed het
  intro lift t₀ hsum hf hr₀ rows
  have hpath : ∀ᶠ z in 𝓝 0, path z ∈ S := by
    filter_upwards [ho.mem_nhds hz] with z hz
    exact hps hz
  have hG := R.ordered_germ allPaths allFrames allLevels Prod.snd ev hx α hincl o P₁ u₁ τ₀
    b₂ χ r₁ w ev₁ χ₁ hχ hE₁ f₀ j₀ e₀ hj he hρ₁ het hS cuts hg i hT c₀
    hdom hE b hb hf p₁ hbase hpair η y path hpath lift t₀ hsum
  refine (hG.2 order).elim fun graph hgraph => ?_
  refine hgraph.elim fun W hW => ?_
  refine hW.elim fun V₀ hv => ?_
  exact R.assigned_observation paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b
    h₀ leaf m m' hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ o₀ a₀ a' t t' ψ ψ' hψ series p₀
    hseed hprice perm r present future C₁ C₂ fallback hS hw π u₁ j₀ e₀ hj₀ he₀
    ho hc hz h₁ path hp hps order mark (p₁ ∘ r₁.lift) hG.1 (fun t => lift (r₁.lift t))
    graph y hv.1 hv.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1
    hv.2.2.2.2.2.2.2 hf hr₀ rows

end BlockModel
end SectionConjecture.LogBound.TraceCharts
