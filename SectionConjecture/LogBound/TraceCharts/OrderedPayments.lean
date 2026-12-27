import SectionConjecture.LogBound.TraceCharts.BeltAllowance
import SectionConjecture.LogBound.PriceChange.ShotAllowance

/-!
# The slope at the original H positions

Trchoice 34–107. Select tickets for the full ordered list before the phases
and day are known. Apply the joint allowance across embeddings to the same
tickets used for the local estimate at the reserved prime.
-/

set_option autoImplicit false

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

variable [Finite J] {h₀ : 1 ≤ b₀}
  {A₁ X₁ I₁ : Type} [CommRing A₁] [Algebra (MvPolynomial X₁ k) A₁]
  [Algebra.Etale (MvPolynomial X₁ k) A₁]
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
    {Γ₁ Ω Y₁ : Type} [Fintype Γ₁] [Nonempty Γ₁] [Fintype Ω]
    {b₂ : Localization.Away C.P.d →+* k} {χ : k →+* qbar}
    {r₁ : MarkingOrder Γ₁ (fun x : Sol b₂ (C.P.Cover B.ring) => Sol x.toRingHom
      (⨂[C.P.Cover B.ring] t : Λ₀ × J, R.sheet (frames t.1) (levels t.1) t.2))}
    (labels : Ω ≃ Fin r₁.marks)
    {p₁ : Γ₁ → A₁ →+* qbar} {lifts : ∀ g, Receiver.Lift k (p₁ g) η}
    (e₁ : Y₁ → ℕ+) (W : Y₁ → ℝ)
    (ψ : J₁ ↪ Y₁) (ax : Bool ↪ Y₁)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = ax b)
    (hs₁ : W (ψ d₁.sigma) = ℓ.S true) (hc₁ : W (ψ d₁.cusp) = ℓ.S false)

open CompositeHeights (Airy)
open OperandSheets HSlots

local notation "atLabel" => orderedSheet (N := C.P.Cover B.ring) (D := ⨂[C.P.Cover B.ring] t : Λ₀ × J,
  R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t)) b₂ χ r₁
local notation "coordsAt" y:max =>
  R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames (BeltSource.i (f y))) b₀)

set_option maxHeartbeats 400000 in
/-- The global allowance and local test on the chosen family of shots.
The same index in the marking order can occur in any number of windows. -/
theorem ordered_payments {major B₁ : Airy qbar} {n₁ : ℕ}
    {T₁ : Option Nat.Primes → Finset J₁} {hT : ∀ p, T₁ p ⊆ d₁.free}
    {test : (Emb qbar → ℝ) → Prop} {ι' : Type} {seed : ι' → SeedBase} {menu : FareMenu J₁}
    {e : J₁ → ℕ+}
    (listed : R.ListedPrices paths frames levels h₀ (atLabel) (fun o => lifts (r₁.lift o))
      π u₁ e B₁ n₁ T₁ hT (fun z => (∀ v, z v ≤ major v) ∧ test z) seed menu)
    {d₀ H₀ T₀ : ℝ} (hk : 1 ≤ κ) (hd : 0 ≤ d₀)
    (hm : Emb.Budget major.val H₀) (ha : Emb.Budget B₁.val T₀)
    (hg : geo (fun _ : I₁ => 1) (fun _ => 1) ≤ d₀) (hn : (n₁ : ℝ) ≤ κ ^ 2)
    (hc : ∀ j, (e d₁.cusp).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (f j).i))))
    (he : e₁ ∘ ψ = e) (hℓ : e d₁.cusp = ℓ.d) :
    ∃ prices : ∀ (x : Ω) (j : B₀ × Fin v.N),
      R.ShotPrice paths frames levels ((atLabel) (labels x)) (f j).i h₀ (f j).hi
        (lifts (r₁.lift (labels x))) π u₁ (e₁ ∘ ψ) ℓ,
    (∀ x j, (prices x j).slots = T₁ ∧ (prices x j).lifts = B₁ ∧ (prices x j).degree = n₁ ∧
      (prices x j).change = ((lifts (r₁.lift (labels x))).feasible (coordsAt j)
        (π.comp R.coverBase)).lowest ∧
      test (fun u => (prices x j).change u + (prices x j).ink.s u)) ∧
    ∀ {L₂ : Type} [Field L₂] [NumberField L₂] (φ : L₂ →+* qbar) (σ₁ : qbar →+* ℂ)
      (θ : Y₁ → Circle) (η₀ : ℝ) (n₀ i : ℕ),
      let p := fun x : Ω => beltRead v f (prices x) σ₁ (W ∘ ψ) hs₁ hc₁ (θ ∘ ψ)
      let q := fun x : Ω => beltChart v f σ₁ e₁ W θ ψ ax hψ (prices x) hs₁ hc₁
      ∀ y, (HRead.beltPoint p q η₀ φ n₀ i e₁).slope y ≤
        T₀ + (H₀ + 1 + d₀ + 2 * (1 + Real.log κ)) := by
  obtain ⟨pay, budget, ticket⟩ := repeated_shots (R := R) (paths := paths)
    (frames := frames) (levels := levels) (h₀ := h₀) (mark := atLabel)
    (lift := r₁.lift) (L₁ := lifts) (p₁ := p₁) (π := π) (u₁ := u₁)
    (e₁ := e) (B₁ := B₁) (n₁ := n₁) (T₁ := T₁) (hT := hT)
    (test := test) (seed := seed) listed hk hd hm ha hg hn Wire.joint_allowance
  choose prices spec using fun x => ticket (band := SeedEstimates.band ι₀ v.p)
    f hc (e₁ ∘ ψ) he ℓ hℓ (labels x)
  refine ⟨prices, fun x j => ?_, ?_⟩
  · obtain ⟨a, b, c, d, e, _⟩ := spec x j
    exact ⟨a, b, c, d, e⟩
  · intro L₂ _ _ φ σ₁ θ η₀ n₀ i _ _ y
    exact orderedPoint_slope v f σ₁ labels e₁ W θ ψ ax hψ hs₁ hc₁ prices η₀ φ n₀ i
      (pay := pay) budget (fun x j => (spec x j).2.2.2.2.2) y

end BlockModel
end SectionConjecture.LogBound.TraceCharts
