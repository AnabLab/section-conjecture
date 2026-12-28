import SectionConjecture.LogBound.TraceCharts.IssuedObservation
import SectionConjecture.LogBound.TraceCharts.LetterEstimates
import SectionConjecture.LogBound.TraceCharts.OrderedSheets

/-!
# Simultaneous moving prices at the issued positions

Trperiod 982–1013 and trmean 190–250. Keep the same price estimate for
the two expansions even when the orders of the marked lifts differ.
The compact condition is on the underlying pair point, before choosing
a marking above it. No restriction on the number of letter addresses is needed.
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

open LocalSplitting Receiver Pullback Radial Ground

variable [DecidableEq J]
  {A₁ : Type} [CommRing A₁] [Algebra k A₁]
  (m : Localization.Away C.P.d →+* A₁) {X₁ Y₁ : Type} [Fintype X₁] [Fintype Y₁]
  (a₁ : X₁ ⊕ Y₁ → A₁)
  (p₀ : A₁ →ₐ[k] k) (hm : p₀.toRingHom.comp m = C.P.zeroPoint)
  {k₀ : Type} [Field k₀] [Algebra k₀ A₁] {σ₀ : k₀ →+* ℂ}
  (D₁ : Set (Sol σ₀ A₁)) (p₁ : Nat.Primes) (b₀ c₁ N₁ : ℕ) (P₁ B₁ t₁ : ℝ)

local notation "base₁" => C.P.Cover B.ring
local notation "ringC" => Pullback.Cover m base₁
local notation "π" => fromCover m base₁
local notation "Towers" ls =>
  (⨂[base₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (ls (Prod.fst t)) (Prod.snd t))
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))

variable {κ : ℝ}


/-- For both banks use all prescribed positions in their own orders.
The chosen coefficient field may contain the coefficients of other letters too. -/
theorem ordered_prices (bounds : R.LetterEstimates paths frames m a₁ p₀ hm D₁ p₁
    b₀ c₁ N₁ P₁ B₁ t₁ κ)
    {F V₁ D₂ : Type} [Field F] {φ : F →+* qbar}
    {v : Emb qbar} {b : ℕ} (U₁ : Rule φ v p₁ b)
    [Fintype D₂] {a₂ : ℕ} {H₂ L₂ : ℝ}
    (w : V₁ → ℕ) (P₂ : Ground.Chart φ V₁ D₂ a₂ H₂ L₂) (y : D₂ → Small φ v U₁.t b)
    {A₂ B₂ : Type} [Fintype A₂] [Fintype B₂] {d : Axes B₂}
    (E₁ : IntermediateField ℚ qbar) (hE : ∀ x, φ x ∈ E₁)
    (eA : A₂ → ℕ+) (e : B₂ → ℕ+) (t : A₂) (r : X₁ → A₂) (n₁ : ℕ) (slot : X₁ → V₁)
    (δ : Y₁ → B₂) (hd : ∀ i, δ i ∈ d.free) (g : qbar →+* qbar)
    (hL : 0 ≤ L₂) (hI : Fintype.card (X₁ ⊕ Y₁) ≤ N₁) (hN : Fintype.card D₂ ≤ N₁)
    (hU : L₂ + U₁.D ≤ P₁) (hn : (n₁ : ℝ) ≤ κ ^ 2)
    (S : A₂ ⊕ B₂ → ℝ) (hS : ∀ j, B₁ * κ ^ t₁ ≤ S j)
    (ls : Λ₀ → ℕ) {N₀ d₀ w₀ : ℕ} {Port Letter : Type}
    (h₀ : 1 ≤ b₀) (win : Fin w₀ → Letter → R.WindowLetter paths frames ls h₀ N₀ d₀ Port)
    (hjet : ∀ i c, ∃ C₁, (win i c).atom.m = C₁ * (win i c).atom.d)
    (hcusp : ∀ i c, (e d.cusp).val = Nat.card (Γ (ls (win i c).atom.i)))
    (hσ : e d.sigma = 1)
    (χ : k →+* qbar) (z' : Localization.Away C.P.d →+* k)
    {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [Nonempty Γ₀] [Nonempty Γ₁]
    (ra : MarkingOrder Γ₀ (fun x : Sol C.P.zeroPoint base₁ => Sol x.toRingHom (Towers ls)))
    (rb : MarkingOrder Γ₁ (fun x : Sol z' base₁ => Sol x.toRingHom (Towers ls)))
    {h : ℕ} (oa : Fin h ≃ Fin ra.marks × Fin w₀) (ob : Fin h ≃ Fin rb.marks × Fin w₀)
    (q' : Γ₁ → ringC →+* qbar) (hb : ∀ i, (q' i).comp π = χ.comp (rb.base i).toRingHom)
    {K₁ : Type} [Field K₁] [NumberField K₁] (ι₁ : K₁ →+* qbar)
    (τ : qbar →+* ℂ)
    (hτ : ∀ i, ∃ z ∈ D₁, (τ.comp (q' i)).comp (algebraMap A₁ ringC) = z.toRingHom) :
    let := Pullback.coordinates (k := k) m base₁ a₁
    let u := (Axes.arc U₁ w c₁ P₂ y E₁ eA e t r n₁ slot δ hE hd).transport g
    let u' := Axes.common E₁ e δ hd
    let ma := orderedSheet (D := Towers ls) (N := base₁) C.P.zeroPoint χ ra
    let mb := orderedSheet (D := Towers ls) (N := base₁) z' χ rb
    ∀ (la : ∀ j, Lift k (Pullback.origin m p₀ χ ((Pullback.fibre m p₀ hm).symm (ra.base j)))
      (some : X₁ ⊕ Y₁ → Option (X₁ ⊕ Y₁)))
      (lb : ∀ j, Lift k (q' j) (freeze (X := X₁) (I := Y₁))),
    (∀ j i c, (win i c).sheet.InField (ma j) h₀ (la (ra.lift j)) π u (Set.range ι₁)) →
    (∀ j i c, (win i c).sheet.InField (mb j) h₀ (lb (rb.lift j)) π u' (Set.range ι₁)) →
    (∀ i c, (win (oa i).2 c).sheet.PricedAt (ma (oa i).1) h₀ (la (ra.lift (oa i).1))
      π u ι₁ (Sum.elim eA e) S τ) ∧
    ∀ i c, (win (ob i).2 c).sheet.PricedAt (mb (ob i).1) h₀ (lb (rb.lift (ob i).1))
      π u' ι₁ e (S ∘ Sum.inr) τ := by
  intro alg u u' ma mb la lb hfa hfb
  have prices (j : Fin ra.marks) (j' : Fin rb.marks) (i : Fin w₀) (c : Letter) :=
    bounds U₁ w P₂ y E₁ hE eA e t r n₁ slot δ hd g hL hI hN hU hn S hS ls (win i c).sheet
      h₀ (hjet i c).choose_spec (hcusp i c) hσ χ (ra.base (ra.lift j)) (q' (rb.lift j'))
      (ma j) (mb j') (orderedSheet_cover C.P.zeroPoint χ ra j)
      ((orderedSheet_cover z' χ rb j').trans (hb (rb.lift j')).symm)
      (la (ra.lift j)) (lb (rb.lift j')) ι₁ (hfa j i c) (hfb j' i c) τ (hτ (rb.lift j'))
  exact ⟨fun i c => (prices (oa i).1 (ob i).1 (oa i).2 c).1,
    fun i c => (prices (oa i).1 (ob i).1 (ob i).2 c).2⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
