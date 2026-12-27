import SectionConjecture.LogBound.TraceCharts.FrameEstimates
import SectionConjecture.LogBound.TraceCharts.LetterPrice
import SectionConjecture.LogBound.TraceCharts.PairPrice
import SectionConjecture.LogBound.LocalSplitting.ReceiverArguments

/-!
# Pricing the two ordered readings of a physical letter

Trperiod 982–1013, trmark 265–282 and 465–483. Both readings use the same
moving atom and level. The cutoff precedes the marks, the substitution
at the origin and the lift over the working compact set. All the heights
on the arc are measured after changing the coefficients of the tape.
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
local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" ls => (fun t : Λ₀ × J => ls (Prod.fst t))
local notation "Towers" ls =>
  (⨂[base₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (ls (Prod.fst t)) (Prod.snd t))
local notation "xb" ls => R.coverReading allPaths allFrames (allLevels ls) Prod.snd
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))

/-- The same lower power works for both lists, before choosing the
embedding. The common chart has the time and error arguments frozen. -/
def LetterEstimates (κ : ℝ) : Prop :=
  let := Pullback.coordinates (k := k) m base₁ a₁
  ∀ {F V₁ D₂ : Type} [Field F] {φ : F →+* qbar}
    {v : Emb qbar} {b : ℕ} (U₁ : Rule φ v p₁ b)
    [Fintype D₂] {a₂ : ℕ} {H₂ L₂ : ℝ}
    (w : V₁ → ℕ) (P₂ : Ground.Chart φ V₁ D₂ a₂ H₂ L₂) (y : D₂ → Small φ v U₁.t b)
    {A₂ B₂ : Type} [Fintype A₂] [Fintype B₂] {d : Axes B₂}
    (E₁ : IntermediateField ℚ qbar) (hE : ∀ x, φ x ∈ E₁)
    (eA : A₂ → ℕ+) (e : B₂ → ℕ+) (t : A₂) (r : X₁ → A₂) (n₁ : ℕ) (slot : X₁ → V₁)
    (δ : Y₁ → B₂) (hd : ∀ i, δ i ∈ d.free) (g : qbar →+* qbar),
    0 ≤ L₂ → Fintype.card (X₁ ⊕ Y₁) ≤ N₁ → Fintype.card D₂ ≤ N₁ →
    L₂ + U₁.D ≤ P₁ → (n₁ : ℝ) ≤ κ ^ 2 →
    let u := (Axes.arc U₁ w c₁ P₂ y E₁ eA e t r n₁ slot δ hE hd).transport g
    let u' := Axes.common E₁ e δ hd
    ∀ (S : A₂ ⊕ B₂ → ℝ), (∀ j, B₁ * κ ^ t₁ ≤ S j) →
    ∀ (ls : Λ₀ → ℕ) {N₀ d₀ : ℕ} {Port : Type}
      (x : R.SheetLeaf paths frames ls b₀ N₀ d₀ Port) (h₀ : 1 ≤ b₀) {C₁ : ℕ},
      x.moving.m = C₁ * x.moving.d →
      (e d.cusp).val = Nat.card (Γ (ls x.moving.i)) → e d.sigma = 1 →
    ∀ (χ : k →+* qbar) (z₀ : Sol C.P.zeroPoint base₁) (q' : ringC →+* qbar)
      (va vb : (Towers ls) →+* qbar), (xb ls) va = χ.comp z₀.toRingHom →
      (xb ls) vb = q'.comp π →
    let q := Pullback.origin m p₀ χ ((Pullback.fibre m p₀ hm).symm z₀)
    ∀ (l : Lift k q (some : X₁ ⊕ Y₁ → Option (X₁ ⊕ Y₁)))
      (l' : Lift k q' (freeze (X := X₁) (I := Y₁))) {K₁ : Type} [Field K₁] [NumberField K₁]
      (ι₁ : K₁ →+* qbar),
      x.InField va h₀ l π u (Set.range ι₁) → x.InField vb h₀ l' π u' (Set.range ι₁) →
    ∀ τ : qbar →+* ℂ, (∃ z ∈ D₁, (τ.comp q').comp (algebraMap A₁ ringC) = z.toRingHom) →
      x.PricedAt va h₀ l π u ι₁ (Sum.elim eA e) S τ ∧
      x.PricedAt vb h₀ l' π u' ι₁ e (S ∘ Sum.inr) τ

variable {D₁ p₁ b₀ c₁ P₁ B₁ t₁}

set_option maxHeartbeats 400000 in
/-- Once the bottom frames have been bounded, all letters use a single
height cutoff. Both gate budgets and their inverse bounds come from the
two actual substitutions at the same complex embedding. -/
theorem letter_estimates (he : (MvPolynomial.aeval (R := k) a₁).toRingHom.Etale)
    {D₀ K₀ : ℝ} {c₀ : ℕ}
    (bounds : R.FrameEstimates paths frames m a₁ he p₀ hm (freeze (X := X₁) (I := Y₁))
      b₀ D₁ p₁ D₀ K₀ c₀)
    (hc : c₀ ≤ c₁) (hD : 0 ≤ D₀) (hK : 0 ≤ K₀) (hP : 0 ≤ P₁)
    (hb : 0 < B₁) (ht : 0 < t₁) :
    ∀ᶠ κ : ℝ in atTop, R.LetterEstimates paths frames m a₁ p₀ hm D₁ p₁ b₀ c₁ N₁ P₁ B₁ t₁ κ := by
  let := Pullback.coordinates (k := k) m base₁ a₁
  have := C.P.etale B.ring
  have := cover_etale m base₁ a₁ he
  filter_upwards [Axes.eventual_pair_price p₁ c₁ N₁ hK hP hD hb ht] with κ hκ
  intro F V₁ D₂ _ φ v b U₁ _ a₂ H₂ L₂ w P₂ y A₂ B₂ _ _ d E₁ hE eA e t r n₁ slot δ hd g
    hL hI hN hU hn u u' S hS ls N₀ d₀ Port x h₀ C₁ hjet hcusp hσ χ z₀ q' va vb ha hb' q
    l l' K₁ _ _ ι₁ haF hbF τ hτ
  let i := x.moving.i
  let W := R.M.D.coords R.M.line R.M.cusp ((frames i).level b₀)
  let qa := ((xb ls) va).comp R.coverBase
  let qb := ((xb ls) vb).comp R.coverBase
  let M := R.marked (frames i) h₀ x.moving.hi qa
  let M' := R.marked (frames i) h₀ x.moving.hi qb
  obtain ⟨wa, wb, hla, hlb, hwa, hwb, hfa, hfb⟩ :=
    bounds i h₀ x.moving.hi c₁ hc χ z₀ q' _ _ ha hb' τ hτ
  let ι₂ := (π).comp R.coverBase
  obtain ⟨hfit, hfit', hs, hs'⟩ :=
    hκ U₁ w P₂ y E₁ hE eA e t r n₁ slot δ hd g
      (l.increments W ι₂) (l'.increments W ι₂)
      (l.feasible W ι₂) (l'.feasible W ι₂) M M' wa wb (fun _ => ∅) (fun _ => ∅)
      τ hL (Subtype.ext hcusp) (Subtype.ext hcusp) hσ
      (by simp) (by simp) (by simp) (by simp) (hfa l).2 hI hN hU hn
      (hfa l).1 (hfb l') hwa hwb
  exact ⟨x.formal_price va h₀ l π u hla hfit hjet ι₁ haF.1 haF.2 τ S
      (fun j => hs.trans_le (hS j)),
    x.formal_price vb h₀ l' π u' hlb hfit' hjet ι₁ hbF.1 hbF.2 τ (S ∘ Sum.inr)
      (fun j => hs'.trans_le (hS (.inr j)))⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
