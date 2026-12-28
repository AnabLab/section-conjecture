import SectionConjecture.LogBound.TraceCharts.ReadSheet
import SectionConjecture.LogBound.TraceCharts.PeriodDiscs
import SectionConjecture.LogBound.LocalSplitting.PairPatch
import SectionConjecture.LogBound.LocalSplitting.CoverGround

/-!
# A sample window over the paired addition chart

Trmean 243–250. Use the polynomial coordinates on the actual
pullback of the translated cover under addition. Restrict the
common discs at the period points of one chosen graph lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open Filter Topology Trace TraceRows
open scoped TensorProduct

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace JointRead

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d

variable (Joint : Type) [CommRing Joint] [Algebra (C.P.Cover B.ring) Joint]
  [Algebra (Localization.Away C.P.d) Joint]
  [IsScalarTower (Localization.Away C.P.d) (C.P.Cover B.ring) Joint]
  [Algebra.Etale (Localization.Away C.P.d) Joint]

local notation "xb" => (fun u => RingHom.comp u (algebraMap N₁ Joint))

variable {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
  (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S)

open AlgebraicGeometry CategoryTheory PeriodBoxes
open MovingGates LocalSplitting VolumeComparison Puiseux
open scoped Classical

variable {F : Type} [Field F] [Algebra F ℂ] [Algebra k ℂ]
  {A₀ : AbVar F} {incl : F →+* k}
  (b : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
  (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ) (o : Origin A₀ g)

open Receiver Pullback
attribute [local instance] PairPatch.ring PairPatch.alg

variable {X I₀ Z J₁ : Type} [Fintype Z] [Fintype J₁]
  {slot : X → O.R} {δ : I₀ → O.R} (P₁ : PairPatch O C.P.d slot δ)
  {d : Axes J₁} {E₁ : IntermediateField ℚ qbar} (u : Axes.Inputs d E₁ Z)
  (τ : qbar →+* ℂ)

local notation "ringC" => Cover P₁.plus.toRingHom N₁
local notation "args" => Sum.elim (P₁.left ∘ slot) (P₁.right ∘ δ)
local notation "π" => fromCover P₁.plus.toRingHom N₁

section Independent

variable {I₂ : Type} (w : I₂ → P₁.A)
local notation "mixed" => Sum.elim (P₁.left ∘ slot) w

/-- The right coordinates may be chosen directly on the pair chart,
independently of its original presentation. The mixed étale map
suffices, since the initial lift is specified by the cover reading. -/
theorem exists_pair_window_independent
    (het : (MvPolynomial.aeval (R := k) mixed).toRingHom.Etale) (hS : IsOpen S)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀) (hg : 0 < g) (i : ι₀)
    (hT : b.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c₀ : Coordinates A₀ (2 * g)) {L₀ : ℝ}
    (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl b o.lie v))
    (good : (N₁ →+* ℂ) → Prop)
    (hb : ∀ χ, overPeriod o cuts hg (periodProjection b C) L₀ χ → good χ)
    (hf : ∀ j, (u.val j).support.Finite) (φ : Joint →+* qbar)
    (h₀ : ∀ r, τ (φ (algebraMap R₁ Joint r)) = ev.ρ hx x₀ r)
    (p₁ : ringC →+* qbar) (hp : p₁.comp π = xb φ) (η : X ⊕ I₂ → Option Z) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
    ∀ l : Receiver.Lift k p₁ η,
      ∃ (v : (J₁ → ℂ) → Space g) (M : Space g → Joint →+* ℂ) (W : Set (J₁ → ℂ)),
        W ∈ 𝓝 0 ∧ v 0 = x₀ ∧ M x₀ = τ.comp φ ∧ ContinuousOn v W ∧
        (∀ x, ContinuousOn (fun z => M (v z) x) W) ∧
        ∀ z ∈ W, v z ∈ S ∧ (readPoint l u τ z).comp π = xb (M (v z)) ∧
          good (xb (M (v z))) ∧
          (∀ r, M (v z) (algebraMap R₁ Joint r) = ev.ρ hx (v z) r) ∧
          ∀ x, AnalyticAt ℂ (fun w => M w x) (v z) := by
  let := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
  intro l
  have := C.P.etale B.ring
  have he : Algebra.Etale (MvPolynomial (X ⊕ I₂) k) ringC :=
    cover_etale P₁.plus.toRingHom N₁ mixed het
  have hin := (principal_value O C.P.d _ (hT
    (transported_mem b (base_over hincl) o cuts hg c₀ (hdom hx) i))).1
  obtain ⟨v, M, W, hw, hv, hm, hv', -, hc, heval⟩ :=
    exists_read_sheetLift Joint ev hx b hincl o l u τ π
      hS hE hin hf (z₀ := 0) (fun _ _ => rfl) (fromCover_ground P₁.plus N₁ mixed) φ hp h₀
  refine ⟨v, M, W, hw, hv, hm, hv', hc, fun z hz => ?_⟩
  obtain ⟨hs, -, he, hρ, ha⟩ := heval z hz
  exact ⟨hs, he, hb _ (overPeriod_of_evaluation b C o cuts hg i hincl ev hx hs
    (hE _ hs) c₀ (hdom hs) hT _ (fun r => by
      change M (v z) (algebraMap N₁ Joint _) = _
      rw [← IsScalarTower.algebraMap_apply]
      exact hρ r)), hρ, ha⟩

end Independent

end JointRead

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ) (vertices : Λ₀ → J)

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d
local notation "Joint" => (⨂[N₁] i, R.sheet (frames i) (levels i) (vertices i))
local notation "xb" => R.coverReading paths frames levels vertices

variable [Fintype Λ₀] [FiniteDimensional K L] {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
  (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S) (nWindows : ℕ)

open AlgebraicGeometry CategoryTheory PeriodBoxes
open MovingGates LocalSplitting VolumeComparison Puiseux
open scoped Classical

variable {F : Type} [Field F] [Algebra F ℂ] [Algebra k ℂ]
  {A₀ : AbVar F} {incl : F →+* k}
  (b : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
  (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ) (o : Origin A₀ g)

open Receiver Pullback
attribute [local instance] PairPatch.ring PairPatch.alg

variable {X I₀ Z J₁ : Type} [Fintype Z] [Fintype J₁]
  {slot : X → O.R} {δ : I₀ → O.R} (P₁ : PairPatch O C.P.d slot δ)
  {d : Axes J₁} {E₁ : IntermediateField ℚ qbar} (u : Axes.Inputs d E₁ Z)
  (τ : qbar →+* ℂ)

local notation "ringC" => Cover P₁.plus.toRingHom N₁
local notation "args" => Sum.elim (P₁.left ∘ slot) (P₁.right ∘ δ)
local notation "π" => fromCover P₁.plus.toRingHom N₁

section Independent

variable {I₂ : Type} (w : I₂ → P₁.A)
local notation "mixed" => Sum.elim (P₁.left ∘ slot) w

include nWindows in
/-- The right coordinates may be chosen directly on the pair chart,
independently of its original presentation. The mixed étale map
suffices, since the initial lift is specified by the cover reading. -/
theorem exists_pair_window_independent
    (het : (MvPolynomial.aeval (R := k) mixed).toRingHom.Etale) (hS : IsOpen S)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀) (hg : 0 < g) (i : ι₀)
    (hT : b.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c₀ : Coordinates A₀ (2 * g)) {L₀ H₀ : ℝ}
    (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl b o.lie v))
    (B₀ : (N₁ →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ χ, overPeriod o cuts hg (periodProjection b C) L₀ χ → R.coverDisc H₀ L₀ B₀ χ)
    (hf : ∀ j, (u.val j).support.Finite) (φ : Joint →+* qbar)
    (h₀ : ∀ r, τ (φ (algebraMap R₁ Joint r)) = ev.ρ hx x₀ r)
    (p₁ : ringC →+* qbar) (hp : p₁.comp π = xb φ) (η : X ⊕ I₂ → Option Z) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
    ∀ l : Receiver.Lift k p₁ η,
      ∃ (v : (J₁ → ℂ) → Space g) (M : Space g → Joint →+* ℂ) (W : Set (J₁ → ℂ)),
        W ∈ 𝓝 0 ∧ v 0 = x₀ ∧ M x₀ = τ.comp φ ∧ ContinuousOn v W ∧
        (∀ x, ContinuousOn (fun z => M (v z) x) W) ∧
        ∀ z ∈ W, v z ∈ S ∧ (readPoint l u τ z).comp π = xb (M (v z)) ∧
          R.discAt paths frames levels vertices H₀ L₀ (B₀ ∘ xb) (M (v z)) ∧
          (∀ r, M (v z) (algebraMap R₁ Joint r) = ev.ρ hx (v z) r) ∧
          ∀ x, AnalyticAt ℂ (fun w => M w x) (v z) :=
  let _ : Algebra.Etale R₁ Joint :=
    (R.sheetGraph paths frames levels vertices ev hx nWindows).etale
  JointRead.exists_pair_window_independent Joint ev hx b hincl o P₁ u τ w
    het hS cuts hg i hT c₀ hdom hE
    (R.coverDisc H₀ L₀ B₀) hb hf φ h₀ p₁ hp η

end Independent

include nWindows in
/-- Fix the whole joint graph once, before the Fourier readings.
The continuous graph points and the discs meet the hypotheses
of the gate evaluation on the same neighbourhood. -/
theorem exists_pair_window (hS : IsOpen S)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀) (hg : 0 < g) (i : ι₀)
    (hT : b.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c₀ : Coordinates A₀ (2 * g)) {L₀ H₀ : ℝ}
    (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl b o.lie v))
    (B₀ : (N₁ →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ χ, overPeriod o cuts hg (periodProjection b C) L₀ χ → R.coverDisc H₀ L₀ B₀ χ)
    (hf : ∀ j, (u.val j).support.Finite) (φ : Joint →+* qbar)
    (h₀ : ∀ r, τ (φ (algebraMap R₁ Joint r)) = ev.ρ hx x₀ r)
    (p₁ : ringC →+* qbar) (hp : p₁.comp π = xb φ) (η : X ⊕ I₀ → Option Z) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ args
    ∀ l : Receiver.Lift k p₁ η,
      ∃ (v : (J₁ → ℂ) → Space g) (M : Space g → Joint →+* ℂ) (W : Set (J₁ → ℂ)),
        W ∈ 𝓝 0 ∧ v 0 = x₀ ∧ M x₀ = τ.comp φ ∧ ContinuousOn v W ∧
        (∀ x, ContinuousOn (fun z => M (v z) x) W) ∧
        ∀ z ∈ W, v z ∈ S ∧ (readPoint l u τ z).comp π = xb (M (v z)) ∧
          R.discAt paths frames levels vertices H₀ L₀ (B₀ ∘ xb) (M (v z)) ∧
          (∀ r, M (v z) (algebraMap R₁ Joint r) = ev.ρ hx (v z) r) ∧
          ∀ x, AnalyticAt ℂ (fun w => M w x) (v z) :=
  R.exists_pair_window_independent paths frames levels vertices ev hx nWindows b hincl o
    P₁ u τ (P₁.right ∘ δ) P₁.etale hS cuts hg i hT c₀ hdom hE B₀ hb hf φ h₀ p₁ hp η

end BlockModel
end SectionConjecture.LogBound.TraceCharts
