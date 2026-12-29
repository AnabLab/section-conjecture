import SectionConjecture.LogBound.TraceCharts.ReadWindow
import SectionConjecture.LogBound.TraceCharts.SharedRead
import SectionConjecture.LogBound.TraceCharts.SheetEmbedding

/-!
# A common period point for all displaced rows

Trmean 217–250. Restrict every row to the same pair before taking
Taylor series. Over the resulting period point the continued rows
remain separated by their joint markings and window indices.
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

open Specialize

section Independent

variable {I₂ : Type} (w : I₂ → P₁.A)
local notation "mixed" => Sum.elim (P₁.left ∘ slot) w

set_option maxHeartbeats 400000 in
/-- Read all rows in the same independently chosen right parameters. -/
theorem exists_row_window_independent
    (het : (MvPolynomial.aeval (R := k) mixed).toRingHom.Etale) (hS : IsOpen S)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀) (hg : 0 < g) (i : ι₀)
    (hT : b.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c₀ : Coordinates A₀ (2 * g)) {L₀ : ℝ}
    (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl b o.lie v))
    (good : (N₁ →+* ℂ) → Prop)
    (hb : ∀ χ, overPeriod o cuts hg (periodProjection b C) L₀ χ → good χ)
    (hf : ∀ j, (u.val j).support.Finite)
    {rows : Type} [Finite rows] (r₀ : rows) (s₁ : rows → Fin nWindows)
    (φ : rows → Joint →+* qbar) (hinj : Function.Injective fun r => (φ r, s₁ r))
    (h₀ : ∀ r x, τ (φ r (algebraMap R₁ Joint x)) = ev.ρ hx x₀ x)
    (p₁ : rows → ringC →+* qbar) (hp : ∀ r, (p₁ r).comp π = xb (φ r))
    (hpair : ∀ r, (p₁ r).comp (algebraMap P₁.A ringC) =
      (p₁ r₀).comp (algebraMap P₁.A ringC)) (η : X ⊕ I₂ → Option Z) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
    ∀ l : ∀ r, Receiver.Lift k (p₁ r) η,
      ∃ (v : (J₁ → ℂ) → Space g) (Q : rows → (J₁ → ℂ) → Joint →+* ℂ)
          (W : Set (J₁ → ℂ)), W ∈ 𝓝 0 ∧ v 0 = x₀ ∧ ContinuousOn v W ∧
        (∀ r, Q r 0 = τ.comp (φ r)) ∧ (∀ r x, ContinuousOn (fun z => Q r z x) W) ∧
        (∀ r z, z ∈ W → (readPoint (l r) u τ z).comp π = xb (Q r z) ∧
          good (xb (Q r z))) ∧
        ∀ z ∈ W, v z ∈ S ∧ ∃ e : rows ↪ Sol (ev.ρ hx (v z)) Joint × Fin nWindows,
          ∀ r, (e r).1.toRingHom = Q r z ∧ (e r).2 = s₁ r := by
  let := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
  intro l
  have := C.P.etale B.ring
  have he : Algebra.Etale (MvPolynomial (X ⊕ I₂) k) ringC :=
    cover_etale P₁.plus.toRingHom N₁ mixed het
  have h (r : rows) := exists_pair_window_independent Joint
    ev hx
    b hincl o P₁ u τ w het hS cuts hg i hT c₀ hdom hE good hb hf (φ r) (h₀ r) (p₁ r) (hp r) η (l r)
  choose v M W hw hv hm hv' hc hall using h
  let Q' := fun r z => M r (v r z)
  have hstart (r) : Q' r 0 = τ.comp (φ r) := by
    change M r (v r 0) = _
    rw [hv, hm]
  have hcont (r x) : ContinuousAt (fun z => Q' r z x) 0 := (hc r x).continuousAt (hw r)
  have ha (r) : ∀ᶠ z in 𝓝 0, ∀ x, Absolute τ z ((l r).read u x) := by
    obtain ⟨D', hD, hd, -, ha⟩ := readPoint_near (l r) u τ hf (z₀ := 0) (fun _ _ => rfl)
    exact Filter.mem_of_superset (hD.mem_nhds hd) fun z hz => ha z hz
  have hw' : ∀ᶠ z in 𝓝 0, ∀ r, z ∈ W r := eventually_all.mpr hw
  have hbase (r) : ∀ᶠ z in 𝓝 0, ∀ x, Q' r z (algebraMap R₁ Joint x) = ev.ρ hx (v r₀ z) x := by
    filter_upwards [hw', ha r, ha r₀] with z hz hr hr₀ x
    rw [← (hall r₀ z (hz r₀)).2.2.2.1 x, IsScalarTower.algebraMap_apply R₁ N₁ Joint]
    change xb (M r (v r z)) (algebraMap R₁ N₁ x) =
      xb (M r₀ (v r₀ z)) (algebraMap R₁ N₁ x)
    rw [← (hall r z (hz r)).2.1, ← (hall r₀ z (hz r₀)).2.1, RingHom.comp_apply,
      RingHom.comp_apply, readPoint_apply (l r) u τ hr, readPoint_apply (l r₀) u τ hr₀]
    exact congrArg (eval τ z) (read_on_period P₁.plus.toRingHom N₁ mixed het (hpair r)
      u (l r) (l r₀) x)
  have hsep := eventually_sheet_embedding (R := R₁) (D := Joint) (y₀ := (0 : J₁ → ℂ))
    τ φ s₁ hinj (fun z => ev.ρ hx (v r₀ z)) Q' hstart hcont hbase
  obtain ⟨W', hW, ho, hz⟩ := mem_nhds_iff.mp (hw'.and hsep)
  have hsub (r) : W' ⊆ W r := fun _ h => (hW h).1 r
  exact ⟨v r₀, Q', W', ho.mem_nhds hz, hv r₀, (hv' r₀).mono (hsub r₀), hstart,
    fun r x => (hc r x).mono (hsub r), fun r z h =>
      ⟨(hall r z (hsub r h)).2.1, (hall r z (hsub r h)).2.2.1⟩,
    fun z h => ⟨(hall r₀ z (hsub r₀ h)).1, (hW h).2⟩⟩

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

open Specialize

section Independent

variable {I₂ : Type} (w : I₂ → P₁.A)
local notation "mixed" => Sum.elim (P₁.left ∘ slot) w

set_option maxHeartbeats 400000 in
/-- Read all rows in the same independently chosen right parameters. -/
theorem exists_row_window_independent
    (het : (MvPolynomial.aeval (R := k) mixed).toRingHom.Etale) (hS : IsOpen S)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀) (hg : 0 < g) (i : ι₀)
    (hT : b.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c₀ : Coordinates A₀ (2 * g)) {L₀ H₀ : ℝ}
    (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl b o.lie v))
    (B₀ : (N₁ →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ χ, overPeriod o cuts hg (periodProjection b C) L₀ χ → R.coverDisc H₀ L₀ B₀ χ)
    (hf : ∀ j, (u.val j).support.Finite)
    {rows : Type} [Finite rows] (r₀ : rows) (s₁ : rows → Fin nWindows)
    (φ : rows → Joint →+* qbar) (hinj : Function.Injective fun r => (φ r, s₁ r))
    (h₀ : ∀ r x, τ (φ r (algebraMap R₁ Joint x)) = ev.ρ hx x₀ x)
    (p₁ : rows → ringC →+* qbar) (hp : ∀ r, (p₁ r).comp π = xb (φ r))
    (hpair : ∀ r, (p₁ r).comp (algebraMap P₁.A ringC) =
      (p₁ r₀).comp (algebraMap P₁.A ringC)) (η : X ⊕ I₂ → Option Z) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
    ∀ l : ∀ r, Receiver.Lift k (p₁ r) η,
      ∃ (v : (J₁ → ℂ) → Space g) (Q : rows → (J₁ → ℂ) → Joint →+* ℂ)
          (W : Set (J₁ → ℂ)), W ∈ 𝓝 0 ∧ v 0 = x₀ ∧ ContinuousOn v W ∧
        (∀ r, Q r 0 = τ.comp (φ r)) ∧ (∀ r x, ContinuousOn (fun z => Q r z x) W) ∧
        (∀ r z, z ∈ W → (readPoint (l r) u τ z).comp π = xb (Q r z) ∧
          R.discAt paths frames levels vertices H₀ L₀ (B₀ ∘ xb) (Q r z)) ∧
        ∀ z ∈ W, v z ∈ S ∧ ∃ e : rows ↪ Sol (ev.ρ hx (v z)) Joint × Fin nWindows,
          ∀ r, (e r).1.toRingHom = Q r z ∧ (e r).2 = s₁ r :=
  let _ : Algebra.Etale R₁ Joint :=
    (R.sheetGraph paths frames levels vertices ev hx nWindows).etale
  JointRead.exists_row_window_independent Joint ev hx nWindows b hincl o P₁ u τ w
    het hS cuts hg i hT c₀ hdom hE
    (R.coverDisc H₀ L₀ B₀) hb hf r₀ s₁ φ hinj h₀ p₁ hp hpair η

end Independent

set_option maxHeartbeats 400000 in
/-- Moving all rows together gives an injection over the period point
of a single reference row, without changing the window index. -/
theorem exists_row_window (hS : IsOpen S)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀) (hg : 0 < g) (i : ι₀)
    (hT : b.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c₀ : Coordinates A₀ (2 * g)) {L₀ H₀ : ℝ}
    (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl b o.lie v))
    (B₀ : (N₁ →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ χ, overPeriod o cuts hg (periodProjection b C) L₀ χ → R.coverDisc H₀ L₀ B₀ χ)
    (hf : ∀ j, (u.val j).support.Finite)
    {rows : Type} [Finite rows] (r₀ : rows) (s₁ : rows → Fin nWindows)
    (φ : rows → Joint →+* qbar) (hinj : Function.Injective fun r => (φ r, s₁ r))
    (h₀ : ∀ r x, τ (φ r (algebraMap R₁ Joint x)) = ev.ρ hx x₀ x)
    (p₁ : rows → ringC →+* qbar) (hp : ∀ r, (p₁ r).comp π = xb (φ r))
    (hpair : ∀ r, (p₁ r).comp (algebraMap P₁.A ringC) =
      (p₁ r₀).comp (algebraMap P₁.A ringC)) (η : X ⊕ I₀ → Option Z) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ args
    ∀ l : ∀ r, Receiver.Lift k (p₁ r) η,
      ∃ (v : (J₁ → ℂ) → Space g) (Q : rows → (J₁ → ℂ) → Joint →+* ℂ)
          (W : Set (J₁ → ℂ)), W ∈ 𝓝 0 ∧ v 0 = x₀ ∧ ContinuousOn v W ∧
        (∀ r, Q r 0 = τ.comp (φ r)) ∧ (∀ r x, ContinuousOn (fun z => Q r z x) W) ∧
        (∀ r z, z ∈ W → (readPoint (l r) u τ z).comp π = xb (Q r z) ∧
          R.discAt paths frames levels vertices H₀ L₀ (B₀ ∘ xb) (Q r z)) ∧
        ∀ z ∈ W, v z ∈ S ∧ ∃ e : rows ↪ Sol (ev.ρ hx (v z)) Joint × Fin nWindows,
          ∀ r, (e r).1.toRingHom = Q r z ∧ (e r).2 = s₁ r :=
  R.exists_row_window_independent paths frames levels vertices ev hx nWindows b hincl o P₁ u τ
    (P₁.right ∘ δ) P₁.etale hS cuts hg i hT c₀ hdom hE B₀ hb hf r₀ s₁ φ hinj h₀ p₁ hp hpair η

end BlockModel
end SectionConjecture.LogBound.TraceCharts
