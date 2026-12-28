import SectionConjecture.LogBound.TraceCharts.ReadFamily
import SectionConjecture.LogBound.TraceCharts.OrderedSheets

/-!
# Continue the marking before repeating it over the windows

Trmark 269–273, 309–318 and trmean 217–250. For each joint marking
take only one continued point. Every physical order of the markings
and windows then uses the same family on the same neighbourhood.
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

variable {Γ : Type} [Fintype Γ] [Nonempty Γ]
  (b₀ : Localization.Away C.P.d →+* k) (χ : k →+* qbar)
  (r : MarkingOrder Γ (fun x : Sol b₀ (C.P.Cover B.ring) => Sol x.toRingHom
    Joint))

local notation "mark" => orderedSheet (D := Joint) (N := N₁) b₀ χ r

section Independent

variable {I₂ : Type} (w : I₂ → P₁.A)
local notation "mixed" => Sum.elim (P₁.left ∘ slot) w

set_option maxHeartbeats 400000 in
/-- Keep the ordered lifts and their full multiplicities when changing
the right parameters of the paired coordinates. -/
theorem exists_ordered_window_independent
    (het : (MvPolynomial.aeval (R := k) mixed).toRingHom.Etale) (hS : IsOpen S)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀) (hg : 0 < g) (i : ι₀)
    (hT : b.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c₀ : Coordinates A₀ (2 * g)) {L₀ : ℝ}
    (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl b o.lie v))
    (good : (N₁ →+* ℂ) → Prop)
    (hb : ∀ χ, overPeriod o cuts hg (periodProjection b C) L₀ χ → good χ)
    (hf : ∀ j, (u.val j).support.Finite)
    (h₀ : (τ.comp χ).comp b₀ = ev.ρ hx x₀)
    (p₁ : Γ → ringC →+* qbar)
    (hp : ∀ t, (p₁ t).comp π = χ.comp (r.base t).toRingHom)
    (hpair : ∀ t t', (p₁ t).comp (algebraMap P₁.A ringC) =
      (p₁ t').comp (algebraMap P₁.A ringC)) (η : X ⊕ I₂ → Option Z) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
    ∀ l : ∀ t, Receiver.Lift k (p₁ t) η,
      ∃ (v : (J₁ → ℂ) → Space g) (Q : Fin r.marks → (J₁ → ℂ) → Joint →+* ℂ)
          (W : Set (J₁ → ℂ)), W ∈ 𝓝 0 ∧ v 0 = x₀ ∧ ContinuousOn v W ∧
        (∀ t, Q t 0 = τ.comp (mark t)) ∧ (∀ t x, ContinuousOn (fun z => Q t z x) W) ∧
        (∀ t z, z ∈ W → (readPoint (l (r.lift t)) u τ z).comp π = xb (Q t z) ∧
          good (xb (Q t z))) ∧
        ∀ z ∈ W, v z ∈ S ∧ ∀ {h w : ℕ} (order : Fin h ≃ Fin r.marks × Fin w),
          ∃ e : Fin h ↪ Sol (ev.ρ hx (v z)) Joint × Fin w,
            ∀ i, (e i).1.toRingHom = Q (order i).1 z ∧ (e i).2 = (order i).2 := by
  let := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
  intro l
  have hi : Function.Injective (fun t => (mark t, (0 : Fin 1))) := by
    intro t t' h
    have he := congrArg Prod.fst h
    exact orderedSheet_injective (D := Joint) (N := N₁) b₀ χ r he
  have ha (t x) : τ (mark t (algebraMap R₁ Joint x)) = ev.ρ hx x₀ x := by
    rw [orderedSheet_base]
    exact RingHom.congr_fun h₀ x
  have hχ (t) : (p₁ (r.lift t)).comp π = xb (mark t) :=
    (hp _).trans (orderedSheet_cover (D := Joint) (N := N₁) b₀ χ r t).symm
  obtain ⟨v, Q', W, hw, hv, hc, hm, hq, hd, h⟩ :=
    exists_row_window_independent Joint ev hx 1
      b hincl o P₁ u τ w het hS cuts hg i
      hT c₀ hdom hE good hb hf (rows := Fin r.marks) ⟨0, r.marks.pos⟩ (fun _ => 0)
      mark hi ha (p₁ ∘ r.lift)
      hχ (fun _ => hpair _ _) η (fun t => l (r.lift t))
  refine ⟨v, Q', W, hw, hv, hc, hm, hq, hd, fun z hz => ?_⟩
  obtain ⟨hs, a, he⟩ := h z hz
  refine ⟨hs, fun {_ _} order => ⟨repeatSheets a order, fun j => ?_⟩⟩
  exact ⟨(he (order j).1).1, rfl⟩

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

variable {Γ : Type} [Fintype Γ] [Nonempty Γ]
  (b₀ : Localization.Away C.P.d →+* k) (χ : k →+* qbar)
  (r : MarkingOrder Γ (fun x : Sol b₀ (C.P.Cover B.ring) => Sol x.toRingHom
    (⨂[C.P.Cover B.ring] i, R.sheet (frames i) (levels i) (vertices i))))

local notation "mark" => orderedSheet (D := Joint) (N := N₁) b₀ χ r

section Independent

variable {I₂ : Type} (w : I₂ → P₁.A)
local notation "mixed" => Sum.elim (P₁.left ∘ slot) w

set_option maxHeartbeats 400000 in
/-- Keep the ordered lifts and their full multiplicities when changing
the right parameters of the paired coordinates. -/
theorem exists_ordered_window_independent
    (het : (MvPolynomial.aeval (R := k) mixed).toRingHom.Etale) (hS : IsOpen S)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀) (hg : 0 < g) (i : ι₀)
    (hT : b.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c₀ : Coordinates A₀ (2 * g)) {L₀ H₀ : ℝ}
    (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl b o.lie v))
    (B₀ : (N₁ →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ χ, overPeriod o cuts hg (periodProjection b C) L₀ χ → R.coverDisc H₀ L₀ B₀ χ)
    (hf : ∀ j, (u.val j).support.Finite)
    (h₀ : (τ.comp χ).comp b₀ = ev.ρ hx x₀)
    (p₁ : Γ → ringC →+* qbar)
    (hp : ∀ t, (p₁ t).comp π = χ.comp (r.base t).toRingHom)
    (hpair : ∀ t t', (p₁ t).comp (algebraMap P₁.A ringC) =
      (p₁ t').comp (algebraMap P₁.A ringC)) (η : X ⊕ I₂ → Option Z) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
    ∀ l : ∀ t, Receiver.Lift k (p₁ t) η,
      ∃ (v : (J₁ → ℂ) → Space g) (Q : Fin r.marks → (J₁ → ℂ) → Joint →+* ℂ)
          (W : Set (J₁ → ℂ)), W ∈ 𝓝 0 ∧ v 0 = x₀ ∧ ContinuousOn v W ∧
        (∀ t, Q t 0 = τ.comp (mark t)) ∧ (∀ t x, ContinuousOn (fun z => Q t z x) W) ∧
        (∀ t z, z ∈ W → (readPoint (l (r.lift t)) u τ z).comp π = xb (Q t z) ∧
          R.discAt paths frames levels vertices H₀ L₀ (B₀ ∘ xb) (Q t z)) ∧
        ∀ z ∈ W, v z ∈ S ∧ ∀ {h w : ℕ} (order : Fin h ≃ Fin r.marks × Fin w),
          ∃ e : Fin h ↪ Sol (ev.ρ hx (v z)) Joint × Fin w,
            ∀ i, (e i).1.toRingHom = Q (order i).1 z ∧ (e i).2 = (order i).2 :=
  let _ : Algebra.Etale R₁ Joint :=
    (R.sheetGraph paths frames levels vertices ev hx 1).etale
  JointRead.exists_ordered_window_independent Joint ev hx b hincl o P₁ u τ b₀ χ r w
    het hS cuts hg i hT c₀ hdom hE
    (R.coverDisc H₀ L₀ B₀) hb hf h₀ p₁ hp hpair η

end Independent

set_option maxHeartbeats 400000 in
/-- Use the full algebraic order, with a point on the paired chart for
each lift. The initial graph points are prescribed by the markings. -/
theorem exists_ordered_window (hS : IsOpen S)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀) (hg : 0 < g) (i : ι₀)
    (hT : b.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c₀ : Coordinates A₀ (2 * g)) {L₀ H₀ : ℝ}
    (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl b o.lie v))
    (B₀ : (N₁ →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ χ, overPeriod o cuts hg (periodProjection b C) L₀ χ → R.coverDisc H₀ L₀ B₀ χ)
    (hf : ∀ j, (u.val j).support.Finite)
    (h₀ : (τ.comp χ).comp b₀ = ev.ρ hx x₀)
    (p₁ : Γ → ringC →+* qbar)
    (hp : ∀ t, (p₁ t).comp π = χ.comp (r.base t).toRingHom)
    (hpair : ∀ t t', (p₁ t).comp (algebraMap P₁.A ringC) =
      (p₁ t').comp (algebraMap P₁.A ringC)) (η : X ⊕ I₀ → Option Z) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ args
    ∀ l : ∀ t, Receiver.Lift k (p₁ t) η,
      ∃ (v : (J₁ → ℂ) → Space g) (Q : Fin r.marks → (J₁ → ℂ) → Joint →+* ℂ)
          (W : Set (J₁ → ℂ)), W ∈ 𝓝 0 ∧ v 0 = x₀ ∧ ContinuousOn v W ∧
        (∀ t, Q t 0 = τ.comp (mark t)) ∧ (∀ t x, ContinuousOn (fun z => Q t z x) W) ∧
        (∀ t z, z ∈ W → (readPoint (l (r.lift t)) u τ z).comp π = xb (Q t z) ∧
          R.discAt paths frames levels vertices H₀ L₀ (B₀ ∘ xb) (Q t z)) ∧
        ∀ z ∈ W, v z ∈ S ∧ ∀ {h w : ℕ} (order : Fin h ≃ Fin r.marks × Fin w),
          ∃ e : Fin h ↪ Sol (ev.ρ hx (v z)) Joint × Fin w,
            ∀ i, (e i).1.toRingHom = Q (order i).1 z ∧ (e i).2 = (order i).2 :=
  R.exists_ordered_window_independent paths frames levels vertices ev hx b hincl o P₁ u τ b₀ χ r
    (P₁.right ∘ δ) P₁.etale hS cuts hg i hT c₀ hdom hE B₀ hb hf h₀ p₁ hp hpair η

end BlockModel
end SectionConjecture.LogBound.TraceCharts
