import SectionConjecture.LogBound.TraceCharts.PhysicalWindow
import SectionConjecture.LogBound.TraceCharts.RebaseGraph

/-!
# Ordered physical windows at a common period evaluation

Trmark 437–483 and trmean 190–268. Form the marked graph at the
label's own scalar embedding. Transfer the entire graph to the
common evaluation before reading either the discs or the frequency
windows. The original lift and Taylor inputs are unchanged.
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

variable {I₂ : Type} (w : I₂ → P₁.A)
local notation "mixed" => Sum.elim (P₁.left ∘ slot) w

set_option maxHeartbeats 400000 in
/-- Use one period evaluation for the entire slice, with an original
ordered family for each label. The conclusion retains the full order
needed for both physical arrays. -/
theorem rebased_window
    (ev₁ : Evaluation C Λ S) (χ₁ : k →+* ℂ)
    (hχ : χ₁.comp incl = algebraMap F ℂ)
    (hE₁ : letI := χ₁.toAlgebra
           have hi : (algebraMap k ℂ).comp incl = algebraMap F ℂ := hχ
           ∀ v ∈ S, ev₁.u v = chartValue O (pointAt hi b o.lie v))
    (f : R₁ ≃+* R₁) (j : N₁ ≃+* N₁) (e : Joint ≃+* Joint)
    (hj : ∀ r : R₁, j (algebraMap R₁ N₁ r) = algebraMap R₁ N₁ (f r))
    (he : ∀ x : N₁, e (algebraMap N₁ Joint x) = algebraMap N₁ Joint (j x))
    (hρ : ∀ v ∈ S, (ev₁.ρ hx v).comp f.toRingHom = ev.ρ hx v)
    (het : (MvPolynomial.aeval (R := k) mixed).toRingHom.Etale) (hS : IsOpen S)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀) (hg : 0 < g) (i : ι₀)
    (hT : b.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c₀ : Coordinates A₀ (2 * g)) {L₀ : ℝ}
    (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl b o.lie v))
    (good : (N₁ →+* ℂ) → Prop)
    (hb : ∀ χ, overPeriod o cuts hg (periodProjection b C) L₀ χ → good χ)
    (hf : ∀ j, (u.val j).support.Finite)
    (h₀ : (τ.comp χ).comp b₀ = ev₁.ρ hx x₀)
    (p₁ : Γ → ringC →+* qbar)
    (hp : ∀ t, (p₁ t).comp π = χ.comp (r.base t).toRingHom)
    (hpair : ∀ t t', (p₁ t).comp (algebraMap P₁.A ringC) =
      (p₁ t').comp (algebraMap P₁.A ringC)) (η : X ⊕ I₂ → Option Z)
    (x : J₁ → ℂ) (path : ℂ → Space g) (hpath : ∀ᶠ t in 𝓝 0, path t ∈ S) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
    ∀ l : ∀ t, Receiver.Lift k (p₁ t) η, ∀ t₀ : Fin r.marks,
      (∀ᶠ z : ℂ in 𝓝 0,
        (((readPoint (l (r.lift t₀)) u τ (z • x)).comp π).comp
          (algebraMap R₁ N₁)).comp (algebraMap O.R R₁) = ev₁.u (path z)) →
      ∃ (Q : Fin r.marks → (J₁ → ℂ) → Joint →+* ℂ) (W : Set (J₁ → ℂ)) (V₀ : Set ℂ),
        W ∈ 𝓝 0 ∧ V₀ ∈ 𝓝 0 ∧ Set.MapsTo (fun z : ℂ => z • x) V₀ W ∧
        (∀ t, Q t 0 = τ.comp ((mark t).comp e.toRingHom)) ∧
        (∀ t b, ContinuousOn (fun z => Q t z b) W) ∧
        (∀ t z, z ∈ W → (readPoint (l (r.lift t)) u τ z).comp ((π).comp j.toRingHom) = xb (Q t z) ∧
          good (xb (Q t z))) ∧
        ∀ {h w : ℕ} (order : Fin h ≃ Fin r.marks × Fin w),
          (∀ i f, ContinuousOn (fun z : ℂ => Q (order i).1 (z • x) f) V₀) ∧
          ∀ z ∈ V₀, ∃ e : Fin h ↪ Sol (ev.ρ hx (path z)) Joint × Fin w,
            ∀ i, (e i).1.toRingHom = Q (order i).1 (z • x) ∧ (e i).2 = (order i).2 := by
  let := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
  intro l t₀ hsum
  have h₁ :=
    letI := χ₁.toAlgebra
    have hi : (algebraMap k ℂ).comp incl = algebraMap F ℂ := hχ
    exists_ordered_window_independent Joint ev₁ hx b hi o P₁ u τ
      b₀ χ r w het hS cuts hg i hT c₀ hdom hE₁ good hb hf h₀ p₁ hp hpair η l
  obtain ⟨v, q, W, hw, _, _, hm, hq, hd, h⟩ := h₁
  let read := fun t z => (readPoint (l (r.lift t)) u τ z).comp π
  let disc := fun u : Joint →+* ℂ => good (xb u)
  obtain ⟨hcont, hread, V₀, hV, hsub, hord⟩ :=
    rebase_graph (E := N₁) (A₀ := Joint) (m := r.marks) (Y₁ := J₁ → ℂ)
      hincl b o.lie ev hx hE ev₁ f j e hj he hρ disc
      (fun {_} hv φ hφ => hb _ (overPeriod_of_evaluation b C o cuts hg i hincl ev hx hv
        (hE _ hv) c₀ (hdom hv) hT _ (fun r => by
          change φ (algebraMap N₁ Joint _) = _
          rw [← IsScalarTower.algebraMap_apply]
          exact hφ r)))
      v q hw hq (fun y hy => ⟨(h y hy).1, fun {_ _} order => (h y hy).2 order⟩)
      path hpath (fun z : ℂ => z • x) (continuous_id.smul continuous_const)
      (zero_smul _ _) read (fun t z hz => (hd t z hz).1) t₀ hsum
  refine ⟨fun t z => (q t z).comp e.toRingHom, W, V₀, hw, hV, hsub, ?_, hcont, hread, hord⟩
  intro t
  exact congrArg (fun d : Joint →+* ℂ => d.comp e.toRingHom) (hm t)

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

variable {I₂ : Type} (w : I₂ → P₁.A)
local notation "mixed" => Sum.elim (P₁.left ∘ slot) w

set_option maxHeartbeats 400000 in
/-- Use one period evaluation for the entire slice, with an original
ordered family for each label. The conclusion retains the full order
needed for both physical arrays. -/
theorem rebased_window
    (ev₁ : Evaluation C Λ S) (χ₁ : k →+* ℂ)
    (hχ : χ₁.comp incl = algebraMap F ℂ)
    (hE₁ : letI := χ₁.toAlgebra
           have hi : (algebraMap k ℂ).comp incl = algebraMap F ℂ := hχ
           ∀ v ∈ S, ev₁.u v = chartValue O (pointAt hi b o.lie v))
    (f : R₁ ≃+* R₁) (j : N₁ ≃+* N₁) (e : Joint ≃+* Joint)
    (hj : ∀ r : R₁, j (algebraMap R₁ N₁ r) = algebraMap R₁ N₁ (f r))
    (he : ∀ x : N₁, e (algebraMap N₁ Joint x) = algebraMap N₁ Joint (j x))
    (hρ : ∀ v ∈ S, (ev₁.ρ hx v).comp f.toRingHom = ev.ρ hx v)
    (het : (MvPolynomial.aeval (R := k) mixed).toRingHom.Etale) (hS : IsOpen S)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀) (hg : 0 < g) (i : ι₀)
    (hT : b.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c₀ : Coordinates A₀ (2 * g)) {L₀ H₀ : ℝ}
    (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl b o.lie v))
    (B₀ : (N₁ →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ χ, overPeriod o cuts hg (periodProjection b C) L₀ χ → R.coverDisc H₀ L₀ B₀ χ)
    (hf : ∀ j, (u.val j).support.Finite)
    (h₀ : (τ.comp χ).comp b₀ = ev₁.ρ hx x₀)
    (p₁ : Γ → ringC →+* qbar)
    (hp : ∀ t, (p₁ t).comp π = χ.comp (r.base t).toRingHom)
    (hpair : ∀ t t', (p₁ t).comp (algebraMap P₁.A ringC) =
      (p₁ t').comp (algebraMap P₁.A ringC)) (η : X ⊕ I₂ → Option Z)
    (x : J₁ → ℂ) (path : ℂ → Space g) (hpath : ∀ᶠ t in 𝓝 0, path t ∈ S) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
    ∀ l : ∀ t, Receiver.Lift k (p₁ t) η, ∀ t₀ : Fin r.marks,
      (∀ᶠ z : ℂ in 𝓝 0,
        (((readPoint (l (r.lift t₀)) u τ (z • x)).comp π).comp
          (algebraMap R₁ N₁)).comp (algebraMap O.R R₁) = ev₁.u (path z)) →
      ∃ (Q : Fin r.marks → (J₁ → ℂ) → Joint →+* ℂ) (W : Set (J₁ → ℂ)) (V₀ : Set ℂ),
        W ∈ 𝓝 0 ∧ V₀ ∈ 𝓝 0 ∧ Set.MapsTo (fun z : ℂ => z • x) V₀ W ∧
        (∀ t, Q t 0 = τ.comp ((mark t).comp e.toRingHom)) ∧
        (∀ t b, ContinuousOn (fun z => Q t z b) W) ∧
        (∀ t z, z ∈ W → (readPoint (l (r.lift t)) u τ z).comp ((π).comp j.toRingHom) = xb (Q t z) ∧
          R.discAt paths frames levels vertices H₀ L₀ (B₀ ∘ xb) (Q t z)) ∧
        ∀ {h w : ℕ} (order : Fin h ≃ Fin r.marks × Fin w),
          (∀ i f, ContinuousOn (fun z : ℂ => Q (order i).1 (z • x) f) V₀) ∧
          ∀ z ∈ V₀, ∃ e : Fin h ↪ Sol (ev.ρ hx (path z)) Joint × Fin w,
            ∀ i, (e i).1.toRingHom = Q (order i).1 (z • x) ∧ (e i).2 = (order i).2 :=
  let _ : Algebra.Etale R₁ Joint :=
    (R.sheetGraph paths frames levels vertices ev hx 1).etale
  JointRead.rebased_window Joint ev hx b hincl o P₁ u τ b₀ χ r w
    ev₁ χ₁ hχ hE₁ f j e hj he hρ het hS cuts hg i hT c₀ hdom hE
    (R.coverDisc H₀ L₀ B₀) hb hf h₀ p₁ hp hpair η x path hpath

end BlockModel
end SectionConjecture.LogBound.TraceCharts
