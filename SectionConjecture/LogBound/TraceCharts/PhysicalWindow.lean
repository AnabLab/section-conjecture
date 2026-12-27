import SectionConjecture.LogBound.TraceCharts.ReferencePeriod
import SectionConjecture.LogBound.TraceCharts.OrderedWindow

/-!
# Ordered markings restricted to the physical path

Trmark 269–273 and trmean 316–323. Along the chosen ray, use
the base identity for one reference marking to transfer the full
order. The original graph readings and their horizontal discs stay
available for all the moving gates.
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
/-- A single comparison on the base ring suffices for all markings and
all window multiplicities. The common neighbourhood is chosen before
the ordering of the sheets. -/
theorem physical_window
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
      (p₁ t').comp (algebraMap P₁.A ringC)) (η : X ⊕ I₂ → Option Z)
    (x : J₁ → ℂ) (path : ℂ → Space g) (hpath : ∀ᶠ t in 𝓝 0, path t ∈ S) :
    letI := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
    ∀ l : ∀ t, Receiver.Lift k (p₁ t) η, ∀ t₀ : Fin r.marks,
      (∀ᶠ z : ℂ in 𝓝 0,
        (((readPoint (l (r.lift t₀)) u τ (z • x)).comp π).comp (algebraMap R₁ N₁)).comp
          (algebraMap O.R R₁) = chartValue O (pointAt hincl b o.lie (path z))) →
      ∃ (Q : Fin r.marks → (J₁ → ℂ) → Joint →+* ℂ) (W : Set (J₁ → ℂ)) (V₀ : Set ℂ),
        W ∈ 𝓝 0 ∧ V₀ ∈ 𝓝 0 ∧ Set.MapsTo (fun z : ℂ => z • x) V₀ W ∧
        (∀ t, Q t 0 = τ.comp (mark t)) ∧ (∀ t b, ContinuousOn (fun z => Q t z b) W) ∧
        (∀ t z, z ∈ W → (readPoint (l (r.lift t)) u τ z).comp π = xb (Q t z) ∧
          R.discAt paths frames levels vertices H₀ L₀ (B₀ ∘ xb) (Q t z)) ∧
        ∀ {h w : ℕ} (order : Fin h ≃ Fin r.marks × Fin w),
          (∀ i f, ContinuousOn (fun z : ℂ => Q (order i).1 (z • x) f) V₀) ∧
          ∀ z ∈ V₀, ∃ e : Fin h ↪ Sol (ev.ρ hx (path z)) Joint × Fin w,
            ∀ i, (e i).1.toRingHom = Q (order i).1 (z • x) ∧ (e i).2 = (order i).2 := by
  let := coordinates (k := k) P₁.plus.toRingHom N₁ mixed
  intro l t₀ hsum
  obtain ⟨v, q, W, hw, -, -, hm, hq, hd, h⟩ :=
    R.exists_ordered_window_independent paths frames levels vertices ev hx b hincl o P₁ u τ
      b₀ χ r w het hS cuts hg i hT c₀ hdom hE B₀ hb hf h₀ p₁ hp hpair η l
  have hc : Continuous (fun z : ℂ => z • x) := continuous_id.smul continuous_const
  have ht : Tendsto (fun z : ℂ => z • x) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hc.tendsto 0
  obtain ⟨V₀, hV, hsub, hord⟩ := ordered_period_germ (E := N₁) (A₀ := Joint)
    hincl b o.lie ev hx hE v path hpath
    q hw hq h (fun z : ℂ => z • x) hc (zero_smul _ _) t₀
    (fun z => (readPoint (l (r.lift t₀)) u τ (z • x)).comp π)
    ((ht.eventually hw).mono fun z hz => (hd t₀ _ hz).1) hsum
  exact ⟨q, W, V₀, hw, hV, hsub, hm, hq, hd, hord⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
