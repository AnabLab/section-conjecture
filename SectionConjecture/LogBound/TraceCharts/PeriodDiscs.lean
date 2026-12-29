import SectionConjecture.LogBound.TraceCharts.GrowthCover

/-!
# One choice of moving discs for the period cut

Trmark 189–209 and trmean 243–250. Choose the depth and the disc
on the translated cover before choosing level markings. All the
joint sheet graphs use the restriction of this same disc.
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

open AlgebraicGeometry CategoryTheory PeriodBoxes
open Real (exp)
open scoped Classical

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d
local notation "inc" => RingHom.comp (C.P.fromSpread B.ring) R.M.A.incl

/-- Disc data over the translated cover, independent of the sheet algebra. -/
def coverDisc (H₀ L₀ : ℝ) (b : (N₁ →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (χ : N₁ →+* ℂ) : Prop :=
  b χ 0 = χ.comp R.coverBase ∧
  ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) →
    (∀ f, b χ s (R.M.D.ψ f) = eval₂ (χ.comp inc) s f) ∧
    (∀ t, AnalyticAt ℂ (fun z => b χ z t) s) ∧
    VertexBounds R.M.centre R.M.line.holes H₀ L₀ (b χ s)

variable {F : Type} [Field F] [Algebra F ℂ] {A₀ : AbVar F} {incl : F →+* k}
  (α : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
  {g : ℕ} (o : Origin A₀ g) {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀)
  (hg : 0 < g) (i : ι₀)

local notation "over" => overPeriod o cuts hg (periodProjection α C)

omit [IsAlgClosed k] [IsDomain T] in
/-- One depth for every period coordinate system. The bottom
torsor is used solely to certify separation on the central fibre. -/
theorem exists_period_discs [Finite J] {Γ : Type} [Group Γ] [Finite Γ]
    (F₀ : Torsor R.M.line.B Γ) (hi : incl.IsIntegral)
    (hT : α.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange) :
    ∃ H₀ ≥ (1 : ℝ), ∃ P₀ : ℝ → (R.M.D.R →+* ℂ) → Prop, Growth P₀ ∧
      ∀ L₀ ≥ (0 : ℝ), ∃ b : (N₁ →+* ℂ) → ℂ → R.M.D.R →+* ℂ,
        ∀ χ : N₁ →+* ℂ, over L₀ χ →
          R.coverDisc H₀ L₀ b χ ∧
            ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ L₀ (b χ s) := by
  have := R.M.D.etale
  have hP := growth_periodProjection α C o cuts hg i hi hT
  have clear (j) (t) (ht : t ∈ R.M.line.holes) (hne : t ≠ R.M.centre j) :
      IsUnit ((inc) (R.M.D.ev (R.M.centre j - t))) := by
    change IsUnit (R.coverBase (R.M.centre j - t))
    rw [map_sub]
    exact (R.spread F₀).clearOver j t ht hne
  obtain ⟨H, hH, P, hP, h⟩ := EtaleLift.moving_vertices R.M.D.ev R.M.D.zero
    inc hP R.M.centre R.M.line.holes clear
  refine ⟨H, hH, P, hP, ?_⟩
  intro L hL
  let b (x : N₁ →+* ℂ) := if hx : over L x then (h L hL x hx).choose
    else fun _ : ℂ => x.comp R.coverBase
  refine ⟨b, fun x hx => ?_⟩
  have he : b x = (h L hL x hx).choose := dite_eq_left hx
  obtain ⟨h₀, hs⟩ := (h L hL x hx).choose_spec
  unfold coverDisc
  rw [he]
  exact ⟨⟨h₀, fun s h => ⟨(hs s h).1, (hs s h).2.1, (hs s h).2.2.2⟩⟩,
    fun s h => (hs s h).2.2.1⟩

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ) (vertices : Λ₀ → J)

local notation "Joint" => (⨂[N₁] i, R.sheet (frames i) (levels i) (vertices i))
local notation "xb" => R.coverReading paths frames levels vertices

omit [DecidableEq Λ₀] in
/-- Restrict the common disc to any joint marking above this period point. -/
theorem discAt_period [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
    {Λ : Trace.Basis g} {S : Set (Space g)} (ev : Evaluation C Λ S)
    {x₀ : Space g} (hx : x₀ ∈ S)
    (hT : α.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c₀ : Coordinates A₀ (2 * g)) {L₀ H₀ : ℝ}
    (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl α o.lie v))
    (b : (N₁ →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ χ, over L₀ χ → R.coverDisc H₀ L₀ b χ)
    {v : Space g} (hv : v ∈ S) (φ : Joint →+* ℂ)
    (hφ : ∀ r, φ (algebraMap R₁ Joint r) = ev.ρ hx v r) :
    R.discAt paths frames levels vertices H₀ L₀ (b ∘ xb) φ := by
  exact hb _ (overPeriod_of_evaluation α C o cuts hg i hincl ev hx hv (hE v hv) c₀
    (hdom hv) hT _ (R.coverReading_over paths frames levels vertices φ hφ))

end BlockModel
end SectionConjecture.LogBound.TraceCharts
