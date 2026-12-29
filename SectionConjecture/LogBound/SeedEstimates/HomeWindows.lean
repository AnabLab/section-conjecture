import SectionConjecture.LogBound.SeedEstimates.DeskLanding
import SectionConjecture.LogBound.SeedEstimates.OnWindow

/-!
# One window at every prescribed landing

Take the finite intersection before selecting either endpoint of a passive
motion. The landing set of the desk is compact. Enlarge every
detector window to it before fixing one threshold for the sampling depths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix FlagGeneration.CurveDetection HodgeBounds HodgeBounds.FourierGates
open RootedSweep GeneratingLine MarkedCharts.HallFrames Polynomial
open SectionConjecture.LogBound.LegendreBlock
open scoped Classical

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}
    {a : q.Emission} {u : Assembly q a}
    {k L R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing L] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* L} {p : L[X] →+* R}
    {e : R →+* L} {z₀ : L →+* ℂ}
    {σ : k →+* ℂ} {hz : ∀ i : k, z₀ (f (MvPolynomial.C i)) = σ i}
    {h : E.1.A →+* L} {M₀ : ℕ}
    (plan : TowerPlan (p := p) (e := e) u σ hz h (M₀ + 1))

local notation "O₀" => GradePresentation.O (u.atArcs q.template)
local notation "V₀" => GradePresentation.V (u.atArcs q.template)

open Metric ArchSlice.Wire.Letters

local notation "base₀" => fun j => h ∘ plan.eqs.base j
local notation "slope₀" => fun j => h ∘ plan.eqs.slope j

/-- Work on the chart of the final desk itself. Each of the three
analytic radii covers the common positive radius. -/
def TowerPlan.WindowOn {J : Type} {w : J → L} {s₀ : Set L} {t₀ : Set R}
    (D : OrderedTuple (p := p) (q := e) (O₀) σ hz w (tupleBase (O₀) p (base₀) (slope₀))
      (tupleCoeffs (O₀) (base₀) (slope₀) ∪ s₀) t₀ plan.formula)
    (pt : D.base.B →+* ℂ) (b : (Fin g → ℂ) → D.base.B →+* ℂ) (η ρ T : ℝ)
    (p₀ : ↥(closedBall (0 : Fin g → ℂ) η) → EmbeddingReturn E.1) : Prop :=
    letI : Algebra D.M.A.R[X] D.hall.A := D.M.D.param
    ∃ (Z : Set (TupleIndex (O₀) → ℂ)) (χ : (Fin g → ℂ) → D.M.A.R →+* ℂ) (δ r : ℝ),
      ρ ≤ η ∧ ρ ≤ δ ∧ ρ ≤ r ∧ χ 0 = pt.comp D.M.A.incl ∧
      (∀ a : D.M.A.R, ContinuousOn (fun v => χ v a) (closedBall 0 ρ)) ∧
      (∀ v ∈ closedBall 0 ρ,
        (∀ j, χ v (D.M.A.chart (MvPolynomial.X j)) =
          pt (D.base.base (f (MvPolynomial.X j))) + v j) ∧
        ((χ v).comp D.M.D.ev).comp (algebraMap D.hall.E D.hall.A) = algebraMap D.hall.E ℂ ∧
        Nonempty (CuspLine.DiskLift (J := D.hall) D.M.D.ev D.M.line D.u (χ v) Z δ)) ∧
      ∀ v ∈ closedBall 0 ρ, ∀ hv : v ∈ closedBall 0 η,
      χ v = (b v).comp D.M.A.incl ∧
      ∀ (ℓ : PrescribedBranch ℂ), T < ℓ.S true → T ≤ ℓ.S false →
        let p₁ := p₀ ⟨v, hv⟩
        let y := a.direct ℓ (atLanding p₁)
        (u.atArcs (q.arcsAt ℓ p₁)).Home ℓ y y ∧
        let α := plan.eqs.arcs ℓ p₁
        ReadsTuple (J := D.hall) (R := D.M.A.R) (withArcs (O₀) α) D.u (χ v) ∧
        Nonempty (TupleDisk (O := withArcs (O₀) α) (J := D.hall)
          D.u D.legs.arm D.zero D.M.D.ev Z r δ ℓ.d) ∧
        (∀ z, y z = placed 1 (y z)) ∧ (∀ z, (y z).B.L < M₀ + 1) ∧
        ∀ b θ, ∃ s τ, Source.AtAngles ℓ b θ s τ ∧
          (onArcs (V₀) α).Hit (RingHom.id ℂ) s τ (y (DiagramBounds.pair b θ))


open Filter Topology

set_option maxHeartbeats 400000 in
/-- Restrict all lifts before choosing a branch or direct grades. -/
theorem TowerPlan.eventually_windowOn {J : Type} {w : J → L} {s₀ : Set L} {t₀ : Set R}
    (D : OrderedTuple (p := p) (q := e) (O₀) σ hz w (tupleBase (O₀) p (base₀) (slope₀))
      (tupleCoeffs (O₀) (base₀) (slope₀) ∪ s₀) t₀ plan.formula)
    (pt : D.base.B →+* ℂ) (b : (Fin g → ℂ) → D.base.B →+* ℂ) (η : ℝ)
    (p₀ : ↥(closedBall (0 : Fin g → ℂ) η) → EmbeddingReturn E.1)
    (T : ℝ)
    (home : ∀ (v : ↥(closedBall (0 : Fin g → ℂ) η)) (ℓ : PrescribedBranch ℂ),
      T < ℓ.S true → T ≤ ℓ.S false →
      let y := a.direct ℓ (atLanding (p₀ v))
      (u.atArcs (q.arcsAt ℓ (p₀ v))).Home ℓ y y)
    (hη : 0 < η) (win : plan.AtLanding D pt b η p₀) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), plan.WindowOn D pt b η ρ T p₀ := by
  let : Algebra D.M.A.R[X] D.hall.A := D.M.D.param
  unfold TowerPlan.AtLanding at win
  have atZ := win.choose_spec
  have atχ := atZ.choose_spec
  have atε := atχ.choose_spec
  have atδ := atε.choose_spec
  have atR := atδ.choose_spec
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds atR.1),
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hη),
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds atR.2.1),
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds atR.2.2.1)] with ρ e m d c
  have restrict := closedBall_subset_closedBall (x := (0 : Fin g → ℂ)) e
  unfold TowerPlan.WindowOn
  refine ⟨win.choose, atZ.choose, atε.choose, atδ.choose, m, d, c, atR.2.2.2.1,
    fun t => (atR.2.2.2.2.1 t).mono restrict,
    fun v hv => atR.2.2.2.2.2.1 v (restrict hv), ?_⟩
  intro v hv hv'
  have mark := atR.2.2.2.2.2.2 v (restrict hv) hv'
  refine ⟨mark.1, ?_⟩
  intro ℓ hs ht
  have live := home ⟨v, hv'⟩ ℓ hs ht
  exact ⟨live, mark.2 ℓ live⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests

open SAV Vertical AV TorusCharts
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix FlagGeneration.CurveDetection HodgeBounds HodgeBounds.FourierGates
open RootedSweep GeneratingLine MarkedCharts.HallFrames Polynomial
open SectionConjecture.LogBound.LegendreBlock
open scoped Classical


universe z v

variable {K₀ : IntermediateField ℚ ℂ} {P : Desk K₀ → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {J : Type} {s : J → Input E.1.A (EmbeddingReturn E.1)}
    {q : ∀ j, Requests.{z,v} B E (s j)} {a : ∀ j, (q j).Emission}
    (u : ∀ j, Assembly (q j) (a j))
    {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g n n₀ : ℕ} {V : Universal G g} {U : ScalarOpen V.family}
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra K ℂ]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] {L₀ : IntermediateField K Ω}
    (B₀ : Centre U n₀ K L₀) (τ : Ω →+* ℂ)
    {R : Type} [CommRing R] {p : B₀.ring[X] →+* R} {e : R →+* B₀.ring}
    (σ : k →+* ℂ)
    (hz : ∀ i : k, (τ.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C i)) = σ i)
    (h : E.1.A →+* B₀.ring) {M : ℕ}

open ArchSlice.Wire.ReferenceFeet

variable {u B₀ τ σ hz h} {L : IntermediateField K ℂ} {H : Centre U n K L}
    (plans : ∀ j, TowerPlan (p := p) (e := e) (u j) σ hz h (M + 1))
    (m : TupleOrigin.Comparisons B₀ τ (fun j => (plans j).origin) H)
    (j : J) {I : Type} [Finite I] (w : I → B₀.ring)
    {s₀ : Set B₀.ring} (hs : s₀.Finite) {t : Set R} (ht : t.Finite)
    {extra : Set H.ring} (hextra : extra.Finite)

local notation "T₀" => atCentre plans m j w hs ht hextra

variable {y₀ : H.Fibre → E.1.Mark} {reg : E.1.A}
    (l : SharedLanding H σ E.1 (m.incl.comp h) y₀ reg)


open Filter Topology

/-- Use one bound for the compact landing set before any choice of lift. -/
theorem all_homes (u : ∀ j, Assembly (q j) (a j)) [Finite J] (W : Set E.1.Mark) (hW : IsCompact W) :
    ∃ T : ℝ, ∀ (j : J) (p₁ : EmbeddingReturn E.1), p₁.y ∈ W →
      ∀ ℓ : PrescribedBranch ℂ, T < ℓ.S true → T ≤ ℓ.S false →
      let y := (a j).direct ℓ (atLanding p₁)
      ((u j).atArcs ((q j).arcsAt ℓ p₁)).Home ℓ y y := by
  choose t ready using fun j => (u j).on_window W hW
  obtain ⟨T, bound⟩ := (Set.finite_range t).bddAbove
  refine ⟨T, ?_⟩
  intro j p₁ hp ℓ h₁ h₂
  have hj : t j ≤ T := bound ⟨j, rfl⟩
  exact ready j ℓ (hj.trans_lt h₁) (hj.trans h₂) p₁ hp

set_option maxHeartbeats 400000 in
/-- One window works for every occupied row and every detector,
including the rows that are later discarded by a test. -/
theorem common_windows [Finite J] [Finite H.Fibre] (cost : ∀ j, (u j).fee ≤ M) :
    ∃ T ρ : ℝ, 0 < ρ ∧ ∀ (j : J) (ξ : H.Fibre),
      (plans j).WindowOn (atCentre plans m j w hs ht hextra).tuple
        (σ.comp ξ.toRingHom) (l.b ξ) (l.r ξ) ρ T (fun x => deskLanding (l.y ξ x)) := by
  have home := all_homes u l.W l.compact
  let T := home.choose
  refine ⟨T, ?_⟩
  apply Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ))
  refine Filter.Eventually.and self_mem_nhdsWithin (Filter.eventually_all.2 fun j =>
    Filter.eventually_all.2 fun ξ => ?_)
  refine (plans j).eventually_windowOn _ _ _ _ _ T ?_ (l.pos ξ)
    (windowAtLanding plans m j w hs ht hextra l (cost j) ξ)
  intro v
  exact home.choose_spec j (deskLanding (l.y ξ v)) (l.reads ξ v).2

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
