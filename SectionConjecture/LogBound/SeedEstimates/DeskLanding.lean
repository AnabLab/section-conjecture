import SectionConjecture.LogBound.SeedEstimates.WindowAtLanding
import SectionConjecture.LogBound.GeneratingLine.SharedLanding
import SectionConjecture.LogBound.SeedEstimates.CentreWindow

/-!
# Ordered windows for the shared landing on the final spread

Trmark 155–220. At a fixed row and displacement there is only one
mark. The detector index does not appear in its definition.
-/

set_option autoImplicit false
noncomputable section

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

/-- The diagonal return uses the actual continued mark on both sides. -/
def deskLanding {H : Hall} (y : H.Mark) : EmbeddingReturn H :=
  ⟨y, y, RingHom.id ℂ, rfl⟩

set_option maxHeartbeats 400000 in
/-- All ordered detectors read their tuples at the same landing on
the final spread. The home requirement still concerns the chosen branch. -/
theorem windowAtLanding (cost : (u j).fee ≤ M) (ξ : H.Fibre) :
    (plans j).AtLanding (T₀).tuple (σ.comp ξ.toRingHom) (l.b ξ) (l.r ξ)
      (fun x => deskLanding (l.y ξ x)) := by
  refine (plans j).at_landing (T₀).tuple (σ.comp ξ.toRingHom)
    (windowAtCentre plans m j w hs ht hextra cost ξ) (l.b ξ) (l.r ξ)
    (fun x => deskLanding (l.y ξ x)) (l.start ξ) ?_ (l.cont ξ) ?_
  · intro v hv t
    have hcoord := RingHom.congr_fun (frameAtCentre_chart plans m j w hs ht hextra)
      (MvPolynomial.X t)
    exact (congrArg (l.b ξ v) hcoord).trans ((l.coord ξ v hv t).trans
      (congrArg (fun z => (σ.comp ξ.toRingHom) z + v t) hcoord.symm))
  · intro v
    exact (l.reads ξ v).1

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
