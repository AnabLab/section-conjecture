import SectionConjecture.LogBound.SeedCategory.OrderedRay
import SectionConjecture.LogBound.SeedCategory.ChartTread

/-!
# The specialized face ray in packet order

Trmark 95–111. One frame and its chart readings serve all directions
and slopes of this leaf. The packet may use its own adapted gauge.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs.Formula

open Matrix
open scoped Classical PowerSeries LaurentSeries
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open HodgeMetric Availability Pivot Transport Period Nonstandard

variable {R P : Type} [CommRing R] [Tangent.Current]
    {n : FI} {H : HodgeEstimate n} {φ : P → R →+* ℂ} {j : P → EmbeddingReturn H.B.D}
    {g : GaugeAt φ H j} (c : Formula g)

local notation "η" => (g.f ∘ H.B.face.X)

/-- Use the same readings of the ordinary formulas at every packet
mark. The witness is independent of the two slopes. -/
structure PacketChart [M : World] [Arith M] [AutWorld M] {l : Ix} [Finite l.E] {Y : EstimateFamily l}
    [Finite (Ax Y)] {S : Scale} {y : Y.Mark} (r : CompatibleFrame Y S y)
    (ψ : R →+* S.K) (e : n.α ≃ l.E) (u : H.ι ≃ Ax Y) where
  gauge : ★(Matrix l.α l.α Y.B.A)
  labels : ★(l.α → ℤ)
  base (k) : ψ (η k) = r.b (u k)
  adapted : ☆(Y.V.Adapts Y.g Y.e)
  chart : ☆(Y.V.Adapts gauge labels)
  weights : (fun a => ((g.e ∘ e.symm) a : ★ℤ)) = asVec ℤ l.E ✧labels
  frame (z : Y.Mark) (a b : n) :
    (c.Qg a b).eval₂ (S.K.subtype.comp ψ) (loc Y z ∘ u) ≠ 0 ∧
    asMat ℂ l.E l.E ✧(chartFrame Y gauge ⬡z) (e a) (e b) *
      (c.Qg a b).eval₂ (S.K.subtype.comp ψ) (loc Y z ∘ u) =
      (c.Pg a b).eval₂ (S.K.subtype.comp ψ) (loc Y z ∘ u)
  conn (i : H.ι) (z : Y.Mark) (a b : n) :
    (c.Qω i a b).eval₂ (S.K.subtype.comp ψ) (loc Y z ∘ u) ≠ 0 ∧
    formAt Y (u i) z (e a) (e b) * (c.Qω i a b).eval₂ (S.K.subtype.comp ψ) (loc Y z ∘ u) =
      (c.Pω i a b).eval₂ (S.K.subtype.comp ψ) (loc Y z ∘ u)

theorem packet_ordered : ∀ᵂ M, ∀ [AutWorld M] {l : Ix} [Finite l.E] {Y : EstimateFamily l}
    [Finite (Ax Y)] {S : Scale} {y : Y.Mark} (r : CompatibleFrame Y S y)
    (ψ : R →+* S.K) (e : n.α ≃ l.E) (u : H.ι ≃ Ax Y), c.PacketChart r ψ e u →
    ∀ (i : H.ι) (s : R), (r.tread (u i) (ψ s)).F = (c.orderedRay e u i s ψ).F := by
  eventually M =>
  intro _ l _ Y _ S y r ψ e u h i s
  refine ‡tread_chart r (u i) ψ (η ∘ u.symm) s h.gauge h.labels (g.e ∘ e.symm)
    (reorder e u c.Pg) (reorder e u c.Qg) (reorder e u (c.Pω i)) (reorder e u (c.Qω i))
    ?_ h.adapted h.chart h.weights ?_ ?_ ?_ ?_
  · intro k
    simpa using h.base (u.symm k)
  · intro z a b
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    simpa only [reorder_eval] using h.frame z a b
  · intro z a b
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    simpa only [reorder_eval] using h.conn i z a b
  · exact fun a b => ⟨reorder_unit e u c.Qg η (fun x y => (c.units i x y).1) a b,
      reorder_unit e u (c.Qω i) η (fun x y => (c.units i x y).2) a b⟩
  · exact reorder_chart_unit e u c.Pg c.Qg η i s (c.unit_frame i s)

end SectionConjecture.LogBound.SeedCategory.GenericArcs.Formula
