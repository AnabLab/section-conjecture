import SectionConjecture.LogBound.SeedCategory.ChartWeights
import SectionConjecture.LogBound.SeedCategory.InternalMark
import SectionConjecture.LogBound.SeedCategory.ReadEntry

/-!
# Constructing the chart of the marked packet

Trmark 95–111. One return fixes the base and constant-field readings.
The frame and connection formulas then apply to every mark.
We use the same chart for both arms of the detector.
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

/-- A common chart of the regauged packet for all slopes, read from
the finite tests at one marked return. -/
theorem packet_chart (hv : BasisEvaluation H.ι H.E) (s t : R) :
    ∀ᵂ M, ∀ [AutWorld M] [Finite (Ix.E ☆n)] {Y : EstimateFamily ☆n}
      [Finite (Ax Y)] {S : Scale} {y : Y.Mark} (r : CompatibleFrame Y S y)
      {cost : ℕ} {v : S.Pick → Y.Step} (_h : Y.Cert S cost y v)
      (p : S.Pick) (m : ★P) (ψ : R →+* S.K) (u : H.ι ≃ Ax Y) (e : n.α ≃ Ix.E ☆n)
      (d : Gauge H) (w : SeedCategory.Labels n), ☆(Y = regauge H d w) →
      ☆(HEq ⬡(v p) (j m)) → (∀ i : H.ι, ☆(HEq ⬡(u i) i)) →
      (∀ a : n, ☆(HEq ⬡(e a) a)) →
      (∀ a ∈ c.tests s t, S.twist p (ψ a) = ☆(φ m a)) →
      Nonempty (c.PacketChart r ψ e u) := by
  have hl := Filter.eventually_all.mpr fun i => location (H := H) i
  have hf := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
    (frame_value g a b).and (c.frame.entry hv g.f a b)
  have ho := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun a =>
    Filter.eventually_all.mpr fun b =>
      (connection_value (H := H) i a b).and ((c.conn i).entry hv g.f a b)
  have hw : ∀ᵂ M, ∀ {Y : EstimateFamily ☆n} (d : Gauge H) (w : SeedCategory.Labels n),
      ☆(Y = regauge H d w) → ∀ z : Y.Mark, ∃ z₀ : ★H.B.D.Mark,
      ☆(HEq z z₀) ∧ ☆(⬡(✧(H.basePt ⬡z₀)) = H.B.face.coord (H.B.D.loc z₀)) := by
    eventually M =>
    intro Y d w hr z
    transfer [hr]
    subst Y
    exact ⟨z, HEq.rfl, rfl⟩
  have ha : ∀ᵂ M, ∀ {l : Ix} {Y : EstimateFamily l} (cost : ℕ),
      ☆(Y.Good ⬡((cost : ★ℕ))) → ☆(Y.V.Adapts Y.g Y.e) := by
    eventually M =>
    intro l Y cost h
    transfer [h]
    exact h.adapts
  refine (((hl.and hf).and (ho.and hw)).and
    ((ha.and (chart_weights g)).and (c.return_chart s t))).mono ?_
  intro M hs _ _ _ Y _ S y r cost v cert p m ψ u e d w hr hstep hu he ht
  obtain ⟨⟨⟨hl',hf'⟩,ho',hw'⟩,⟨ha',hweights⟩,hread⟩ := hs
  obtain ⟨hb,hx⟩ := hread r cert p m ψ u d w hr hstep hu ht
  obtain ⟨g₀,v₀,hg,had,hwgt⟩ := hweights d w e hr he
  have coords (z : Y.Mark) (z₀ : ★H.B.D.Mark) (hz : ☆(HEq z z₀)) :
      loc Y z ∘ u = fun i => ☆(⬡(✧(H.basePt ⬡z₀)) i) :=
    funext fun i => hl' i d w z z₀ (u i) hr hz (hu i)
  refine ⟨g₀,v₀,hx,ha' (Y := Y) cost cert.good,had,hwgt,?_,?_⟩
  · intro z a b
    obtain ⟨z₀,hz,hp⟩ := hw' d w hr z
    obtain ⟨read,entry⟩ := hf' a b
    have fr := read d w z z₀ g₀ (e a) (e b) hr hz hg (he a) (he b)
    unfold FramePack at fr
    rw [coords z z₀ hz, fr]
    exact entry (S.K.subtype.comp ψ) z₀ _ hb hp
  · intro i z a b
    obtain ⟨z₀,hz,hp⟩ := hw' d w hr z
    obtain ⟨read,entry⟩ := ho' i a b
    rw [coords z z₀ hz, read d w z z₀ (u i) (e a) (e b) hr hz (hu i) (he a) (he b)]
    exact entry (S.K.subtype.comp ψ) z₀ _ hb hp

/-- The change of basis for Laurent flags needed here, specialized to one
indexing of the given rows. -/
def Reindex {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (K : Type) [Field K] [CharZero K] (e : I ≃ J) : Prop :=
  ∀ (W : FormalTransport K I) (V : FormalTransport K J),
    (∀ a b, V.ω (e a) (e b) = W.ω a b) →
    (∀ a b, V.G (e a) (e b) = W.G a b) →
    (∀ a, V.e (e a) = W.e a) →
    V.F = W.F.map (MatrixApprox.basisMap K⸨X⸩ e)

/-- At every axis and slope, the certified input and its specialized
Laurent flag use the same coordinate equivalence. Apply this to the
active slope and to zero without changing any of the chart data. -/
theorem packet_flags : ∀ᵂ M, ∀ [AutWorld M] {l : Ix} [Finite l.E] {Y : EstimateFamily l}
    [Finite (Ax Y)] {S : Scale} {y : Y.Mark} (r : CompatibleFrame Y S y)
    {cost : ℕ} {v : S.Pick → Y.Step}, Y.Cert S cost y v →
    ∀ (ψ : R →+* S.K) (e : n.α ≃ l.E) (u : H.ι ≃ Ax Y), c.PacketChart r ψ e u →
      Reindex S.K e → ∀ (i : H.ι) (s : R),
        Y.ArcInput S v (ray Y (u i) (ψ s)) (r.tread (u i) (ψ s)) ∧
        (r.tread (u i) (ψ s)).F =
          (faceArc c.frame (c.conn i) g.f i s g.e S.K ψ).F.map
            (MatrixApprox.basisMap S.K⸨X⸩ e) := by
  eventually M =>
  intro _ l _ Y _ S y r cost v cert ψ e u h index i s
  refine ⟨‡CompatibleFrame.cue r (u i) (ψ s) cert, ?_⟩
  rw [‡c.packet_ordered r ψ e u h i s]
  obtain ⟨hω,hG,he⟩ := c.orderedRay_eq e u i s ψ
  exact index _ _ hω hG he

end SectionConjecture.LogBound.SeedCategory.GenericArcs.Formula
