import SectionConjecture.LogBound.TraceCharts.ReadInternal
import SectionConjecture.LogBound.TraceCharts.LeftCut

/-!
# The Taylor identity on the common period region

Trmean 190–268, 316–323. Include one cut before fixing the
period coordinates, the marked rows or the observed embedding.
The sampling path itself puts the left argument in the required
étale neighbourhood at zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.Perturbation

open SAV AV Filter Topology Vertical Vertical.Family Trace TraceRows Projection.Geometry
open Counterexample.Coordinates LocalSplitting.Receiver InverseChart
open OAI.NumberTheory.Transcendence

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p} [CharZero k] [Algebra.IsAlgebraic ℚ k]
  (D : Perturbation P) {T : OriginChart (target P)} {σ : Type} {u : σ → T.R}
  (ν : Parameters T.origin u)
  {den : T.R} (B : PairPatch T den (u ∘ ν.index) ν.coord)
  (v : D.W.R →ₐ[k] B.A)
  (hpoint : (target P).map v (chartPoint D.W) = (target P).map B.right (chartPoint T))

open MovingGates LocalSplitting Specialize VolumeComparison Puiseux
open LocalSplitting.Receiver.Pullback
open scoped Classical

variable (H : B.RightData) (e : ν.J ≃ Fin P.a)
  (he : ∀ i, H.args (.inr i) = v (D.params (e i)))
  (E : Type) [CommRing E] [Algebra (Localization.Away den) E]
  [Algebra.Etale (Localization.Away den) E]

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC
local notation "baseR" => Localization.Away den

open OAI.Analysis.Harmonic PriceRows RowLaws SignedSamples InternalSheets
open scoped OAI.Analysis.Harmonic

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

open PeriodBoxes Metric

include he hpoint in
set_option maxHeartbeats 400000 in
/-- A single affine cut suffices at every accepted starting point. -/
theorem read_in_region :
    ∃ U : Cut P.A, ∀ [Algebra P.F ℂ] [Algebra k ℂ]
      (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)
      {ι : Type} [Fintype ι] (V : ι → Cut P.A) (i₀ : ι),
      (V i₀).locus ≤ U.locus →
    ∀ (hg : 0 < P.a) (c₀ : Coordinates P.A (2 * P.a)) (L : ℝ)
      {J : Type} [Fintype J] {d : Axes J} {F : IntermediateField ℚ qbar}
      {κ : ℝ} {hk : 2 ≤ κ} {b j n : ℕ} {q₀ : ℝ} {c : RowLaws.Parameters} {A : Type}
      {m : A → MarkedRows hk b j n q₀ (c.ordinary + c.privateDim)} {K : ℝ}
      (p₀ : CommonAxes m P.a K) (o : p₀.slots.Outer b) (t : UnitAddTorus (Fin P.a)) (i : A)
      (ψ : J ↪ (m i).L) {e₀ : J → ℕ+}, (m i).e ∘ ψ = e₀ →
    ∀ (δ : ν.J → J) (hd : ∀ i, δ i ∈ d.free),
      (∀ j, ψ (δ (e.symm j)) = p₀.axis i j) →
    let z₀ := palette (m i) (p₀.slots.recover b (o, i, t))
    ∀ (y : J → ℂ), (∀ j ∈ d.free, y j = tint (m i).e (m i).S z₀.2 (ψ j)) →
    ∀ (q : ringC →+* qbar) (x : B.A →ₐ[k] ℂ),
      (o.1.1.comp q).comp inc = x.toRingHom → x.comp B.right = T.atZero ℂ →
    ∀ (a : Space P.a), T.point (x.comp B.left) = pointAt hincl (targetCart P) D.q.lie a →
    let path := fun l => a + D.q.κ (p₀.ray o t i l)
    ∀ ρ > 1, Set.MapsTo path (ball 0 ρ)
        (((Cut.divisors D.q V hg).sections c₀).region.domain L) →
      letI := Pullback.coordinates (k := k) B.plus.toRingHom E H.args
      ∀ l : Receiver.Lift k q (freeze (X := ν.J)), ∀ᶠ z : ℂ in 𝓝 0,
        (((readPoint l (Axes.common F e₀ δ hd) z₀.1.1 (z • y)).comp
          (fromCover B.plus.toRingHom E)).comp (algebraMap baseR E)).comp
            (algebraMap T.R baseR) =
              chartValue T (pointAt hincl (targetCart P) D.q.lie (path z)) := by
  obtain ⟨f, U, -, hf, hU⟩ := exists_left_cut T ν
  refine ⟨U, ?_⟩
  intro _ _ hincl ι _ V i₀ hsub hg c₀ L J _ d F κ hk b j n q₀ c A m K p₀ o t i ψ e₀ he₀ δ
    hd hδ z₀ y hy q x hx hr a ha path ρ hρ hs
  have hzero : p₀.ray o t i 0 = 0 := by
    funext j
    exact (congrArg (· * p₀.vector o t i j) (zero_pow ((m i).e (p₀.axis i j)).ne_zero)).trans
      (zero_mul _)
  have hmem := hs (mem_ball_self (zero_lt_one.trans hρ))
  change a + D.q.κ (p₀.ray o t i 0) ∈ _ at hmem
  rw [hzero, D.q.center, add_zero] at hmem
  have hx₀ := hU hincl D.q V i₀ hsub hg c₀ L a hmem (x.comp B.left) ha
  exact read_internal hincl D ν B v hpoint H e he E (F := F) o.1.1
    p₀ o t i ψ he₀ δ hd hδ y hy x hx hr hf hx₀ a ha

end SectionConjecture.LogBound.TraceCharts.Perturbation
