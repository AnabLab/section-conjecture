import SectionConjecture.LogBound.JointPlan.Centres.RecenterSeries
import SectionConjecture.LogBound.TorusExpansion.SampleEndpoint
import SectionConjecture.LogBound.TorusExpansion.SampleReceiverEndpoint

/-!
# A single marked sample for the ideal end of the arc polygon

At the powered time of the physical mark choose the full graph sample
before choosing a receiver. Its recentered logarithm and both sets of
displacements then apply to every controlled lift at that mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.RankCircuits.EC MvPowerSeries OAI.NumberTheory.Transcendence

attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]} {K : IntermediateField ℚ k}
  [Finite σ] [Finite ρ] [Finite τ] {R : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {S : ArcSource l u}
  {A : OnTower Q.ground hv hw z S.b (S.a ^ 2)}

open ComplexGraph

local notation "R₀" => Localization.Away V.den

open Arith VolumeComparison Puiseux Projection.Geometry Vertical.Family
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver TraceCharts
open scoped Classical
open LocalSplitting.Receiver.Pullback

attribute [local instance] PairPatch.ring PairPatch.alg

variable (Dp : Perturbation P)
    (patch : PairPatch l.T V.den (u ∘ S.b.index) S.b.coord)
    (π : Dp.W.R →ₐ[k] patch.A) (H : patch.RightData)
    (pe : S.b.J ≃ Fin P.a)
    (E : Type) [CommRing E] [Algebra (Localization.Away V.den) E]

local notation "R₁" => Cover patch.plus.toRingHom E
local notation "inc" => algebraMap patch.A R₁
local notation "incl" => fromCover patch.plus.toRingHom E

variable {h : ℕ} {tor : Fin h ↪ τ} {lie : Fin h ↪ ρ ⊕ Fin P.a}
    {log : Fin h → MvPowerSeries (Fin h) k}

set_option maxHeartbeats 400000 in
/-- Use the last evaluation of receiver_polygon_lift on the projected
base point. The chart control may include additional neighbourhood tests. -/
theorem ArcSource.LogOn.eventual_arc_polygon_target (hlog : S.LogOn V z tor lie log)
    (hA : S.Matches A) (gen : Algebra.adjoin k (Set.range u) = ⊤) (U₀ : V.Presentation u)
    (atOrigin : patch.atOrigin.comp π = Dp.W.origin)
    (hπ : (target P).map π (chartPoint Dp.W) = (target P).map patch.right (chartPoint l.T))
    (args : ∀ i, H.args (.inr i) = π (Dp.params (pe i))) (c : ℕ) (M : ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hconv : ∀ (ψ : k →+* ℂ) j, (World.inf (RingEquiv.refl ℂ)).Converges (fun _ => ε)
      (MvPowerSeries.map ψ (log j)))
    (band : Scales.Band) {charge : ℝ} (hc : 0 < charge) :
    ∀ᶠ κ : ℝ in atTop, ∀ {a s : ℝ}, band.admits a s →
      ∀ {J : Type} (e : J → ℕ+) (weight : J → ℝ) (ξ : J → Circle) (time : J),
      charge * κ ^ a ≤ weight time →
      ∀ {v : l.Multiple} {d : LocalData W z I v} (Y : Interpolation A c d)
        (ψ : k →+* ℂ) (n : ℕ),
      let t : Unit → ℂ := fun _ => tint e weight ξ time ^ (e time : ℕ)
      let α := ψ.comp Q.ground.F.val.toRingHom
      let slots := Reserved.select tor (lie.trans (Function.Embedding.inr (α := σ)))
      let δ := displacement α (Y.arc n)
      α Q.rule.t ≠ 0 ∧ ∃ b : Reserved.Sample slots,
        b.time = t () ∧ ‖b.time‖ < complexRadius Q A c ∧
        (∀ i, b.point i = (World.inf (RingEquiv.refl ℂ)).sum (PowerSeries.map α (Y.arc n i)) t) ∧
        b.delta = shift δ t ∧
        b.log = shiftedLog δ slots (fun j => MvPowerSeries.map ψ (log j)) t ∧
        (∀ j, b.point (slots (.inl j)) = ψ (V.atOrigin (tor j)) + value δ t (slots (.inl j))) ∧
        (∀ j, b.point (slots (.inr j)) - 1 = value δ t (slots (.inr j))) ∧
        ∀ (ι : qbar →+* ℂ) (q : R₁ →+* qbar),
          (ι.comp q).comp inc = ψ.comp patch.atOrigin.toRingHom →
          letI := coordinates (k := k) patch.plus.toRingHom E H.args
          let slot : S.b.J → Slots σ ρ P.a ⊕ τ := fun i => .inl (.inl (S.b.index i))
          let y := Sum.elim (value δ t ∘ slot) (0 : S.b.J → ℂ)
          ∀ (f : Receiver.Lift k q (some : S.b.J ⊕ S.b.J → Option (S.b.J ⊕ S.b.J)))
            {T₀ : Type} {entry : T₀ → R₁} (D : Receiver.Control f.map entry),
            D.slope (Emb.ofCompleted none ι) ≤ M →
          ∀ β : R₀ →+* ℂ, (∀ x, β x = Puiseux.eval ι y (f.series (incl (algebraMap R₀ E x)))) →
            ∀ j, β (V.coord j).val = b.point (.inr j) := by
  obtain ⟨r, pos, _, read⟩ := ArcSource.Matches.receiver_endpoint Dp patch π H pe E
    hA gen atOrigin hπ args c M
  have recenter : Recenters := @JointPlan.Centres.recenter_series
  filter_upwards [hlog.marked_samples hA c recenter hε hconv band hc,
    eventually_tint_time band hc pos] with κ sample small
  intro a s adm J e weight ξ time depth v d Y ψ n t α slots δ
  obtain ⟨ne, b, hb, radius, point, delta, series, displaced⟩ :=
    sample adm e weight ξ time depth Y ψ n
  have ht : ‖t ()‖ < complexRadius Q A c :=
    (congrArg (fun z : ℂ => ‖z‖) hb).symm.trans_lt radius
  refine ⟨ne, b, hb, radius, point, delta, series, ?_, displaced, ?_⟩
  · exact hA.torus_endpoint U₀ Y ψ n tor (lie.trans (Function.Embedding.inr (α := σ))) b t ht point
  · intro ι q origin
    let := coordinates (k := k) patch.plus.toRingHom E H.args
    intro slot y f T₀ entry D slope β last j
    exact (last (V.coord j).val).trans
      (read Y ψ n t (small adm e weight ξ time depth).2 b point ι q origin f D slope j)

end SectionConjecture.LogBound.TorusExpansion
