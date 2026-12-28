import SectionConjecture.LogBound.TorusExpansion.SmallSampleLeg
import SectionConjecture.LogBound.TraceCharts.ReceiverPointLift

/-!
# The unperturbed physical endpoint on a sampled arc

The time disc is uniform in the level, the embedding and all the
controlled Taylor inverses. Evaluate the same translated cover at the
ordinary displacement with the independent coordinates set to zero.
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

set_option maxHeartbeats 400000 in
/-- The right side is precisely the right summand of the reserved
point. No choice of logarithm enters this equality. -/
theorem ArcSource.Matches.receiver_endpoint (hA : S.Matches A)
    (gen : Algebra.adjoin k (Set.range u) = ⊤)
    (atOrigin : patch.atOrigin.comp π = Dp.W.origin)
    (hπ : (target P).map π (chartPoint Dp.W) = (target P).map patch.right (chartPoint l.T))
    (args : ∀ i, H.args (.inr i) = π (Dp.params (pe i))) (c : ℕ) (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Real.exp (-1) * complexRadius Q A c ∧
    ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
      (ψ : k →+* ℂ) (n : ℕ) (t : Unit → ℂ), ‖t ()‖ < r →
    ∀ {h : ℕ} {slots : (Fin h ⊕ Fin h) ↪ (Slots σ ρ P.a ⊕ τ)} (b : Reserved.Sample slots),
      (∀ i, b.point i = (World.inf (RingEquiv.refl ℂ)).sum
        (PowerSeries.map (ψ.comp Q.ground.F.val.toRingHom) (Y.arc n i)) t) →
    ∀ (ι : qbar →+* ℂ) (q : R₁ →+* qbar),
      (ι.comp q).comp inc = ψ.comp patch.atOrigin.toRingHom →
      letI := coordinates (k := k) patch.plus.toRingHom E H.args
      let slot : S.b.J → Slots σ ρ P.a ⊕ τ := fun i => .inl (.inl (S.b.index i))
      let δ := value (displacement (ψ.comp Q.ground.F.val.toRingHom) (Y.arc n)) t ∘ slot
      ∀ (f : Receiver.Lift k q (some : S.b.J ⊕ S.b.J → Option (S.b.J ⊕ S.b.J)))
        {T₀ : Type} {entry : T₀ → R₁} (D : Receiver.Control f.map entry),
        D.slope (Emb.ofCompleted none ι) ≤ M →
        ∀ j, Puiseux.eval ι (Sum.elim δ 0)
          (f.series (incl (algebraMap R₀ E (V.coord j).val))) = b.point (.inr j) := by
  obtain ⟨r, pos, le, leg⟩ := hA.small_sample_leg gen c M
  refine ⟨r, pos, le, ?_⟩
  intro s d Y ψ n t ht h slots b point ι q origin
  let := ψ.toAlgebra
  obtain ⟨L, cont, start, near, small, last, torus⟩ := leg Y ψ n t ht b point
  let x₀ := (Algebra.ofId k ℂ).comp patch.atOrigin
  have left : x₀.comp patch.left = (L 0).comp (IsScalarTower.toAlgHom k l.T.R R₀) := by
    unfold x₀
    rw [AlgHom.comp_assoc, patch.pointL, start]
    rfl
  have right : x₀.comp π = Dp.W.atZero ℂ := by
    unfold x₀
    rw [AlgHom.comp_assoc, atOrigin]
    rfl
  let := coordinates (k := k) patch.plus.toRingHom E H.args
  intro slot δ f T₀ entry D slope j
  have cover := receiver_series_at S.b gen patch π hπ H E Dp.params Dp.centered.1
    (fun j => ⟨pe.symm j, by rw [args, pe.apply_symm_apply]⟩) ι x₀ origin L cont
    left right near δ last f D slope small
  exact (cover (V.coord j).val).trans (torus j)

end SectionConjecture.LogBound.TorusExpansion
