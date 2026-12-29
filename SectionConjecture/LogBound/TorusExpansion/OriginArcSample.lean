import SectionConjecture.LogBound.TorusExpansion.OriginArcComparison
import SectionConjecture.LogBound.TorusExpansion.SampleReceiverEndpoint
import SectionConjecture.LogBound.TorusExpansion.SampleTime

/-!
# The issued arc reading at the reserved point

Use a bound on the whole fibre to choose the base leg's time disc.
The two restrictions of the scalar embedding identify the digit series
used for the comparison with the series of the sampled graph.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds VolumeComparison Puiseux
open LocalSplitting Receiver LocalSplitting.Receiver.Pullback
open OAI.NumberTheory.RankCircuits.EC ComplexGraph
open InverseChart MovingGates TraceCharts PriceChange.RoleSlots
open Projection.Geometry Vertical.Family
open scoped Classical

attribute [local instance] completedAlgebra FixedField.number PairPatch.ring PairPatch.alg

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
  (Dp : Perturbation P)
  (patch : PairPatch l.T V.den (u ∘ S.b.index) S.b.coord)
  (π : Dp.W.R →ₐ[k] patch.A) (H : patch.RightData) (pe : S.b.J ≃ Fin P.a)
  (E : Type) [CommRing E] [Algebra (Localization.Away V.den) E]
  [Module.Finite (Localization.Away V.den) E] [Algebra.Etale (Localization.Away V.den) E]

local notation "baseRing" => Localization.Away V.den
local notation "coverRing" => Cover patch.plus.toRingHom E
local notation "inc" => algebraMap patch.A coverRing
local notation "incl" => fromCover patch.plus.toRingHom E

set_option maxHeartbeats 400000 in
/-- Choose the scale before the lift. Any reserved sample on the
original graph at the powered time gives the same endpoint. -/
theorem ArcSource.Matches.eventually_origin_arc_sample (hA : S.Matches A)
    (norm : ∀ i, l.T.origin (u i) = 1) (gen : Algebra.adjoin k (Set.range u) = ⊤)
    (atOrigin : patch.atOrigin.comp π = Dp.W.origin)
    (hπ : (target P).map π (chartPoint Dp.W) = (target P).map patch.right (chartPoint l.T))
    (args : ∀ i, H.args (.inr i) = π (Dp.params (pe i))) (c : ℕ) (band : Scales.Band)
    {C charge : ℝ} (hC : 0 ≤ C) (hc : 0 < charge) :
    letI := coordinates (k := k) patch.plus.toRingHom E H.args
    let entry : τ → coverRing := fun j => incl (algebraMap baseRing E (V.coord j).val)
    ∀ᶠ κ : ℝ in atTop, ∀ (q : coverRing →+* qbar)
      (f : Receiver.Lift k q (some : S.b.J ⊕ S.b.J → Option (S.b.J ⊕ S.b.J)))
      (ι : qbar →+* ℂ) (ψ : k →+* ℂ) (χ : qbar →+* qbar),
      (ι.comp q).comp inc = ψ.comp patch.atOrigin.toRingHom →
    ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
      (n : ℕ) {a₁ s₁ : ℝ}, band.admits a₁ s₁ →
    ∀ {Δ : Type} [Fintype Δ] {o₁ n₁ r : ℕ} (belt : BeltAxes Δ o₁ n₁ r a₁ charge)
      (idx : Slots σ ρ P.a ↪ Δ) (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ),
      C + 3 ≤ belt.dep.delta.val → C + 3 ≤ belt.dep.error.val →
    ∀ {E₀ : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E₀),
    let j₀ : S.b.J ↪ Δ := (⟨S.b.index, S.b.injective⟩ : S.b.J ↪ σ).trans
      (Function.Embedding.inl.trans idx)
    let slot : S.b.J → Slots σ ρ P.a ⊕ τ := fun i => .inl (.inl (S.b.index i))
    let cut := ⌊κ ^ 2⌋₊
    let F := (Axes.arc (d := axes (Δ := Δ)) Q.rule (RationalRows.weight Complexity.lie)
      c A.expansion.chart (Y.targets n) E₀ belt.ord.extra belt.ord.common none
      (j₀.trans Function.Embedding.some) cut slot (fun i => perturb (j₀ i)) hE
      (fun i => perturb_free (j₀ i))).transport χ
    ∀ {L : Type} [Field L] {φ : L →+* qbar} {N : ℕ} (ν : Q.ground.F →+* L)
      (chart : PointEndpoint.Chart τ φ F.subst N), (∀ j, chart.f j = f.series (entry j)) →
    let α := (Emb.ofCompleted none ι).cHom.comp φ
    α.comp ν = (ι.comp χ).comp Q.ground.φ →
    α.comp ν = ψ.comp Q.ground.F.val.toRingHom →
    let e := belt.ord.arc (Δ := Δ)
    let depth := belt.dep.arc (Δ := Δ) κ s₁
    let w := holdSample (axes.right (Option Δ)) σ₀ κ₀ (tint e depth ξ)
    let θ : Unit → ℂ := fun _ => tint e depth ξ time ^ (e time : ℕ)
    ∃ (g : Arc Δ → ℝ) (price : chart.Prices (Emb.ofCompleted none ι) e g)
      (hz : ∀ j, ‖w j‖ < rad e g j),
      (∀ j, PointArc.Priced (PointArc.ordinary ν (Y.arc n) j)
        Function.Embedding.inl none (some (idx j)) cut none α N g) ∧
      ∀ {h : ℕ} {slots : (Fin h ⊕ Fin h) ↪ (Slots σ ρ P.a ⊕ τ)} (b : Reserved.Sample slots),
        (∀ i, b.point i = (World.inf (RingEquiv.refl ℂ)).sum
          (PowerSeries.map (ψ.comp Q.ground.F.val.toRingHom) (Y.arc n i)) θ) →
        ∀ j, ‖(PointEndpoint.Chart.sample price hz).value j - b.point (.inr j)‖ ≤
          Real.exp (-(C * κ)) := by
  let := coordinates (k := k) patch.plus.toRingHom E H.args
  intro entry
  obtain ⟨M, _, control⟩ := ArcSource.origin_control (S := S) (V := V) patch H E
  obtain ⟨r₀, pos, _, read⟩ := ArcSource.Matches.receiver_endpoint Dp patch π H pe E
    hA gen atOrigin hπ args c M
  filter_upwards [eventually_tint_time band hc pos,
    ArcSource.Matches.eventually_origin_arc_comparison patch H E hA norm c band hC hc]
    with κ small compare
  intro q f ι ψ χ origin s d Y n a₁ s₁ adm Δ _ o₁ n₁ r belt idx ξ σ₀ κ₀ hδ herr E₀ hE
    j₀ slot cut F L _ φ N ν chart hf α agree ground e depth w θ
  obtain ⟨g, price, hz, ordinary, near⟩ := compare q f ι ψ χ origin Y n adm belt idx ξ σ₀ κ₀
    hδ herr hE ν chart hf agree
  refine ⟨g, price, hz, ordinary, ?_⟩
  have ht : charge * κ ^ a₁ ≤ depth time := by
    change charge * κ ^ a₁ ≤ belt.dep.time.val * κ ^ belt.dep.a
    rw [belt.time, belt.exponent]
  obtain ⟨D, slope, _⟩ := control q f ι ψ origin
  intro h slots b point j
  have endpoint : eval ι
      (Sum.elim (value (displacement (α.comp ν) (Y.arc n)) θ ∘ slot) 0)
      (f.series (entry j)) = b.point (.inr j) := by
    rw [ground]
    exact read Y ψ n θ (small adm e depth ξ time ht).2 b point ι q origin f D slope j
  rw [← endpoint]
  exact near j

end SectionConjecture.LogBound.TorusExpansion
