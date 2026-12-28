import SectionConjecture.LogBound.TorusExpansion.SampleReceiverEndpoint
import SectionConjecture.LogBound.TorusExpansion.BeltSampleDepth
import SectionConjecture.LogBound.TorusExpansion.BeltCommonReadings
import SectionConjecture.LogBound.TorusExpansion.UniformArcEndpoint
import SectionConjecture.LogBound.PointEndpoint.EndpointSample

/-!
# Approximating the actual torus endpoint on the issued mesh

Use the same controlled inverse for the entire arc comparison. At zero
independent displacement its reading is the endpoint of the base leg.
The free error axes and the shared perturbations then suffice to
compare the powers of the physical roots with that endpoint.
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

open MovingGates PriceChange.RoleSlots

set_option maxHeartbeats 400000 in
/-- The slope and the base leg radius are chosen before the interpolation
level, the mesh and the marked sample. Both substitutions use the given
order on each slot. -/
theorem ArcSource.Matches.eventually_belt_endpoint (hA : S.Matches A)
    (gen : Algebra.adjoin k (Set.range u) = ⊤)
    (atOrigin : patch.atOrigin.comp π = Dp.W.origin)
    (hπ : (target P).map π (chartPoint Dp.W) = (target P).map patch.right (chartPoint l.T))
    (args : ∀ i, H.args (.inr i) = π (Dp.params (pe i))) (c : ℕ) (band : Scales.Band)
    {bound charge : ℝ} (hb : 0 ≤ bound) (hc : 0 < charge) (q : R₁ →+* qbar) :
    letI := coordinates (k := k) patch.plus.toRingHom E H.args
    let entry : τ → R₁ := fun j => incl (algebraMap R₀ E (V.coord j).val)
    ∀ (f : Receiver.Lift k q (some : S.b.J ⊕ S.b.J → Option (S.b.J ⊕ S.b.J)))
      (D : Receiver.Control f.map entry), ∀ᶠ κ : ℝ in atTop,
    ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
      (ψ : k →+* ℂ) (n : ℕ) {a₁ s₁ : ℝ}, band.admits a₁ s₁ →
    ∀ {Δ : Type} [Fintype Δ] {o₁ n₁ r : ℕ} (belt : BeltAxes Δ o₁ n₁ r a₁ charge)
      (j₀ : S.b.J ↪ Δ) (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ),
      bound + 3 ≤ belt.dep.delta.val → bound + 3 ≤ belt.dep.error.val →
    ∀ (ι : qbar →+* ℂ) (χ : qbar →+* qbar),
      (ι.comp q).comp inc = ψ.comp patch.atOrigin.toRingHom →
      (ι.comp χ).comp Q.ground.φ = ψ.comp Q.ground.F.val.toRingHom →
    ∀ {E₀ : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E₀),
    let e := belt.ord.arc (Δ := Δ)
    let depth := belt.dep.arc (Δ := Δ) κ s₁
    let z₀ := tint e depth ξ
    let time₀ : Unit → ℂ := fun _ => z₀ time ^ (e time : ℕ)
    let slot : S.b.J → Slots σ ρ P.a ⊕ τ := fun i => .inl (.inl (S.b.index i))
    let F := (Axes.arc (d := axes (Δ := Δ)) Q.rule (RationalRows.weight Complexity.lie) c A.expansion.chart
      (Y.targets n) E₀ belt.ord.extra belt.ord.common none (j₀.trans Function.Embedding.some)
      ⌊κ ^ 2⌋₊ slot (fun i => perturb (j₀ i)) hE (fun i => perturb_free (j₀ i))).transport χ
    ∀ {h : ℕ} {slots : (Fin h ⊕ Fin h) ↪ (Slots σ ρ P.a ⊕ τ)} (b : Reserved.Sample slots),
      (∀ i, b.point i = (World.inf (RingEquiv.refl ℂ)).sum
        (PowerSeries.map (ψ.comp Q.ground.F.val.toRingHom) (Y.arc n i)) time₀) →
    ∀ {K₀ : Type} [Field K₀] {φ : K₀ →+* qbar} {N : ℕ}
      (chart : PointEndpoint.Chart τ φ F.subst N), (∀ j, chart.f j = f.series (entry j)) →
    let z₁ := holdSample (axes.right (Option Δ)) σ₀ κ₀ z₀
    ∀ {g : Arc Δ → ℝ} (price : chart.Prices (Emb.ofCompleted none ι) e g)
      (hz : ∀ j, ‖z₁ j‖ < rad e g j), ∀ j,
      ‖(PointEndpoint.Chart.sample price hz).value j - b.point (.inr j)‖ ≤
        Real.exp (-(bound * κ)) := by
  let := coordinates (k := k) patch.plus.toRingHom E H.args
  intro entry f D
  obtain ⟨g, _, _, slope⟩ := D.slope.envelope
  obtain ⟨r₀, pos, _, read⟩ := ArcSource.Matches.receiver_endpoint Dp patch π H pe E
    hA gen atOrigin hπ args c (g none)
  have low : 0 < band.lower := by
    have := band.gamma.1
    unfold Scales.Band.lower Scales.Band.upper
    positivity
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_tint_time band hc pos,
    Interpolation.eventual_physical_arc A c f entry D hb hc low] with κ hk small estimate
  intro s d Y ψ n a₁ s₁ adm Δ _ o₁ n₁ r belt j₀ ξ σ₀ κ₀ hδ herr ι χ origin agree E₀ hE
    e depth z₀ time₀ slot F h slots b point K₀ _ φ N chart hf z₁ g₀ price hz j
  have ht : charge * κ ^ a₁ ≤ depth time := by
    change charge * κ ^ a₁ ≤ belt.dep.time.val * κ ^ belt.dep.a
    rw [belt.time, belt.exponent]
  have endpoint := read Y ψ n time₀ (small adm e depth ξ time ht).2 b point ι q origin f D
    (slope (Emb.ofCompleted none ι)) j
  have sep : (none : Option Δ) ∉ Set.range (j₀.trans Function.Embedding.some) := by
    rintro ⟨i, h⟩
    cases h
  have near := estimate (J := Option Δ) (L := Common Δ) (b := axes (Δ := Δ))
    Y (ψ.comp Q.ground.F.val.toRingHom) n hE belt.ord.extra belt.ord.common
    none (j₀.trans Function.Embedding.some) sep (fun i => perturb (j₀ i))
    (fun i => perturb_free (j₀ i)) ι χ agree depth ξ σ₀ κ₀ adm.1.1 ht
    (fun _ => mul_le_mul_of_nonneg_right herr hk) (fun _ => mul_le_mul_of_nonneg_right hδ hk)
    chart hf j
  have val := PointEndpoint.Chart.lift_value_of_decidableEq (A := chart) f F entry hf ι price hz j
  exact (congrArg₂ (fun a b : ℂ => ‖a - b‖) val endpoint.symm).trans_le near

end SectionConjecture.LogBound.TorusExpansion
