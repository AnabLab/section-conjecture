import SectionConjecture.LogBound.LocalSplitting.ReceiverCompact
import SectionConjecture.LogBound.SeedEstimates.HeldArc
import SectionConjecture.LogBound.TorusExpansion.SampleReceiverEndpoint
import SectionConjecture.LogBound.TorusExpansion.BeltPolygonArguments

/-!
# The held arc at the already clocked sample

Only the exact point formula of the retained sample is needed.
The argument uses the same powered time, evaluates the original
receiver lift and preserves its starting sheet. The remaining sample
data, including the shifted logarithm, are left unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MarkedSystems
open OAI.NumberTheory.RankCircuits.EC
open VolumeComparison Puiseux Projection.Geometry Vertical.Family
open HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver LocalSplitting.Receiver.Pullback MovingGates TraceCharts
open TorusExpansion TorusExpansion.ComplexGraph PriceChange.RoleSlots PeriodFlags Vertical
open scoped Classical

attribute [local instance] JetChart.atCentreAlgebra completedAlgebra FixedField.number
attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
    {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
    {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
    {U₀ : ScalarOpen l.φ.W.family} {T₀ : l.φ.W.family.B k} (a : U₀.At T₀)
    {K₀ : IntermediateField ℚ ℂ} {D₀ : Desk K₀} {h d R : ℕ}
    (dim : h = P.a + (Vertical.model (Projection.Geometry.target P)).dim)
    {H₀ : FlagData K₀ h} {t : FrameData H₀ d R} (c : JetChart t D₀)
    (M : (U₀.atCentre a).Pullback l.sectionAtZero)
    {A : Type} [CommRing A] [Algebra (Localization.Away U₀.h) A]
    (ι : D₀.A →+* A)
    (entry_eq : ∀ j, ι (c.entry (.inl j)) =
      algebraMap (Localization.Away U₀.h) A ((U₀.atCentre a).y (finCongr dim j)).val)

local notation "V₁" => (M.values.reindex (finCongr dim))
local notation "Pt" => Sol (algebraMap ℤ ℂ)

variable [Module.Finite (Localization.Away M.d) (M.Cover A)] [Algebra.Etale (Localization.Away M.d) (M.Cover A)]
    {σ ρ : Type} [Finite σ] [Finite ρ] {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
    {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
    {B : SmallDivision.Disk l.T ℂ_[p]} {K : IntermediateField ℚ k} {N : ℕ}
    {Q : ArcInput (Reserved.points (Slots σ ρ P.a) (Fin h)) K I N}
    {V₀ : Values l.T (Fin h)} {hv : V₀.Fits B} {hw : Nested W B} {S : ArcSource l u}
    {tower : OnTower Q.ground hv hw z S.b (S.a ^ 2)}
    (Dp : Perturbation P) (patch : PairPatch l.T M.d (u ∘ S.b.index) S.b.coord)
    (π : Dp.W.R →ₐ[k] patch.A) (H : patch.RightData) (pe : S.b.J ≃ Fin P.a)

local notation "R₁" => Cover patch.plus.toRingHom (M.Cover A)
local notation "inc" => algebraMap patch.A R₁
local notation "incl" => fromCover patch.plus.toRingHom (M.Cover A)

include entry_eq in
set_option maxHeartbeats 400000 in
/-- A uniform threshold for every graph sample and every marked path
starting from the prescribed original representative. -/
theorem eventually_held_belt_at (hA : S.Matches tower) (values : V₀ = V₁)
    (gen : Algebra.adjoin k (Set.range u) = ⊤)
    (atOrigin : patch.atOrigin.comp π = Dp.W.origin)
    (hπ : (Projection.Geometry.target P).map π (chartPoint Dp.W) =
      (Projection.Geometry.target P).map patch.right (chartPoint l.T))
    (args : ∀ i, H.args (.inr i) = π (Dp.params (pe i))) (c₀ : ℕ)
    (F : Finset (Localization.Away M.d)) {rad : Fin h → ℝ} (pos : ∀ i, 0 < rad i)
    (band : Scales.Band) {charge cap tol radius : ℝ}
    (hc : 0 < charge) (hcap : 0 ≤ cap) (htol : 0 < tol) (hr : 0 < radius) :
    letI := coordinates (k := k) patch.plus.toRingHom (M.Cover A) H.args
    ∀ᶠ κ : ℝ in atTop, ∀ {v : l.Multiple} {d₁ : LocalData W z I v}
      (Y : Interpolation tower c₀ d₁) (ψ : k →+* ℂ) (n : ℕ) {a₁ s₁ : ℝ}, band.admits a₁ s₁ →
    ∀ {Δ : Type} [Fintype Δ] {o₁ n₁ r₁ : ℕ} (belt : BeltAxes Δ o₁ n₁ r₁ a₁ charge)
      (ξ : Arc Δ → Circle), belt.dep.Sm.val ≤ cap * κ →
      cap + 4 ≤ belt.dep.delta.val → cap + 4 ≤ belt.dep.error.val →
    let e := belt.ord.arc (Δ := Δ)
    let weight := belt.dep.arc (Δ := Δ) κ s₁
    let sample := tint e weight ξ
    let θ : Unit → ℂ := fun _ => sample time ^ (e time : ℕ)
    let α := ψ.comp Q.ground.F.val.toRingHom
    ∀ {h₀ : ℕ} {slots : (Fin h₀ ⊕ Fin h₀) ↪ (Slots σ ρ P.a ⊕ Fin h)} (b₀ : Reserved.Sample slots),
      (∀ i, b₀.point i = (World.inf (RingEquiv.refl ℂ)).sum (PowerSeries.map α (Y.arc n i)) θ) →
    ∀ (idx : Slots σ ρ P.a ↪ Δ) (σ₀ κ₀ : ℂ) (τ : qbar →+* ℂ) (χ : qbar →+* qbar),
      (τ.comp χ).comp Q.ground.φ = α →
    ∀ {L : IntermediateField ℚ qbar} (hL : ∀ x, Q.ground.φ x ∈ L),
    let j₀ : S.b.J ↪ Δ := (⟨S.b.index, S.b.injective⟩ : S.b.J ↪ σ).trans
      (Function.Embedding.inl.trans idx)
    let slot : S.b.J → Slots σ ρ P.a ⊕ Fin h := fun i => .inl (.inl (S.b.index i))
    let inputs := (Axes.arc (d := axes (Δ := Δ)) Q.rule (RationalRows.weight Complexity.lie)
      c₀ tower.expansion.chart (Y.targets n) L belt.ord.extra belt.ord.common none
      (j₀.trans Function.Embedding.some) ⌊κ ^ 2⌋₊ slot (fun i => perturb (j₀ i)) hL
      (fun i => perturb_free (j₀ i))).transport χ
    let w := holdSample (axes.right (Option Δ)) σ₀ κ₀ sample
    ∀ (q₀ : R₁ →+* qbar) (f : Receiver.Lift k q₀ (some : S.b.J ⊕ S.b.J → Option (S.b.J ⊕ S.b.J))),
      (τ.comp q₀).comp inc = ψ.comp patch.atOrigin.toRingHom →
    ∀ {b : (Localization.Away M.d) →+* ℂ} (o₀ : Sol b (M.Cover A)), b = ψ.comp M.zeroPoint → (τ.comp q₀).comp incl = o₀.toRingHom →
    ∀ (V : Set D₀.Mark) (W₀ : Set (Pt (Localization.Away M.d))),
      (∀ z : Pt (Localization.Away M.d), (∀ y ∈ F, dist (z y) (ψ (M.zeroPoint y)) < tol) → z ∈ W₀) →
    ∃ g : C(unitInterval, W₀), (g 0).val.toRingHom = ψ.comp M.zeroPoint ∧
      (∀ v, (fun i => (g v).val ((V₁).coord i).val - ψ ((V₁).atOrigin i)) ∈
        (World.inf (RingEquiv.refl ℂ)).disc rad) ∧
      (∀ i, (g 1).val ((V₁).coord i).val = b₀.point (.inr i)) ∧
      ∀ (m : C(unitInterval, D₀.Mark)) (q : unitInterval → (M.Cover A) →+* ℂ),
        (∀ a, Continuous fun v => q v a) → q 0 = o₀.toRingHom →
        (∀ v, (q v).comp (algebraMap (Localization.Away M.d) (M.Cover A)) = (g v).val.toRingHom) →
        (∀ v, D₀.eval (m v) = (q v).comp ((M.fromSpread A).comp ι)) →
        (∀ v, m v ∈ V) →
        c.Held V radius (belt.dep.Sm.val + κ)
          (fun y => eval τ w (f.read inputs (incl (M.fromSpread A (ι y))))) m := by
  subst V₀
  let := coordinates (k := k) patch.plus.toRingHom (M.Cover A) H.args
  have := cover_etale patch.plus.toRingHom (M.Cover A) H.args H.etale
  obtain ⟨X, top, family, C, compact, continuous, hit⟩ :=
    compact_origin patch.plus.toRingHom (M.Cover A) patch.atOrigin
  obtain ⟨B₀, _, arc⟩ := held_arc (k₁ := k) a dim c M ι entry_eq incl F family compact continuous
    (some : S.b.J ⊕ S.b.J → Option (S.b.J ⊕ S.b.J))
  obtain ⟨_, budget⟩ := Interpolation.eventually_belt_polygon_arguments tower c₀ B₀
    band hc hcap htol hr pos
  letI : Algebra (Localization.Away (V₁).den) (M.Cover A) :=
    inferInstanceAs (Algebra (Localization.Away M.d) (M.Cover A))
  have endpoint := ArcSource.Matches.receiver_endpoint
    (S := S) (V := V₁) (A := tower) Dp patch π H pe (M.Cover A) hA gen atOrigin hπ args c₀ B₀
  obtain ⟨r, positive, _, read⟩ := endpoint
  filter_upwards [budget, eventually_tint_time band hc positive] with κ bounds timeSmall
  intro v d₁ Y ψ n a₁ s₁ adm Δ _ o₁ n₁ r₁ belt ξ ceiling hδ he e weight sample θ α
    h₀ slots b₀ point idx σ₀ κ₀ τ χ agree L hL j₀ slot inputs w q₀ f origin b o₀ base sheet V W₀ near
  obtain ⟨inside, hε, le, outer, hx, hy, room, paid, close, small, _, _, depth⟩ :=
    bounds Y α n adm belt idx ξ σ₀ κ₀ ceiling hδ he τ χ agree hL
  let y₀ := Sum.elim (TorusExpansion.ComplexGraph.value (displacement α (Y.arc n)) θ ∘ slot) (0 : S.b.J → ℂ)
  refine arc q₀ f τ (hit (τ.comp q₀) ψ origin) ψ o₀ base sheet near inputs inside hε le outer
    hx y₀ hy V hr room paid close small (fun i => b₀.point (.inr i)) ?_
  intro ctl slope β last i
  have ht : ‖θ ()‖ < r := (timeSmall adm e weight ξ time depth).2
  exact (last ((V₁).coord i).val).trans (read Y ψ n θ ht b₀ point τ q₀ origin f ctl slope i)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
