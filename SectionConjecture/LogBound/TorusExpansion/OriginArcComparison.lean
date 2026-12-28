import SectionConjecture.LogBound.TorusExpansion.BeltCommonReadings
import SectionConjecture.LogBound.TorusExpansion.OriginArcPrices
import SectionConjecture.LogBound.TorusExpansion.PointwiseArcEndpoint

/-!
# The sampled endpoint over the pair origin

Trperiod 981–1013. On the same disk that pays for the ordinary errors,
compare the sampled endpoint with the unperturbed analytic inverse on
the designated coordinates of the full power series.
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
  (patch : PairPatch l.T V.den (u ∘ S.b.index) S.b.coord)
  (H : patch.RightData) (E : Type) [CommRing E] [Algebra (Localization.Away V.den) E]
  [Module.Finite (Localization.Away V.den) E] [Algebra.Etale (Localization.Away V.den) E]

local notation "baseRing" => Localization.Away V.den
local notation "coverRing" => Cover patch.plus.toRingHom E
local notation "inc" => algebraMap patch.A coverRing
local notation "incl" => fromCover patch.plus.toRingHom E

set_option maxHeartbeats 400000 in
/-- The same scale works for every lift of every conjugate origin.
Use the time of the issued mesh in the analytic inverse. -/
theorem ArcSource.Matches.eventually_origin_arc_comparison (hA : S.Matches A)
    (norm : ∀ i, l.T.origin (u i) = 1) (c : ℕ) (band : Scales.Band)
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
    let e := belt.ord.arc (Δ := Δ)
    let depth := belt.dep.arc (Δ := Δ) κ s₁
    let w := holdSample (axes.right (Option Δ)) σ₀ κ₀ (tint e depth ξ)
    let θ : Unit → ℂ := fun _ => tint e depth ξ time ^ (e time : ℕ)
    let target := value (displacement (α.comp ν) (Y.arc n)) θ ∘ slot
    ∃ (g : Arc Δ → ℝ) (price : chart.Prices (Emb.ofCompleted none ι) e g)
      (hz : ∀ j, ‖w j‖ < rad e g j),
      (∀ j, PointArc.Priced (PointArc.ordinary ν (Y.arc n) j)
        Function.Embedding.inl none (some (idx j)) cut none α N g) ∧
      ∀ j, ‖(PointEndpoint.Chart.sample price hz).value j -
        eval ι (Sum.elim target 0) (f.series (entry j))‖ ≤ Real.exp (-(C * κ)) := by
  let := coordinates (k := k) patch.plus.toRingHom E H.args
  intro entry
  obtain ⟨M, hM, control⟩ := ArcSource.origin_control (S := S) (V := V) patch H E
  have low : 0 < band.lower := by
    have := band.gamma.1
    unfold Scales.Band.lower Scales.Band.upper
    positivity
  have paid := ArcSource.Matches.eventually_origin_arc_prices patch H E hA norm c band hc
  filter_upwards [eventually_ge_atTop (0 : ℝ), paid,
    Interpolation.eventual_physical_arc_at A c hM hC hc low] with κ hk prices estimate
  intro q f ι ψ χ origin s d Y n a₁ s₁ adm Δ _ o₁ n₁ r belt idx ξ σ₀ κ₀ hδ herr E₀ hE
    j₀ slot cut F L _ φ N ν chart hf α agree e depth w θ target
  have gap : 3 ≤ C + 3 := le_add_of_nonneg_left hC
  obtain ⟨g, price, hz, ordinary⟩ := prices q f ι ψ χ origin Y n adm belt idx ξ σ₀ κ₀
    (gap.trans hδ) (gap.trans herr) hE ν chart hf agree
  refine ⟨g, price, hz, ordinary, ?_⟩
  intro j
  obtain ⟨D, slope, units⟩ := control q f ι ψ origin
  have ht : charge * κ ^ a₁ ≤ depth time := by
    change charge * κ ^ a₁ ≤ belt.dep.time.val * κ ^ belt.dep.a
    rw [belt.time, belt.exponent]
  have sep : (none : Option Δ) ∉ Set.range (j₀.trans Function.Embedding.some) := by
    rintro ⟨i, h⟩
    cases h
  have near := estimate (J := Option Δ) (L := Common Δ) (b := axes (Δ := Δ))
    f entry D ι slope (fun i => (units i).1) (fun i => (units i).2)
    Y (α.comp ν) n hE belt.ord.extra belt.ord.common none (j₀.trans Function.Embedding.some)
    sep (fun i => perturb (j₀ i)) (fun i => perturb_free (j₀ i)) χ agree.symm
    depth ξ σ₀ κ₀ adm.1.1 ht (fun _ => mul_le_mul_of_nonneg_right herr hk)
    (fun _ => mul_le_mul_of_nonneg_right hδ hk) chart hf j
  have val := PointEndpoint.Chart.lift_value_of_decidableEq (A := chart) f F entry hf ι price hz j
  exact (congrArg (fun v : ℂ => ‖v - eval ι (Sum.elim target 0) (f.series (entry j))‖)
    val).trans_le near

end SectionConjecture.LogBound.TorusExpansion
