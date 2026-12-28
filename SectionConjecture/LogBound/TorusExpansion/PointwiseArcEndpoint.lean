import SectionConjecture.LogBound.TorusExpansion.ArcEndpointEstimate
import SectionConjecture.LogBound.PointEndpoint.EndpointRoom

/-!
# Arc comparison with varying lifts and embeddings

Trperiod 982–1013. Fix a bound for the Taylor slope and for the
logarithmic sizes of the endpoint coordinates and their inverses.
The scale threshold is then uniform over the controlled readings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates
open OAI.NumberTheory.RankCircuits.EC InverseChart ComplexGraph
open VolumeComparison Puiseux LocalSplitting Receiver TraceCharts
open Real (exp)
open scoped Classical

attribute [local instance] completedAlgebra FixedField.number

open MarkedCharts HodgeBounds

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]} {K : IntermediateField ℚ k}
  [Finite σ] [Finite ρ] [Finite τ] {R a : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {ν : Parameters l.T.origin u}

namespace Interpolation

set_option maxHeartbeats 400000 in
/-- The lift and its control can be chosen at the observed embedding
after fixing the scale. No estimates at other embeddings are needed. -/
theorem eventual_physical_arc_at (A : OnTower Q.ground hv hw z ν a) (c : ℕ)
    {M C m b₀ : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hm : 0 < m) (hb₀ : 0 < b₀) :
    ∀ᶠ h : ℝ in atTop, ∀ {R₀ T₀ : Type} [CommRing R₀] [Algebra (MvPolynomial (ν.J ⊕ ν.J) k) R₀]
      {q : R₀ →+* qbar} (f : Lift k q (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)))
      (entry : T₀ → R₀) (D : Control f.map entry) (ι : qbar →+* ℂ),
      D.slope (Emb.ofCompleted none ι) ≤ M →
      (∀ j, ‖ι (q (entry j))‖ ≤ exp M) → (∀ j, ‖(ι (q (entry j)))⁻¹‖ ≤ exp M) →
    ∀ {s : l.Multiple} {d : LocalData W z I s}
      (Y : Interpolation A c d) (α : Q.ground.F →+* ℂ) (n : ℕ)
      {J L : Type} [Fintype J] [Fintype L] {b : Axes L}
      {E : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E)
      (eJ : J → ℕ+) (e : L → ℕ+) (t : J) (err : ν.J ↪ J) (_hdisj : t ∉ Set.range err)
      (δ : ν.J → L) (hd : ∀ i, δ i ∈ b.free)
      (χ : qbar →+* qbar), (ι.comp χ).comp Q.ground.φ = α →
      ∀ (weight : J ⊕ L → ℝ) (θ : J ⊕ L → Circle) (σ₀ κ₀ : ℂ),
      ∀ {b₁ : ℝ}, b₀ ≤ b₁ → m * h ^ b₁ ≤ weight (.inl t) →
      (∀ i, (C + 3) * h ≤ weight (.inl (err i))) →
      (∀ i, (C + 3) * h ≤ weight (.inr (δ i))) →
      let slot : ν.J → Slots σ ρ P.a ⊕ τ := fun i => .inl (.inl (ν.index i))
      let F := (Axes.arc Q.rule (RationalRows.weight Complexity.lie) c A.expansion.chart
        (Y.targets n) E eJ e t err ⌊h ^ 2⌋₊ slot δ hE hd).transport χ
      ∀ {F₀ : Type} [Field F₀] {φ : F₀ →+* qbar} {N : ℕ}
        (chart : PointEndpoint.Chart T₀ φ F.subst N), (∀ j, chart.f j = f.series (entry j)) →
      ∀ j,
      let sample := tint (Sum.elim eJ e) weight θ
      let target := value (displacement α (Y.arc n)) (fun _ => sample (.inl t) ^ (eJ t : ℕ)) ∘ slot
      ‖eval ι (holdSample (b.right J) σ₀ κ₀ sample) (f.read F (entry j)) -
        eval ι (Sum.elim target 0) (f.series (entry j))‖ ≤ exp (-(C * h)) := by
  let G₀ := geo (fun _ : ν.J ⊕ ν.J => 1) (fun _ => 1)
  have hg : 0 ≤ G₀ := geo_nonneg _ (fun _ => one_pos)
  let price := M + 1 + (G₀ + (10 + M))
  have hp : 0 ≤ price := by unfold price; positivity
  have le : M ≤ price := by unfold price; linarith only [hg, hM]
  filter_upwards [eventual_arc_endpoint A c M hC,
    PointEndpoint.endpoint_room hb₀ hm hC hp (complexRate Q A c)
      (arcDepth (complexRate Q A c) (chartDepth (ν.J ⊕ ν.J) M 1))] with h read room
  intro R₀ T₀ _ _ q f entry D ι slope size inv s d Y α n J L _ _ b E hE eJ e t err hdisj δ hd
    χ agree weight θ σ₀ κ₀ b₁ hb₁ depth hr hδ slot F F₀ _ φ N chart hf j
  obtain ⟨deep, ht, pos, rest, _⟩ := room b₁ hb₁
  have bound (i) : PointEndpoint.Chart.liftSlope f entry D ι N i ≤ price := by
    let v := Emb.ofCompleted none ι
    let a₀ := q (entry i)
    have norm : ‖v.cHom a₀⁻¹‖ ≤ exp M := by
      unfold v
      rw [Emb.cHom_ofCompleted, map_inv₀]
      exact inv i
    have hlog : Real.log ‖v.cHom a₀⁻¹‖ ≤ M := by
      by_cases hz : ‖v.cHom a₀⁻¹‖ = 0
      · rwa [hz, Real.log_zero]
      exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mpr norm
    have disc : PointEndpoint.discount v N a₀ ≤ 10 + M := by
      change max 0 (10 * 1 + Real.log ‖v.cHom a₀⁻¹‖) ≤ _
      exact max_le (by positivity) (by linarith only [hlog])
    change D.slope v + 1 + (G₀ + PointEndpoint.discount v N a₀) ≤ _
    exact add_le_add (add_le_add slope le_rfl) (add_le_add le_rfl disc)
  exact read Y α n hE eJ e t err hdisj δ hd ι χ agree weight θ σ₀ κ₀
    (deep.trans depth) f entry D slope chart hf
    (fun i => add_le_add le_rfl (add_le_add (bound i) le_rfl)) pos (ht.trans_le depth)
    (fun i => rest.trans (hr i)) (fun i => rest.trans (hδ i)) j
    ((size j).trans (Real.exp_le_exp.mpr le))

end Interpolation
end SectionConjecture.LogBound.TorusExpansion
