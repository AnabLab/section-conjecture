import SectionConjecture.LogBound.TorusExpansion.ArcEndpointEstimate
import SectionConjecture.LogBound.PointEndpoint.EndpointRoom

/-!
# A single scale threshold for the ordinary arc reads

The two receiver bounds are fixed before the truncation order, root
orders, angles, held values and embeddings. The constant for the time
coordinate is allowed to be arbitrarily small and positive.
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
theorem eventual_physical_arc (A : OnTower Q.ground hv hw z ν a) (c : ℕ)
    {R₀ T₀ : Type} [CommRing R₀] [Algebra (MvPolynomial (ν.J ⊕ ν.J) k) R₀] [Finite T₀]
    {q : R₀ →+* qbar} (f : Lift k q (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)))
    (entry : T₀ → R₀) (D : Control f.map entry)
    {C m b₀ : ℝ} (hC : 0 ≤ C) (hm : 0 < m) (hb₀ : 0 < b₀) :
    ∀ᶠ h : ℝ in atTop, ∀ {s : l.Multiple} {d : LocalData W z I s}
      (Y : Interpolation A c d) (α : Q.ground.F →+* ℂ) (n : ℕ)
      {J L : Type} [Fintype J] [Fintype L] {b : Axes L}
      {E : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E)
      (eJ : J → ℕ+) (e : L → ℕ+) (t : J) (err : ν.J ↪ J) (hdisj : t ∉ Set.range err)
      (δ : ν.J → L) (hd : ∀ i, δ i ∈ b.free)
      (ι : qbar →+* ℂ) (χ : qbar →+* qbar), (ι.comp χ).comp Q.ground.φ = α →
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
  obtain ⟨price, hp, bound⟩ := PointEndpoint.Chart.liftSlope_uniform f entry D
  obtain ⟨g, _, _, slope⟩ := D.slope.envelope
  filter_upwards [eventual_arc_endpoint A c (g none) hC,
    PointEndpoint.endpoint_room hb₀ hm hC hp (complexRate Q A c)
      (arcDepth (complexRate Q A c) (chartDepth (ν.J ⊕ ν.J) (g none) 1))]
    with h read room
  intro s d Y α n J L _ _ b E hE eJ e t err hdisj δ hd ι χ agree weight θ σ₀ κ₀
    b₁ hb₁ depth hr hδ slot F F₀ _ φ N chart hf j
  obtain ⟨deep, ht, pos, rest, _⟩ := room b₁ hb₁
  exact read Y α n hE eJ e t err hdisj δ hd ι χ agree weight θ σ₀ κ₀
    (deep.trans depth) f entry D (slope (Emb.ofCompleted none ι)) chart hf
    (fun x => add_le_add le_rfl (add_le_add (bound ι N x).1 le_rfl)) pos (ht.trans_le depth)
    (fun i => rest.trans (hr i)) (fun i => rest.trans (hδ i)) j (bound ι N j).2

end Interpolation
end SectionConjecture.LogBound.TorusExpansion
