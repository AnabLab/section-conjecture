import SectionConjecture.LogBound.TorusExpansion.PointSampleIdentification
import SectionConjecture.LogBound.TorusExpansion.BeltSampleDepth
import SectionConjecture.LogBound.TorusExpansion.AnalyticArcTail
import SectionConjecture.LogBound.TraceCharts.GraphGate
import SectionConjecture.LogBound.PointArc.Endpoint

/-!
# Reading all the powered coordinates at the original time

The held values affect neither the time nor the error slots. Use the graph
tail at that time and the torus estimate on the same sample. The resulting
exponent uses the moving depth, as required by the two scalar tables.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds
open OAI.NumberTheory.RankCircuits.EC InverseChart ComplexGraph
open VolumeComparison Puiseux TraceCharts PriceChange.RoleSlots
open scoped Classical

attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k}

variable [Finite σ] [Finite ρ] [Finite τ] {R c a : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {b : Parameters l.T.origin u}
  {A : OnTower Q.ground hv hw z b a}

set_option maxHeartbeats 400000 in
/-- The same threshold works for every interpolation level, every price
witness and both held settings. The error index can be any injection. -/
theorem Interpolation.eventually_joined_belt_arc (A : OnTower Q.ground hv hw z b a) (c : ℕ)
    (B₁ : Scales.Band) (grid : ℕ) (M : ℝ) {charge : ℝ} (hc : 0 < charge) :
    ∀ᶠ κ : ℝ in atTop, ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
      (α : Q.ground.F →+* ℂ) (n : ℕ) {a₁ s₁ : ℝ}, B₁.admits a₁ s₁ →
    ∀ {Δ : Type} [Fintype Δ] {o₁ n₁ r : ℕ} (q : BeltAxes Δ o₁ n₁ r a₁ charge)
      (idx : Slots σ ρ P.a ↪ Δ) (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ),
      (∃ b ∈ Set.Icc (2 * ((grid + 3 : ℕ) : ℝ)) M, q.dep.Sm.val = b * κ) →
      M + 4 ≤ q.dep.delta.val → M + 4 ≤ q.dep.error.val →
    let e := q.ord.arc (Δ := Δ)
    let Z := q.dep.arc (Δ := Δ) κ s₁
    let y₀ := tint e Z ξ
    let θ := y₀ time ^ (e time : ℕ)
    let w := holdSample (axes.right (Option Δ)) σ₀ κ₀ y₀
    ∀ {h : ℕ} {slots : (Fin h ⊕ Fin h) ↪ (Slots σ ρ P.a ⊕ τ)} (sample : Reserved.Sample slots),
      (∀ i, sample.point i = (World.inf (RingEquiv.refl ℂ)).sum
        (PowerSeries.map α (Y.arc n i)) (fun _ => θ)) →
    ∀ {L : Type} [Field L] [CharZero L] {N : ℕ} [NeZero N]
      (φ : Q.ground.F →+* L) (ι : L →+* ℂ), ι.comp φ = α →
    let coeff := PointArc.ordinary φ (Y.arc n)
    let addr := fun i => some (idx i)
    let cut := ⌊κ ^ 2⌋₊
    ∀ (roots : Slots σ ρ P.a → L) (hr : ∀ i, roots i ≠ 0)
      (_h₀ : ∀ i, roots i ^ N = coeff i 0) (hn : ∀ i, coeff i 0 ≠ 0)
      {g : Arc Δ → ℝ} (hz : ∀ i, ‖w i‖ < rad e g i)
      (hp : ∀ i, PointArc.Priced (coeff i) Function.Embedding.inl none (addr i) cut none ι N g)
      (endpt : PointRoots.Sample (v := none) τ N ι w e g),
      (∀ j, ‖endpt.value j - sample.point (.inr j)‖ ≤ Real.exp (-((M + 1) * κ))) →
    let ordinary := PointArc.arc (v := none) Function.Embedding.inl none addr cut coeff roots hr hn hz hp
    ∀ i, ‖(PointArc.join ordinary endpt).value i - sample.point i‖ ≤
      Real.exp (-(q.dep.Sm.val / κ * κ + κ)) := by
  have pos := mul_pos (Real.exp_pos (-1)) (complexRadius_pos Q A c)
  filter_upwards [eventually_belt_sample_depth B₁ grid M hc pos,
    Interpolation.eventual_graph_tail A c (M + 2)] with κ depth tail
  intro s d Y α n a₁ s₁ adm Δ _ o₁ n₁ r q idx ξ σ₀ κ₀ cost hδ herr e Z y₀ θ w h slots
    sample point L _ _ N _ φ ι agree coeff addr cut roots hr h₀ hn g hz hp endpt endpoint ordinary i
  obtain ⟨hk, _, _, _, fit, _, paid⟩ := depth adm q cost hδ herr
  obtain ⟨⟨_, small⟩, errors⟩ := paid e ξ
  have keep : w time ^ (e time : ℕ) = θ := by
    unfold w
    rw [holdSample_free _ _ _ _ _ arc_time_free]
  have near := PointArc.joined_arc_near (D := M) Function.Embedding.inl none addr cut φ
    (fun j : Slots σ ρ P.a => Y.arc n (.inl j)) roots hr hn hz hp keep h₀ endpt
    sample.point hk (fun j => by
      change ‖w (err (idx j)) ^ (e (err (idx j)) : ℕ)‖ ≤ _
      unfold w
      rw [holdSample_free _ _ _ _ _ (arc_error_free (idx j))]
      exact errors (idx j)) (fun j => by
      rw [point, agree]
      exact tail Y α n (.inl j) small.le) endpoint i
  rw [← add_one_mul] at near
  exact near.trans fit

end SectionConjecture.LogBound.TorusExpansion
