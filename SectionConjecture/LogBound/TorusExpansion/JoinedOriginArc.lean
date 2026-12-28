import SectionConjecture.LogBound.TorusExpansion.OriginArcSample
import SectionConjecture.LogBound.TorusExpansion.BeltPointReadings

/-!
# The marked arc point at the depth of the retained table

Apply the endpoint estimate at coefficient M + 1 and use the original
marked roots on the ordinary coordinates. Their powers are one, but
the roots themselves must be kept when forming the joined sample.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open OAI.NumberTheory.RankCircuits.EC TraceCharts PriceChange.RoleSlots
open scoped Classical

attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]} {K : IntermediateField ℚ k}
  [Finite σ] [Finite ρ] [Finite τ] {R : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {S : ArcSource l u}
  {A : OnTower Q.ground hv hw z S.b (S.a ^ 2)}

set_option maxHeartbeats 400000 in
/-- Use the prices and the last estimate of `eventually_origin_arc_sample`
on any given reserved sample. The resulting point retains the whole
array of roots from the joint marking, including the endpoint block. -/
theorem ArcSource.Matches.eventually_joined_origin_arc (hA : S.Matches A)
    (norm : ∀ i, l.T.origin (u i) = 1) (c : ℕ) (band : Scales.Band)
    (grid : ℕ) (M : ℝ) {charge : ℝ} (hc : 0 < charge) :
    ∀ᶠ κ : ℝ in atTop, ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
      (ψ : k →+* ℂ) (n : ℕ) {a₁ s₁ : ℝ}, band.admits a₁ s₁ →
    ∀ {Δ : Type} [Fintype Δ] {o₁ n₁ r : ℕ} (belt : BeltAxes Δ o₁ n₁ r a₁ charge)
      (idx : Slots σ ρ P.a ↪ Δ) (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ),
      (∃ b ∈ Set.Icc (2 * ((grid + 3 : ℕ) : ℝ)) M, belt.dep.Sm.val = b * κ) →
      M + 4 ≤ belt.dep.delta.val → M + 4 ≤ belt.dep.error.val →
    let e := belt.ord.arc (Δ := Δ)
    let depth := belt.dep.arc (Δ := Δ) κ s₁
    let w := holdSample (axes.right (Option Δ)) σ₀ κ₀ (tint e depth ξ)
    let θ : Unit → ℂ := fun _ => tint e depth ξ time ^ (e time : ℕ)
    ∀ {h : ℕ} {slots : (Fin h ⊕ Fin h) ↪ (Slots σ ρ P.a ⊕ τ)} (b : Reserved.Sample slots),
      (∀ i, b.point i = (World.inf (RingEquiv.refl ℂ)).sum
        (PowerSeries.map (ψ.comp Q.ground.F.val.toRingHom) (Y.arc n i)) θ) →
    ∀ {L : Type} [Field L] [CharZero L] {N : ℕ} [NeZero N]
      (ν : Q.ground.F →+* L) (α : L →+* ℂ), α.comp ν = ψ.comp Q.ground.F.val.toRingHom →
    let coeff := PointArc.ordinary ν (Y.arc n)
    let addr := fun i => some (idx i)
    let cut := ⌊κ ^ 2⌋₊
    ∀ {g : Arc Δ → ℝ} (hz : ∀ j, ‖w j‖ < rad e g j)
      (hp : ∀ i, PointArc.Priced (coeff i) Function.Embedding.inl none (addr i) cut none α N g)
      (endpt : PointRoots.Sample (v := none) τ N α w e g),
      (∀ j, ‖endpt.value j - b.point (.inr j)‖ ≤ Real.exp (-((M + 1) * κ))) →
    ∀ (roots : Slots σ ρ P.a ⊕ τ → L) (hr : ∀ i, roots i ≠ 0),
      (∀ i, roots (.inl i) ^ N = 1) → (∀ j, endpt.P j = roots (.inr j)) →
    let hn : ∀ i, coeff i 0 ≠ 0 := fun i hi =>
      one_ne_zero ((hA.ordinary_arc_constant norm Y n ν i).symm.trans hi)
    let ordinary := PointArc.arc (v := none) Function.Embedding.inl none addr cut coeff
      (fun i => roots (.inl i)) (fun i => hr (.inl i)) hn hz hp
    let X := PointArc.join ordinary endpt
    let D := belt.dep.Sm.val / κ
    X.P = roots ∧ 1 ≤ D ∧ D ≤ κ ^ band.τ₁ ∧
      ∀ i, ‖X.value i - b.point i‖ ≤ Real.exp (-(D * κ + κ)) := by
  filter_upwards [Interpolation.eventually_joined_belt_arc A c band grid M hc,
    eventually_belt_sample_depth band grid M hc zero_lt_one] with κ join depthAt
  intro s d Y ψ n a₁ s₁ adm Δ _ o₁ n₁ r belt idx ξ σ₀ κ₀ cusp hδ herr e depth w θ
    h slots b point L _ _ N _ ν α agree coeff addr cut g hz hp endpt endpoint
    roots hr power keep hn ordinary X D
  obtain ⟨_, lo, hi, _⟩ := depthAt adm belt cusp hδ herr
  refine ⟨?_, lo, hi, ?_⟩
  · funext i
    cases i with
    | inl i => rfl
    | inr j => exact keep j
  exact join Y (ψ.comp Q.ground.F.val.toRingHom) n adm belt idx ξ σ₀ κ₀ cusp hδ herr
    b point ν α agree (fun i => roots (.inl i)) (fun i => hr (.inl i))
    (fun i => (power i).trans (hA.ordinary_arc_constant norm Y n ν i).symm)
    hn hz hp endpt endpoint

end SectionConjecture.LogBound.TorusExpansion
