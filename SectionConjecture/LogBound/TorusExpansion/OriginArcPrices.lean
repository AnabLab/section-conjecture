import SectionConjecture.LogBound.PointEndpoint.SharedArcPrices
import SectionConjecture.LogBound.PointEndpoint.SharedPriceRoom
import SectionConjecture.LogBound.TorusExpansion.ArcConvergence
import SectionConjecture.LogBound.TorusExpansion.OrdinaryArcTariff
import SectionConjecture.LogBound.TorusExpansion.OriginControl

/-!
# One held arc sample above the pair origin

Trperiod 981–1013. The uniform estimate on the full fibre precedes
the scale, the lift and the embedding. Use the ordinary error address
of each designated generator in the inverse chart as well.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds VolumeComparison Puiseux
open LocalSplitting Receiver LocalSplitting.Receiver.Pullback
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
/-- The endpoint and all ordinary coordinates are priced on the same
open polydisk, for every chart representing the chosen Taylor lift. -/
theorem ArcSource.Matches.eventually_origin_arc_prices (hA : S.Matches A)
    (norm : ∀ i, l.T.origin (u i) = 1) (c : ℕ) (band : Scales.Band)
    {charge : ℝ} (hc : 0 < charge) :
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
      3 ≤ belt.dep.delta.val → 3 ≤ belt.dep.error.val →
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
    ∃ g : Arc Δ → ℝ, chart.Prices (Emb.ofCompleted none ι) e g ∧
      (∀ j, ‖w j‖ < rad e g j) ∧ ∀ j, PointArc.Priced (PointArc.ordinary ν (Y.arc n) j)
        Function.Embedding.inl none (some (idx j)) cut none α N g := by
  let := coordinates (k := k) patch.plus.toRingHom E H.args
  intro entry
  obtain ⟨M, hM, control⟩ := ArcSource.origin_control (S := S) (V := V) patch H E
  filter_upwards [PointEndpoint.Chart.eventually_shared_room (S.b.J ⊕ S.b.J) band hM hc
    (complexRate Q A c)] with κ room
  intro q f ι ψ χ origin s d Y n a₁ s₁ adm Δ _ o₁ n₁ r belt idx ξ σ₀ κ₀ hδ herr E₀ hE
    j₀ slot cut F L _ φ N ν chart hf α agree e depth w
  obtain ⟨D, slope, units⟩ := control q f ι ψ origin
  obtain ⟨big, timeRoom, errRoom, deltaRoom⟩ := room adm belt hδ herr
  let cost := PointEndpoint.Chart.observedCost (S.b.J ⊕ S.b.J) M
  let price := complexRate Q A c + (cost + Real.log ((cut : ℝ) + 2))
  have endpoint (j) : complexRate Q A c +
      (PointEndpoint.Chart.liftSlope f entry D ι N j + Real.log ((cut : ℝ) + 2)) ≤ price :=
    add_le_add le_rfl (add_le_add (PointEndpoint.Chart.liftSlope_le_observedCost
      f entry D ι hM slope (fun i => (units i).2) N j) le_rfl)
  have ordinary (j) : complexRate Q A c +
      PointArc.charge (PointArc.ordinary ν (Y.arc n) j) cut none α N ≤ price := by
    rw [hA.ordinary_arc_charge norm Y n ν α cut N j]
    exact add_le_add le_rfl (add_le_add big le_rfl)
  exact PointEndpoint.Chart.shared_arc_prices (S := price) f entry D ι χ chart hf
    A.growth_nonneg ν (Sum.inl : Slots σ ρ P.a → Slots σ ρ P.a ⊕ τ) (fun j => some (idx j))
    agree endpoint ordinary depth ξ σ₀ κ₀ timeRoom (fun i => errRoom (j₀ i))
    (fun i => deltaRoom (j₀ i)) (fun j => errRoom (idx j))

end SectionConjecture.LogBound.TorusExpansion
