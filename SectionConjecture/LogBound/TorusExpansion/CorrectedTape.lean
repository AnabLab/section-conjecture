import SectionConjecture.LogBound.TorusExpansion.Interpolation
import SectionConjecture.LogBound.LocalSplitting.CorrectedArc
import SectionConjecture.LogBound.SpecializedProjection.Readings
import SectionConjecture.LogBound.MarkedCatalogue.ReceiverInputs

/-!
# Recover the time and correction roots from the actual tape

Trperiod 815–855 and 982–1007. Use the quadratic truncation of
`Interpolation.arc` at the same time as the scalar tape. The designated
slots are the ordinary group entries chosen as étale coordinates.
A receiver need only agree on the fixed coefficient field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds LocalSplitting.Receiver
open Real (exp log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

section

variable {P : Projector G p}
variable {l : o.Charts P}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}

/-- The correction at a single level. Every other argument of the
receiver is kept at its supplied value. -/
def Corrects {s : l.Multiple} {d : LocalData A₀ z I s} {c : ℕ}
    (Y : Interpolation A c d) (n : ℕ) (R₀ h δ : ℝ) (w : qbar →+* ℂ_[p])
    (x : ν.J → qbar) : Prop :=
  ∀ {J : Type} (t : J) (err : ν.J ↪ J) (e : J → ℕ+) (z₀ : J → ℂ_[p]),
    t ∉ Set.range err →
    ∃ a : J → ℂ_[p],
      (∀ j, j ≠ t → j ∉ Set.range err → a j = z₀ j) ∧
      Corrected ⟨p, Fact.out⟩ c ⌊h ^ 2⌋₊ R₀ h δ (w.comp Q.ground.φ)
        (fun j => Y.arc n (.inl (.inl (ν.index j)))) t err e
        (algebraMap k ℂ_[p] Q.rule.t.val) (w ∘ x) a

/-- The correction is available for all receivers close to the
division point at this level and agreeing on the ground field. -/
def CorrectsAt {s : l.Multiple} {d : LocalData A₀ z I s} {c : ℕ}
    (Y : Interpolation A c d) (n : ℕ) (R₀ h ε δ : ℝ) : Prop :=
  ∀ (w : qbar →+* ℂ_[p]) (x : ν.J → qbar),
    w.comp Q.ground.φ = (algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom →
    (∀ j, ‖w (x j) - completion k p (input hv hw d n (.inl (.inl (ν.index j))))‖ ≤
      exp (-(h ^ (1 + ε)))) →
    Y.Corrects n R₀ h δ w x

/-- Choose the time scaling before the multiple and the tape. The
height cutoff is uniform in every interpolation and every division
level, including the stages of the physical table. -/
theorem corrected (chooseRoots :
      ∀ (p : Nat.Primes) (ρ R₀ L ε δ : ℝ), ρ < 1 → 0 < δ → δ < ε →
      ∃ c₀ : ℕ, ∀ c ≥ c₀, L ≤ c * log p.val ∧
      ∀ᶠ k : ℝ in atTop,
        ∀ {A X F K : Type} [Field F] [NormedField K] [IsAlgClosed K]
          (φ : F →+* K) (arc : X → PowerSeries F)
          (t : A) (err : X ↪ A) (e : A → ℕ+) (z₀ : A → K) (θ : K)
          (y x : X → K) (R : ℝ), R ≤ R₀ → t ∉ Set.range err → ‖θ‖ ≤ ρ →
        let P (i : X) := (PowerSeries.trunc (⌊k ^ 2⌋₊ + 1) (arc i)).eval₂ φ θ
        (∀ i, ‖y i - P i‖ ≤ exp (-(k ^ (1 + ε)))) →
        (∀ i, ‖x i - y i‖ ≤ exp (-(k ^ (1 + ε)))) →
        ∃ z : A → K,
          (∀ j, j ≠ t → j ∉ Set.range err → z j = z₀ j) ∧
          z t ^ (e t : ℕ) = θ ∧
          ‖z t‖ ^ (e t : ℕ) < 1 ∧
          exp (-(c * log p.val)) * (1 - ‖z t‖ ^ (e t : ℕ))⁻¹ ≤ exp (-R) / 2 ∧
          (∀ i, z (err i) ^ (e (err i) : ℕ) = x i - P i) ∧
          (∀ i, ‖z (err i)‖ ^ (e (err i) : ℕ) ≤ exp (-R) / 2) ∧
          (∀ i, ‖z (err i)‖ ^ (e (err i) : ℕ) ≤ exp (-(k ^ (1 + δ)))))
    (Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K₀ I R)
    (hR : 1 < R) (R₀ L ε δ : ℝ) (hε : ε < 1) (hδ : 0 < δ) (hlt : δ < ε) :
    ∃ c₀ : ℕ, ∀ c ≥ c₀, L ≤ c * log p ∧
    ∀ᶠ h : ℝ in atTop, ∀ {s : l.Multiple} {d : LocalData A₀ z I s}
      {A : OnTower Q.ground hv hw z ν m₀} (Y : Interpolation A c d) (n : ℕ),
      Y.CorrectsAt n R₀ h ε δ := by
  let θ := algebraMap k ℂ_[p] Q.rule.t.val
  let v := localPlace Q.ground.ξ
  have hψ : v.cHom.comp Q.ground.φ = (algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom :=
    congrArg (algebraMap (PadicAlgCl p) ℂ_[p]).comp Q.ground.agrees
  have hθ : ‖θ‖ < 1 := by
    change ‖((algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom) Q.rule.t‖ < 1
    rw [← hψ, RingHom.comp_apply, Emb.norm_cHom]
    exact Q.rule.lt
  obtain ⟨c₀, hc₀⟩ := chooseRoots ⟨p, Fact.out⟩ _ R₀ L ε δ hθ hδ hlt
  refine ⟨c₀, fun c hc => ⟨(hc₀ c hc).1, ?_⟩⟩
  filter_upwards [(hc₀ c hc).2, Q.rule.deep_tail hε (by omega)] with h hr htail
  intro s d A Y n w x hw' hx J t err e z₀ ht
  let slot : ν.J → Slots σ ρ P.a ⊕ τ := fun j => .inl (.inl (ν.index j))
  let y := completion k p ∘ input hv hw d n ∘ slot
  have hy (j) : ‖y j - (PowerSeries.trunc (⌊h ^ 2⌋₊ + 1) (Y.arc n (slot j))).eval₂
      (w.comp Q.ground.φ) θ‖ ≤ exp (-(h ^ (1 + ε))) := by
    have hj := htail _ c A.expansion.chart (Y.targets n) (Y.values n) (slot j)
    rw [hψ] at hj
    rw [hw']
    exact hj
  obtain ⟨a, ha, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    hr (w.comp Q.ground.φ) (Y.arc n ∘ slot) t err e z₀ θ y (w ∘ x) R₀ le_rfl ht le_rfl hy hx
  exact ⟨a, ha, h₁, h₂, h₃, h₄, h₅, h₆⟩

end

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ}
variable {l : o.Charts f.π.toProjector}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c₀ : ℕ}

/-- The correction at every receiver of the selected point.
The agreement on the designated slots refers to one representative
for the entire ordinary tuple. -/
theorem selected (Y : Interpolation A c₀ d) (r : Stages f C₁)
    {R₀ ε δ : ℝ} (hγ : ε < r.window.γ / 8) (hu : ∀ a, u (ν.index a) ∈ B₀.s)
    (htail : ∀ᶠ h : ℝ in atTop, ∀ n, Y.CorrectsAt n R₀ h ε δ) :
    ∀ᶠ i in atTop, ∀ {E : IntermediateField f.π.F ℂ_[p]} {D : s.Ring c}
      {W : Set (D.S → ℂ_[p])} {t : ℕ} (S : r.Selected E D B₀ W t i)
      (j : S.C.sample.R.reps) (w : qbar →+* ℂ_[p]) (x : ν.J → qbar),
      w.comp Q.ground.φ = (algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom →
      (∀ a, w (x a) = (S.middle j).val (u (ν.index a))) →
      Y.Corrects (r.level i) R₀ (r.round.k i) δ w x := by
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  filter_upwards [hk.eventually (MarkedCatalogue.eventually_accuracy hγ),
    hk.eventually htail] with i hi hi'
  intro E D W t S j w x hw' hread
  refine hi' _ w x hw' fun a => ?_
  rw [hread]
  refine (S.near hw d (r.level i) j _ (hu a)).trans (Real.exp_le_exp.mpr ?_)
  rw [neg_div]
  exact neg_le_neg hi

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
