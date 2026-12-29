import SectionConjecture.LogBound.TorusExpansion.TowerValues

/-!
# A fixed radial expansion before the choice of multiple

Trperiod 779–855. The series, weights and offsets refer to the same
coefficients at every place. The evaluation identity at the selected
place holds in a single neighbourhood for every compatible division.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial
open InverseChart FormalExtension Vertical.Family

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k} (D : FixedField K I)

variable (hv : V.Fits B) (hw : Nested W B) (z : ρ → l.T.R)
  (b : Parameters l.T.origin u) (a : ℕ)

/-- A scalar expansion with the original ordering of group, translated
logarithmic and torus coordinates. The parameters and their common
divisor are specified independently of the coefficient field. -/
structure OnTower where
  den : ℕ
  offset : ℝ
  growth : ℝ
  pos : 0 < den
  nonneg : 0 ≤ offset
  growth_nonneg : 0 ≤ growth
  expansion : Ground.Expansion D.φ
    (RationalRows.weight (Complexity.lie : Slots σ ρ P.a → ℕ) (τ := τ)) b.J den offset growth
  domain : Set l.Space
  near : domain ∈ 𝓝 l.zero
  values : ∀ s : l.Multiple, s.tuple ∈ domain → ∀ d : LocalData W z I s, ∀ n,
    expansion.Evaluates ((algebraMap k ℂ_[p]).comp D.F.val.toRingHom)
      (fun j => differenceAt d n b.index j / (↑a : ℂ_[p])) (completion k p ∘ input hv hw d n)

/-- At every group entry the constant coefficient represents the
value of its generator at the origin of the group. -/
def OnTower.Centered {D : FixedField K I} {hv : V.Fits B} {hw : Nested W B}
    {z : ρ → l.T.R} {b : Parameters l.T.origin u} {a : ℕ}
    (A : OnTower D hv hw z b a) : Prop :=
  ∀ i, (A.expansion.chart.center (.inl (.inl i))).val = l.T.origin (u i)

variable [Fintype σ] [Finite ρ] [Finite τ] {b} {a}
  {f : l.T.R →ₐ[k] b.Series} (hf : b.IsInverse f)
  {r : ℕ} {e : b.J ⊕ Fin P.a ≃ Fin r}
  (A : Law l.sectionAtZero ℂ_[p]) (R : Primitive l.sectionAtZero e)
  (U₀ : V.Presentation u)

include A U₀ in
/-- Keep the closed point when assembling the local tower. -/
theorem of_series_centered (hu : Algebra.adjoin k (Set.range u) = ⊤) (hs : ∀ i, u i ∈ W.ball.s)
    (ha : 0 < a) {L M : ℝ} (hL : 0 ≤ L) {g : σ ⊕ τ → MvPowerSeries b.J D.F}
    {h : ρ ⊕ Fin P.a → MvPowerSeries b.J D.F}
    (hg : ∀ i, MvPowerSeries.map D.F.val.toRingHom (g i) =
      groupValues u V ((scale b.J (a ^ 2 : k)).comp f) (regular_scale hf V _) i ∧
      ∀ w, Ground.Bounded D.φ w (g i) L)
    (hh : ∀ i, MvPowerSeries.map D.F.val.toRingHom (h i) =
      scale b.J (a ^ 2 : k) (RegularForms.entries R z i) ∧ Ground.Bounded D.φ 1 (h i) M) :
    ∃ X : OnTower D hv hw z b (a ^ 2), X.Centered := by
  obtain ⟨H, hH, hval⟩ := tower_values D hv hw hf A R U₀ hu hs ha
    (fun i => ⟨(hg i).1, (hg i).2 0⟩) (fun i => (hh i).1)
  obtain ⟨m, C, hm, hC, E, hE⟩ := Ground.exists_expansion
    (assembled_bounds (fun i => (hg i).2) (fun i => (hh i).2))
  refine ⟨⟨m, C, _, hm, hC, add_nonneg (by positivity) (hL.trans (le_max_left ..)),
    E, H, hH, fun s h d n i => ?_⟩, fun i => ?_⟩
  · rw [hE]
    exact hval s h d n i
  · change D.F.val.toRingHom (MvPowerSeries.coeff 0 (E.series (.inl (.inl i)))) = _
    rw [hE]
    change D.F.val.toRingHom (MvPowerSeries.coeff 0 (g (.inl i))) = _
    rw [← MvPowerSeries.coeff_map, (hg (.inl i)).1, MvPowerSeries.coeff_zero_eq_constantCoeff]
    exact (scale_constant _ _).trans (hf.origin _)

include A U₀ in
theorem of_series (hu : Algebra.adjoin k (Set.range u) = ⊤) (hs : ∀ i, u i ∈ W.ball.s)
    (ha : 0 < a) {L M : ℝ} (hL : 0 ≤ L) {g : σ ⊕ τ → MvPowerSeries b.J D.F}
    {h : ρ ⊕ Fin P.a → MvPowerSeries b.J D.F}
    (hg : ∀ i, MvPowerSeries.map D.F.val.toRingHom (g i) =
      groupValues u V ((scale b.J (a ^ 2 : k)).comp f) (regular_scale hf V _) i ∧
      ∀ w, Ground.Bounded D.φ w (g i) L)
    (hh : ∀ i, MvPowerSeries.map D.F.val.toRingHom (h i) =
      scale b.J (a ^ 2 : k) (RegularForms.entries R z i) ∧ Ground.Bounded D.φ 1 (h i) M) :
    Nonempty (OnTower D hv hw z b (a ^ 2)) := by
  obtain ⟨X, _⟩ := of_series_centered D hv hw z hf A R U₀ hu hs ha hL hg hh
  exact ⟨X⟩

end
end SectionConjecture.LogBound.TorusExpansion
