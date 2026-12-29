import SectionConjecture.LogBound.TorusExpansion.Assemble
import SectionConjecture.LogBound.TorusExpansion.ScaledLogs

/-!
# One neighbourhood for the whole tuple

Trperiod 779–855. The finite-place coefficient bound on the group
series also supplies the convergence hypothesis for the logarithms.
Intersect the two neighbourhoods only after proving the comparisons
uniformly in the division level.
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

variable (hv : V.Fits B) (hw : Nested W B) [Fintype σ]
  {b : Parameters l.T.origin u} {f : l.T.R →ₐ[k] b.Series} (hf : b.IsInverse f)
  {r : ℕ} {e : b.J ⊕ Fin P.a ≃ Fin r}
  (A : Law l.sectionAtZero ℂ_[p]) (R : Primitive l.sectionAtZero e)
  (U₀ : V.Presentation u)

include A U₀ in
theorem tower_values (hu : Algebra.adjoin k (Set.range u) = ⊤) (hs : ∀ i, u i ∈ W.ball.s)
    {a : ℕ} (ha : 0 < a) {L : ℝ} {g : σ ⊕ τ → MvPowerSeries b.J D.F}
    {h : ρ ⊕ Fin P.a → MvPowerSeries b.J D.F}
    (hg : ∀ i, MvPowerSeries.map D.F.val.toRingHom (g i) =
      groupValues u V ((scale b.J (a ^ 2 : k)).comp f) (regular_scale hf V _) i ∧
      Ground.Bounded D.φ 0 (g i) L)
    (hh : ∀ i, MvPowerSeries.map D.F.val.toRingHom (h i) =
      scale b.J (a ^ 2 : k) (RegularForms.entries R z i)) :
    ∃ H ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ H → ∀ d : LocalData W z I s, ∀ n i,
      Evaluates ((algebraMap k ℂ_[p]).comp D.F.val.toRingHom)
        (fun j => differenceAt d n b.index j / (↑(a ^ 2 : ℕ) : ℂ_[p])) (assemble g h i)
        (completion k p (input hv hw d n i)) := by
  have C : LogComparison.ChartInput f (algebraMap k ℂ_[p]) :=
    ⟨hu, hf, (a ^ 2 : k), pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.ne'), fun j =>
      local_bound D (hg (.inl j)).1 (hg (.inl j)).2⟩
  obtain ⟨H, hH, h₁⟩ := at_levels (z := z) D hv hw U₀ hf hu hs ha hg
  obtain ⟨H', hH', h₂⟩ := scaled_logs D A R hv hw C hs ha hh
  refine ⟨H ∩ H', inter_mem hH hH', fun s ht d n i => ?_⟩
  rcases i with (j | j) | j
  · exact h₁ s ht.1 d n (.inl j)
  · exact h₂ s ht.2 d n j
  · exact h₁ s ht.1 d n (.inr j)

end
end SectionConjecture.LogBound.TorusExpansion
