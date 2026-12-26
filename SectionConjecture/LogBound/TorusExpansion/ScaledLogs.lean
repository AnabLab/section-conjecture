import SectionConjecture.LogBound.TorusExpansion.LoggedLevels

/-!
# Scaled logarithmic entries of the division tower

Trperiod 779–855. Pull the logarithm comparison back to the chosen
coefficient field using exactly the scale of the group coordinates.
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

variable [Fintype σ] {b : Parameters l.T.origin u} {f : l.T.R →ₐ[k] b.Series}
  {r : ℕ} {e : b.J ⊕ Fin P.a ≃ Fin r}
  (A : Law l.sectionAtZero ℂ_[p]) (R : Primitive l.sectionAtZero e)
  (hv : V.Fits B) (hw : Nested W B)

include A in
theorem scaled_logs (C : LogComparison.ChartInput f (algebraMap k ℂ_[p]))
    (hs : ∀ i, u i ∈ W.ball.s) {a : ℕ} (ha : 0 < a)
    {g : ρ ⊕ Fin P.a → MvPowerSeries b.J D.F}
    (hg : ∀ i, MvPowerSeries.map D.F.val.toRingHom (g i) =
      scale b.J (a ^ 2 : k) (RegularForms.entries R z i)) :
    ∃ H ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ H → ∀ d : LocalData W z I s, ∀ n i,
      Evaluates ((algebraMap k ℂ_[p]).comp D.F.val.toRingHom)
        (fun j => differenceAt d n b.index j / (↑(a ^ 2 : ℕ) : ℂ_[p])) (1 + g i)
        (completion k p (input hv hw d n (.inl (.inr i)))) := by
  have ha' : (a ^ 2 : k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.ne')
  have he := logged_levels (I := I) (z := z) A R hv hw C hs
  rw [Level.near, eventually_comap] at he
  refine ⟨_, he, fun s h d n i => ?_⟩
  let t : Level W z I := ⟨s, d, n⟩
  have ht := (LocalSeries.evaluate_scale ha').mpr (h t rfl i)
  rw [← t.parameters b a]
  apply Evaluates.restrict _ ht
  rw [map_add, map_one, hg, map_add, map_one]

end
end SectionConjecture.LogBound.TorusExpansion
