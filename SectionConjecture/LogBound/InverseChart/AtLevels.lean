import SectionConjecture.LogBound.InverseChart.LocalBounds
import SectionConjecture.LogBound.InverseChart.RootLimit
import SectionConjecture.LogBound.TorusCharts.Equations

/-!
# The group part of the inverse chart at every division level

Trperiod 779–855. Specialize the scaled series over the chosen number
field at the genuine divided parameters. The group generators and the
translated torus entries agree with the corresponding slots of the
actual tuple, on a single neighbourhood for the entire tower.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k} (D : FixedField K I)

omit [CharZero k] in
theorem Level.parameters (t : Level W z I) (b : Parameters l.T.origin u) (a : ℕ) :
    b.input (a ^ 2 : k) t.point =
      fun j => differenceAt t.d t.n b.index j / (↑(a ^ 2 : ℕ) : ℂ_[p]) := by
  funext j
  rw [Parameters.input, map_pow, map_natCast, Nat.cast_pow, differenceAt]
  simp only [Parameters.coord, diff_val, map_sub, AlgHom.commutes]
  rfl

variable [Fintype σ]
  (hv : V.Fits B) (hw : Nested W B) (A : V.Presentation u)
  {b : Parameters l.T.origin u} {f : l.T.R →ₐ[k] b.Series} (hf : b.IsInverse f)

include A in
theorem at_levels (hu : Algebra.adjoin k (Set.range u) = ⊤) (hs : ∀ i, u i ∈ W.ball.s)
    {a : ℕ} (ha : 0 < a) {L : ℝ} {g : σ ⊕ τ → MvPowerSeries b.J D.F}
    (hg : ∀ i, MvPowerSeries.map D.F.val.toRingHom (g i) =
      groupValues u V ((scale b.J (a ^ 2 : k)).comp f) (regular_scale hf V _) i ∧
      Ground.Bounded D.φ 0 (g i) L) :
    ∃ H ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ H → ∀ d : LocalData W z I s, ∀ n i,
      Evaluates ((algebraMap k ℂ_[p]).comp D.F.val.toRingHom)
        (fun j => differenceAt d n b.index j / (↑(a ^ 2 : ℕ) : ℂ_[p])) (g i)
        (completion k p (input hv hw d n (Sum.map Sum.inl id i))) := by
  have ha' : (a ^ 2 : k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.ne')
  have he := group_agreement A hf hu ha'
    (fun i => local_bound D (hg i).1 (hg i).2) (Level.tendsto (z := z) (I := I) hs)
  rw [Level.near, eventually_comap] at he
  refine ⟨_, he, fun s h d n i => ?_⟩
  let t : Level W z I := ⟨s, d, n⟩
  have ht := h t rfl ((local_unit hv hw d n).map (completion k p)) i
  rw [t.parameters] at ht
  have hj := ht.restrict (hg i).1
  cases i with
  | inl j => exact hj
  | inr j =>
    have heq := congrFun (local_completion hv hw d A n) j
    change Evaluates _ _ _ ((completion k p ∘ localValue hv hw d n) j)
    rw [heq]
    exact hj

end
end SectionConjecture.LogBound.InverseChart
