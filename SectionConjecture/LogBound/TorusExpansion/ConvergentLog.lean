import SectionConjecture.LogBound.TorusExpansion.RegularLog
import SectionConjecture.LogBound.TorusExpansion.GraphSamples

/-!
# One branch and one radius at the torsion centre

Trperiod 950–969. Apply the radius estimate for primitives to the
regular differentials of the logarithm on the full scalar chart.
Fix its convergence radius before passing to the coding field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts

open MvPowerSeries OAI.NumberTheory.RankCircuits.EC

/-- The coordinates of the étale chart are expanded at their values
under χ. The primitive may have an arbitrary constant coefficient. -/
def RegularRadius : Prop :=
  ∀ {k E : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    [CommRing E] [Algebra k E] {h : ℕ} (z : Fin h → E) (χ : E →ₐ[k] k)
    (F : E →ₐ[k] MvPowerSeries (Fin h) k),
    (MvPolynomial.eval₂Hom (algebraMap k E) z).Etale →
    (∀ a, constantCoeff (F a) = χ a) →
    (∀ i, F (z i) = C (χ (z i)) + X i) →
    ∀ g : MvPowerSeries (Fin h) k,
      (∀ i, pderiv i g ∈ RegularForms.germs χ F) →
      ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ ψ : k →+* ℂ,
        (World.inf (RingEquiv.refl ℂ)).CoeffBound (fun _ => r) (MvPowerSeries.map ψ g) M

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

/-- Take a single polydisc, also in dimension zero. -/
theorem RegularRadius.common (hr : RegularRadius) {k E : Type} [Field k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] [CommRing E] [Algebra k E] {h : ℕ}
    {z : Fin h → E} {χ : E →ₐ[k] k} {F : E →ₐ[k] MvPowerSeries (Fin h) k}
    (het : (MvPolynomial.eval₂Hom (algebraMap k E) z).Etale)
    (hχ : ∀ a, constantCoeff (F a) = χ a)
    (hF : ∀ i, F (z i) = C (χ (z i)) + X i)
    (log : Fin h → MvPowerSeries (Fin h) k)
    (hd : ∀ j i, pderiv i (log j) ∈ RegularForms.germs χ F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ψ : k →+* ℂ) j, w∞.Converges (fun _ => ε) (MvPowerSeries.map ψ (log j)) := by
  have aux (s : Finset (Fin h)) : ∃ ε : ℝ, 0 < ε ∧ ∀ (ψ : k →+* ℂ) j, j ∈ s →
      w∞.Converges (fun _ => ε) (MvPowerSeries.map ψ (log j)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨ε, hε, hs⟩ := ih
      obtain ⟨r, M, hpos, _, hb⟩ := hr z χ F het hχ hF (log j) (hd j)
      refine ⟨min ε r, lt_min hε hpos, fun ψ i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact (hb ψ).converges.restrict (fun _ => min_le_right ..)
      · exact (hs ψ i h).restrict (fun _ => min_le_left ..)
  obtain ⟨ε, hε, hc⟩ := aux Finset.univ
  exact ⟨ε, hε, fun ψ j => hc ψ j (Finset.mem_univ _)⟩

end SectionConjecture.LogBound.TorusCharts

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open MvPowerSeries Projection.Geometry OAI.NumberTheory.RankCircuits.EC

local notation "w∞" => World.inf (RingEquiv.refl ℂ)
attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} [Finite σ] [Finite ρ] [Finite τ] {h : ℕ}

/-- Pull back on the original chart before descending either block of series. -/
theorem ArcSource.convergent_log (S : ArcSource l u) (radius : RegularRadius)
    {T₀ : l.φ.W.family.B k} {U₁ : ScalarChart (V := l.φ.W.family) T₀ τ}
    (M : U₁.Pullback l.sectionAtZero) (U₀ : M.values.Presentation u)
    (z : ρ → l.T.R) (tor : Fin h ↪ τ) (lie : Fin h ↪ ρ ⊕ Fin P.a)
    (het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U₁.h))
      (fun i => (U₁.y (tor i)).val)).Etale) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ log, S.LogOn M.values z tor lie log ∧
      ∀ (ψ : k →+* ℂ) j, w∞.Converges (fun _ => ε) (MvPowerSeries.map ψ (log j)) := by
  have hd : IsUnit (S.f M.d) := by
    rw [isUnit_iff_constantCoeff, S.inverse.origin]
    exact isUnit_iff_ne_zero.mpr M.regular
  obtain ⟨A₀⟩ := Vertical.Family.law l.sectionAtZero ℂ_[p]
  obtain ⟨F, log, hχ, hF, hg, hlog⟩ := M.regular_log tor het S.inverse hd S.primitive A₀ z
  obtain ⟨ε, hε, hc⟩ := radius.common het hχ hF (log ∘ lie) (fun i => hg (lie i))
  refine ⟨ε, hε, log ∘ lie, ?_, hc⟩
  intro K I R Q B T W hv hw A hA s d c Y ψ n
  obtain ⟨g, w, he, hg, hz⟩ := hA
  exact Y.arc_inputs U₀ S.inverse S.primitive he hg hz tor lie hd (log ∘ lie)
    (fun i => hlog (lie i)) ψ n

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
private theorem etale_reindexed {h n : ℕ} {A : Type} [CommRing A] [Algebra k A] (e : h = n)
    (z : Fin n → A) (he : (MvPolynomial.eval₂Hom (algebraMap k A) z).Etale) :
    (MvPolynomial.eval₂Hom (algebraMap k A) (fun i => z ((finCongr e) i))).Etale := by
  subst n
  exact he

/-- Use the scalar coordinates of the chosen torsion centre in their
native order. Étaleness is supplied by the construction of the spread. -/
theorem ArcSource.centre_convergent (S : ArcSource l u) (radius : RegularRadius)
    {X : ScalarOpen l.φ.W.family}
    {N : ℕ} {K' L' : Type} [Field K'] [Field L']
    [Algebra (MvPolynomial (Fin P.a) X.C.R) K'] [Algebra K' L']
    (C₀ : TorusCharts.Centre (V := l.φ.W) X N K' L')
    (M : C₀.chart.Pullback l.sectionAtZero) (U₀ : M.values.Presentation u)
    (z : ρ → l.T.R) (lie : Fin (2 * P.a) ↪ ρ ⊕ Fin P.a) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ log, S.LogOn M.values z (finCongr (chart_arity P).symm).toEmbedding lie log ∧
      ∀ (ψ : k →+* ℂ) j, w∞.Converges (fun _ => ε) (MvPowerSeries.map ψ (log j)) :=
  S.convergent_log radius M U₀ z (finCongr (chart_arity P).symm).toEmbedding lie
    (etale_reindexed (chart_arity P).symm (fun i => (C₀.chart.y i).val) C₀.chart_etale)

end
end SectionConjecture.LogBound.TorusExpansion
