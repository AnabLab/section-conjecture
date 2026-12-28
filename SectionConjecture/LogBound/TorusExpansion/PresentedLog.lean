import SectionConjecture.LogBound.TorusExpansion.ConvergentLog

/-!
# Retaining the presentation of the convergent logarithm

The pullback identity only tests the logarithm on the section.
Keep its actual construction on the full scalar chart for comparing
the transverse partials as well.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV AV Vertical Vertical.Family Division InverseChart FormalExtension MvPowerSeries

variable {k : Type} [Field k] {G : AbVar k} {n r h : ℕ} {V : Family G n} {O : OriginChart G}
  {σ τ : Type} {u : σ → O.R} {b : Parameters O.origin u} {s : V.Normalized O}
  {T : V.B k} {U : ScalarChart (V := V) T τ}
  {L : Type} [NormedField L] [Algebra k L]

set_option maxHeartbeats 400000 in
/-- The inverse and the regularity certificates refer to the same
scalar chart. In particular they do not involve the choice of a
coding field or any of the interpolants. -/
theorem ScalarChart.Pullback.presented_log [CharZero k]
    (P : U.Pullback s) (tor : Fin h ↪ τ)
    (het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U.h))
      (fun i => (U.y (tor i)).val)).Etale) {f : O.R →ₐ[k] b.Series}
    (hf : b.IsInverse f) (hd : IsUnit (f P.d)) {e : b.J ⊕ Fin n ≃ Fin r}
    (R : Primitive s e) (A : Law s L) {ρ : Type} (z : ρ → O.R) :
    ∃ (F : Localization.Away U.h →ₐ[k] MvPowerSeries (Fin h) k)
      (p : Fin r → MvPowerSeries (Fin h) k),
      Presents s e p (V.map F (U.fullPoint - V.map (Algebra.ofId k _) T)) ∧
      (∀ a, constantCoeff (F a) = U.centre a) ∧
      (∀ i, F (U.y (tor i)).val = MvPowerSeries.C (U.centre (U.y (tor i)).val) + X i) ∧
      (∀ j i, pderiv i (R.chartLog z p j) ∈ RegularForms.germs U.centre F) ∧
      ∀ j, subst (fun i => P.values.atPoint f hd (tor i) -
        MvPowerSeries.C (P.values.atOrigin (tor i))) (R.chartLog z p j) = RegularForms.entries R z j := by
  let g := (Fractions.lift P.d f hd).comp P.ψ
  have hg : FormalExtension.centre.comp g = U.centre := by
    dsimp only [g]
    rw [← AlgHom.comp_assoc, TorusCharts.lift_comp]
    simp only [show FormalExtension.centre.comp f = O.origin from AlgHom.ext hf.origin]
    exact P.centre
  obtain ⟨F, hF, hc, ht, hFg⟩ := chart_inverse (fun i => (U.y (tor i)).val) U.centre het g hg
  let Z := U.fullPoint - V.map (Algebra.ofId k (Localization.Away U.h)) T
  have hZ : V.map U.centre Z = 0 := by
    dsimp only [Z]
    rw [map_sub, U.fullPoint_centre, V.comp,
      show U.centre.comp (Algebra.ofId k (Localization.Away U.h)) =
        AlgHom.id k k from AlgHom.ext U.centre.commutes, V.identity, sub_self]
  obtain ⟨p, hp, hp'⟩ := presents_germs (s := s) e hF hZ
  have hY : V.map (substAlgHom (hasSubst_of_constantCoeff_zero ht)) (V.map F Z) =
      V.map f s.val := by
    rw [V.comp, hFg]
    dsimp only [Z, g]
    rw [map_sub, ← V.comp, U.fullPoint_pullback P, V.comp, Fractions.lift_comp,
      V.comp, show ((Fractions.lift P.d f hd).comp P.ψ).comp
        (Algebra.ofId k (Localization.Away U.h)) = Algebra.ofId k b.Series from
          AlgHom.ext ((Fractions.lift P.d f hd).comp P.ψ).commutes,
      translate_at, add_sub_cancel_left]
  have hχ : ∀ a, constantCoeff (F a) = U.centre a := DFunLike.congr_fun hF
  refine ⟨F, p, hp, hχ, hc, R.chartLog_mem A z hf hF hp
    (fun i j => RegularForms.pderiv_mem_germs het hχ hc i (hp' j)), fun j => ?_⟩
  simp_rw [P.atOrigin]
  exact R.chartLog_section z p hf hp ht hY j

end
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

set_option maxHeartbeats 400000 in
/-- The same tuple gives a presentation, the identity on all arcs,
and the convergent branch on the full chart. -/
theorem ArcSource.presented_convergent_log (S : ArcSource l u) (radius : RegularRadius)
    {T₀ : l.φ.W.family.B k} {U₁ : ScalarChart (V := l.φ.W.family) T₀ τ}
    (M : U₁.Pullback l.sectionAtZero) (U₀ : M.values.Presentation u)
    (z : ρ → l.T.R) (tor : Fin h ↪ τ) (lie : Fin h ↪ ρ ⊕ Fin P.a)
    (het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U₁.h))
      (fun i => (U₁.y (tor i)).val)).Etale) :
    ∃ (F : Localization.Away U₁.h →ₐ[k] MvPowerSeries (Fin h) k)
      (a : Fin S.r → MvPowerSeries (Fin h) k),
      FormalExtension.Presents l.sectionAtZero S.order a (l.φ.W.family.map F
        (U₁.fullPoint - l.φ.W.family.map (Algebra.ofId k _) T₀)) ∧
      (∀ x, constantCoeff (F x) = U₁.centre x) ∧
      (∀ i, F (U₁.y (tor i)).val = MvPowerSeries.C (U₁.centre (U₁.y (tor i)).val) + X i) ∧
      ∃ ε : ℝ, 0 < ε ∧
      S.LogOn M.values z tor lie (S.primitive.chartLog z a ∘ lie) ∧
      ∀ (ψ : k →+* ℂ) j, w∞.Converges (fun _ => ε)
        (MvPowerSeries.map ψ (S.primitive.chartLog z a (lie j))) := by
  have hd : IsUnit (S.f M.d) := by
    rw [isUnit_iff_constantCoeff, S.inverse.origin]
    exact isUnit_iff_ne_zero.mpr M.regular
  obtain ⟨A₀⟩ := Vertical.Family.law l.sectionAtZero ℂ_[p]
  obtain ⟨F, a, hp, hχ, hF, hg, hlog⟩ := M.presented_log tor het S.inverse hd S.primitive A₀ z
  let log := S.primitive.chartLog z a
  obtain ⟨ε, hε, hc⟩ := radius.common het hχ hF (log ∘ lie) (fun i => hg (lie i))
  refine ⟨F, a, hp, hχ, hF, ε, hε, ?_, hc⟩
  intro K I R Q B T W hv hw A hA s d c Y ψ n
  obtain ⟨g, w, he, hg, hz⟩ := hA
  exact Y.arc_inputs U₀ S.inverse S.primitive he hg hz tor lie hd (log ∘ lie)
    (fun i => hlog (lie i)) ψ n

end
end SectionConjecture.LogBound.TorusExpansion
