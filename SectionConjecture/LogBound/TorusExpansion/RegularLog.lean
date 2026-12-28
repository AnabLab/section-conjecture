import SectionConjecture.LogBound.RegularForms.GermDerivatives
import SectionConjecture.LogBound.TorusExpansion.ChartLogGerms

/-!
# A regular differential on the actual scalar chart

Trperiod 950–969. Subtract the translating torsion point before
expanding on the scalar chart. This provides a presentation of the
formal logarithm by regular germs, over the very chart where it will
be evaluated. Pullback still gives the primitive used in the tape.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV AV Vertical Vertical.Family Division InverseChart FormalExtension MvPowerSeries

variable {k : Type} [Field k] {G : AbVar k} {n r h : ℕ} {V : Family G n} {O : OriginChart G}
  {σ τ : Type} {u : σ → O.R} {b : Parameters O.origin u} {s : V.Normalized O}
  {T : V.B k} {U : ScalarChart (V := V) T τ}
  {L : Type} [NormedField L] [Algebra k L]

/-- The inverse and the regularity certificates refer to the same
scalar chart. In particular they do not involve the choice of a
coding field or any of the interpolants. -/
theorem ScalarChart.Pullback.regular_log [CharZero k]
    (P : U.Pullback s) (tor : Fin h ↪ τ)
    (het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U.h))
      (fun i => (U.y (tor i)).val)).Etale) {f : O.R →ₐ[k] b.Series}
    (hf : b.IsInverse f) (hd : IsUnit (f P.d)) {e : b.J ⊕ Fin n ≃ Fin r}
    (R : Primitive s e) (A : Law s L) {ρ : Type} (z : ρ → O.R) :
    ∃ (F : Localization.Away U.h →ₐ[k] MvPowerSeries (Fin h) k)
      (log : ρ ⊕ Fin n → MvPowerSeries (Fin h) k),
      (∀ a, constantCoeff (F a) = U.centre a) ∧
      (∀ i, F (U.y (tor i)).val = MvPowerSeries.C (U.centre (U.y (tor i)).val) + X i) ∧
      (∀ j i, pderiv i (log j) ∈ RegularForms.germs U.centre F) ∧
      ∀ j, subst (fun i => P.values.atPoint f hd (tor i) -
        MvPowerSeries.C (P.values.atOrigin (tor i))) (log j) = RegularForms.entries R z j := by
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
  refine ⟨F, R.chartLog z p, hχ, hc, R.chartLog_mem A z hf hF hp
    (fun i j => RegularForms.pderiv_mem_germs het hχ hc i (hp' j)), fun j => ?_⟩
  simp_rw [P.atOrigin]
  exact R.chartLog_section z p hf hp ht hY j

end
end SectionConjecture.LogBound.TorusCharts
