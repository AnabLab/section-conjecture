import SectionConjecture.LogBound.MarkedCharts.Coords

/-!
# Taylor expansions with coefficients in any field of characteristic zero

`MarkedCharts.Coords.taylor q` is the Taylor expansion of the chart at an algebraic centre
`q : S.A →+* qbar`. It is the unique ring map to power series whose constant terms are `q` and
which sends `u_i ↦ q(u_i) + X_i` (formal unramifiedness). At a receiver the expansions are compared
over a complete field `W` such as `ℂ_[p]`. This file states the same uniqueness for power series
with coefficients in any field `W` of characteristic zero (`isTaylorAt_unique`). The image of the
algebraic expansion under a coefficient map `σ : qbar →+* W` is the expansion at `σ ∘ q`
(`isTaylorAt_map`).

So any ring map `S.A →+* MvPowerSeries U.V W` with the right constant terms and coordinate values
is the conjugate of an algebraic Taylor expansion. In particular this holds for a re-centred
expansion `rec_d ∘ taylor q_a` once its constant terms are `σ ∘ q_b` (the nearby lift, trmark
l.136–141).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PadicMatch

noncomputable section

open OAI.NumberTheory.Transcendence
open MarkedCharts MvPowerSeries

variable {S : Bottom} (U : Coords S) {W : Type} [Field W] [CharZero W]

/-- `f` is the Taylor expansion at `q` with coefficients in `W`: constant terms `q`, and
`u_i ↦ q(u_i) + X_i`. -/
def IsTaylorAt (q : S.A →+* W) (f : S.A →+* MvPowerSeries U.V W) : Prop :=
  (∀ a, constantCoeff (f a) = q a) ∧ ∀ i, f (U.u i) = C (q (U.u i)) + X i

/-- The base map: polynomials in the coordinates go to the shifted variables. -/
def baseAt (q : S.A →+* W) : MvPolynomial U.V ℚ →+* MvPowerSeries U.V W :=
  MvPolynomial.eval₂Hom (C.comp (algebraMap ℚ W)) fun i => C (q (U.u i)) + X i

theorem comp_aeval_of_isTaylorAt {q : S.A →+* W} {f : S.A →+* MvPowerSeries U.V W}
    (hf : IsTaylorAt U q f) : f.comp (MvPolynomial.aeval U.u).toRingHom = baseAt U q := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · exact RingHom.congr_fun (RingHom.ext_rat ((f.comp (MvPolynomial.aeval U.u).toRingHom).comp
      MvPolynomial.C) ((baseAt U q).comp MvPolynomial.C)) r
  · simp [baseAt, hf.2 i]

omit [CharZero W] in
/-- **Étale uniqueness.** Two ring maps from the chart into a ring that is Hausdorff for an ideal
`I` are equal if they agree on the coordinates and modulo `I`. -/
theorem etale_ext {R : Type*} [CommRing R] (I : Ideal R) (hI : ⨅ n, I ^ n = ⊥)
    {f f' : S.A →+* R} (hu : ∀ i, f (U.u i) = f' (U.u i))
    (hc : ∀ a, Ideal.Quotient.mk I (f a) = Ideal.Quotient.mk I (f' a)) : f = f' := by
  let _ := (MvPolynomial.aeval (R := ℚ) U.u).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial U.V ℚ) S.A := U.etale
  let p : MvPolynomial U.V ℚ →+* R := f.comp (MvPolynomial.aeval U.u).toRingHom
  have hp : f'.comp (MvPolynomial.aeval U.u).toRingHom = p := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_rat ((f'.comp (MvPolynomial.aeval U.u).toRingHom).comp
        MvPolynomial.C) (p.comp MvPolynomial.C)) r
    · simp [p, hu i]
  let _ : Algebra (MvPolynomial U.V ℚ) R := p.toAlgebra
  let g : S.A →ₐ[MvPolynomial U.V ℚ] R := { f with commutes' := fun _ => rfl }
  let g' : S.A →ₐ[MvPolynomial U.V ℚ] R :=
    { f' with commutes' := fun x => RingHom.congr_fun hp x }
  have := Algebra.FormallyUnramified.ext_of_iInf I hI (g₁ := g) (g₂ := g') fun a => hc a
  exact RingHom.ext fun a => AlgHom.congr_fun this a

/-- **Uniqueness of the Taylor expansion** over any field of characteristic zero. -/
theorem isTaylorAt_unique {q : S.A →+* W} {f f' : S.A →+* MvPowerSeries U.V W}
    (hf : IsTaylorAt U q f) (hf' : IsTaylorAt U q f') : f = f' := by
  let _ := (MvPolynomial.aeval (R := ℚ) U.u).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial U.V ℚ) S.A := U.etale
  let _ : Algebra (MvPolynomial U.V ℚ) (MvPowerSeries U.V W) := (baseAt U q).toAlgebra
  let I : Ideal (MvPowerSeries U.V W) := Ideal.span (Set.range X)
  let g : S.A →ₐ[MvPolynomial U.V ℚ] MvPowerSeries U.V W :=
    { f with commutes' := fun p => RingHom.congr_fun (comp_aeval_of_isTaylorAt U hf) p }
  let g' : S.A →ₐ[MvPolynomial U.V ℚ] MvPowerSeries U.V W :=
    { f' with commutes' := fun p => RingHom.congr_fun (comp_aeval_of_isTaylorAt U hf') p }
  have hI : ⨅ i, I ^ i = ⊥ := by
    simpa using (inferInstance : IsHausdorff I (MvPowerSeries U.V W)).iInf_pow_smul
  have := Algebra.FormallyUnramified.ext_of_iInf I hI (g₁ := g) (g₂ := g') fun a => by
    change Ideal.Quotient.mk I (f a) = Ideal.Quotient.mk I (f' a)
    rw [PowerSeriesIdeal.mk_eq_iff, hf.1, hf'.1]
  exact RingHom.ext fun a => AlgHom.congr_fun this a

omit [CharZero W] in
/-- The conjugate of the algebraic Taylor expansion at `q` is the Taylor expansion at `σ ∘ q`. -/
theorem isTaylorAt_map (q : S.A →+* qbar) (σ : qbar →+* W) :
    IsTaylorAt U (σ.comp q) ((MvPowerSeries.map σ).comp (U.taylor q)) := by
  refine ⟨fun a => ?_, fun i => ?_⟩
  · simp [U.constantCoeff_taylor]
  · simp [U.taylor_u, map_C, map_X]

/-- **A Taylor expansion over `W` at a conjugated algebraic centre is the conjugate of the
algebraic expansion.** -/
theorem eq_map_taylor {q : S.A →+* qbar} {σ : qbar →+* W} {f : S.A →+* MvPowerSeries U.V W}
    (hf : IsTaylorAt U (σ.comp q) f) : f = (MvPowerSeries.map σ).comp (U.taylor q) :=
  isTaylorAt_unique U hf (isTaylorAt_map U q σ)

end

end SectionConjecture.LogBound.PadicMatch
