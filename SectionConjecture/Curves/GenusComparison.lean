import SectionConjecture.Curves.TauCetiPlaces
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Comparing genus and separating points over arbitrary constant fields

The Abel test of draft Lemma 9.3 (`lem:fibre`) requires point separation
over finite extensions of the p-adics. We use Riemann's theorem over
the given constant field.
-/

noncomputable section

namespace SectionConjecture

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- The genus used in the Abel test of draft Lemma 9.3 (`lem:fibre`) agrees with
TauCeti's genus. Reindexing the places preserves both degree and the Riemann–Roch space. -/
theorem genus_eq_tauCeti : genus K F = TauCeti.genus K F := by
  let e := Place.tauCetiEquiv (AlgEquiv.refl : F ≃ₐ[K] F)
  rw [genus, TauCeti.genus, sSup_range]
  refine (Finsupp.equivCongrLeft e).iSup_congr fun (D : Divisor K F) => ?_
  have hdeg : TauCeti.Divisor.degree (Finsupp.equivMapDomain e D) = D.deg := by
    simp only [TauCeti.Divisor.degree_apply, Finsupp.sum_equivMapDomain, e,
      Place.degree_tauCetiEquiv, Divisor.deg]
  have hspace : TauCeti.riemannRochSpace (Finsupp.equivMapDomain e D) = D.space := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hx]
    change _ ↔ x = 0 ∨ ∀ P : Place K F, -D P ≤ P.ord x
    rw [or_iff_right hx]
    symm
    refine e.forall_congr fun P => ?_
    have hord : (e P).ord x = P.ord x := Place.ord_tauCetiEquiv AlgEquiv.refl P x
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff, Finsupp.equivMapDomain_apply,
      Equiv.symm_apply_apply, hord]
  rw [Finsupp.equivCongrLeft_apply, hdeg, TauCeti.Divisor.dim_def, hspace, Divisor.ell]

variable {K F}

/-- A single simple pole at a rational place forces genus zero. This is the obstruction
to a principal difference of distinct points in draft Corollary 9.4 (`cor:full`). -/
theorem genus_eq_zero_of_single_simple_pole (hF : IsCurveFunctionField K F)
    {Q : Place K F} (hQ : Q.IsRational) {u : F} (hu : Q.ord u = -1)
    (hu' : ∀ R : Place K F, R ≠ Q → 0 ≤ R.ord u) : genus K F = 0 := by
  have : Algebra.EssFiniteType K F := IntermediateField.fg_top_iff.mp hF.fg
  have hFF : TauCeti.IsFunctionField K F :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hF.trdeg_eq_one
  have hex : IsIntegrallyClosedIn K F :=
    isIntegrallyClosedIn_iff.mpr ⟨(algebraMap K F).injective,
      fun {x} hx => hF.algClosed x hx.isAlgebraic⟩
  let e := Place.tauCetiEquiv (AlgEquiv.refl : F ≃ₐ[K] F)
  have hord (R : Place K F) : (e R).ord u = R.ord u :=
    Place.ord_tauCetiEquiv AlgEquiv.refl R u
  have hpole : (e Q).ord u = -1 := (hord Q).trans hu
  have hreg : ∀ R : TauCeti.Place K F, R ≠ e Q → 0 ≤ R.ord u := by
    rw [← e.forall_congr_right]
    simpa only [e.injective.ne_iff, hord] using hu'
  have ht := (e Q).transcendental_of_ord_ne_zero (f := u) (by omega)
  let z := Units.mk0 u ht.ne_zero
  have hdeg : TauCeti.Divisor.degree (TauCeti.Divisor.poles hFF z) = 1 := by
    rw [TauCeti.Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hFF
        (z := z) (n := 1) hpole hreg,
      Nat.cast_one, one_smul, TauCeti.Divisor.degree_ofPoint, Place.degree_tauCetiEquiv, hQ,
      Nat.cast_one]
  -- At m = max(c, 0), compare Riemann's equality with the m + 1 independent powers of u.
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_dim_eq_degree_add_one_sub_genus hFF hex
  have hm : TauCeti.Divisor.degree (c.toNat • TauCeti.Divisor.poles hFF z) = c.toNat := by
    rw [map_nsmul, hdeg, nsmul_eq_mul, mul_one]
  have heq := hc _ ((Int.self_le_toNat c).trans_eq hm.symm)
  rw [hm] at heq
  have hlow := TauCeti.Divisor.succ_le_dim_nsmul_poles hFF z ht c.toNat
  rw [genus_eq_tauCeti]
  omega

open scoped Classical in
/-- The Abel test of draft Lemma 9.3 (`lem:fibre`) and Corollary 9.4 (`cor:full`).
In positive genus, a principal difference `P - Q` with `Q` rational forces `P = Q`.
This applies in particular over finite extensions of the p-adics. -/
theorem Place.eq_of_principal_difference (hF : IsCurveFunctionField K F)
    (hg : genus K F ≠ 0) {P Q : Place K F} (hQ : Q.IsRational) {u : F}
    (hu : ∀ R : Place K F, R.ord u = (if R = P then 1 else 0) - (if R = Q then 1 else 0)) :
    P = Q := by
  by_contra hPQ
  refine hg (genus_eq_zero_of_single_simple_pole hF hQ (u := u) ?_ fun R hR => ?_)
  · simp [hu, Ne.symm hPQ]
  · rw [hu, ite_eq_right hR]
    split <;> omega

end SectionConjecture
