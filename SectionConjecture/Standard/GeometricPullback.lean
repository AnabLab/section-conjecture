import SectionConjecture.Standard.GeometricDivisor
import SectionConjecture.Ported.WeilCurves.Hurwitz.Different

/-!
# Principal representatives after finite pullback

Pullback of a divisor multiplies its degree by the degree of the field extension. A finite
layer whose degree is a multiple of `N` therefore gives a principal representative for
the pullback of every divisor modulo `N` (draft §5, eq:metrogeo).
-/

namespace SectionConjecture.Standard

noncomputable section

variable {k E M : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Field E] [Field M] [Algebra k E] [Algebra k M] [Algebra E M]
  [IsScalarTower k E M] [FiniteDimensional E M]

/-- Pulling a divisor modulo `N` back to a finite layer of degree divisible by `N` gives the
divisor of a nonzero function modulo `N`. The coefficient at a prolongation is multiplied by
the order of an embedded uniformizer. -/
theorem exists_ord_eq_conorm_mod_of_dvd_finrank
    (hE : IsCurveFunctionField k E) (hM : IsCurveFunctionField k M) {N : ℕ} (hN : 0 < N)
    (hdeg : N ∣ Module.finrank E M) (d : Place k E →₀ ZMod N) :
    ∃ f : Mˣ, ∀ (P : Place k E) (Q : Place k M),
      Q.valuationSubring.comap (algebraMap E M) = P.valuationSubring →
      ∀ u : E, P.ord u = 1 →
        (Q.ord (f : M) : ZMod N) = (Q.ord (algebraMap E M u) : ZMod N) * d P := by
  let : WeilCurves.FunctionField.IsFunctionField k E := hE.isFunctionField
  let : WeilCurves.FunctionField.IsFunctionField k M := hM.isFunctionField
  have : NeZero N := ⟨hN.ne'⟩
  let D : Divisor k E := d.mapRange (fun z ↦ (z.val : ℤ)) (by simp)
  have hD (P : Place k E) : (D P : ZMod N) = d P := by simp [D]
  obtain ⟨B, hB⟩ := Divisor.toWC_surjective (WeilCurves.FunctionField.conormOf M D.toWC)
  have hBdeg : (N : ℤ) ∣ B.deg := by
    rw [← Divisor.deg_toWC B, hB, WeilCurves.FunctionField.deg_conormOf]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hdeg) _
  obtain ⟨f, G, hf⟩ := exists_principalOfCurve_add_nsmul_of_dvd_deg hM hN B hBdeg
  refine ⟨f, fun P Q hQ u hu ↦ ?_⟩
  have hres : Q.toWC.restrict (K := E) = P.toWC :=
    WeilCurves.FunctionField.Place.ext hQ
  have hr : WeilCurves.FunctionField.ramIndex E Q.toWC = Q.ord (algebraMap E M u) := by
    rw [← Place.ord_toWC Q, WeilCurves.FunctionField.ord_algebraMap_eq_ramIndex_mul,
      hres, Place.ord_toWC, hu, mul_one]
  have hcoeff : B Q = Q.ord (algebraMap E M u) * D P := by
    rw [← Divisor.toWC_apply B Q, hB, WeilCurves.FunctionField.conormOf_apply,
      hres, hr, Divisor.toWC_apply]
  have hq : (B Q : ZMod N) = (Q.ord (f : M) : ZMod N) := by
    have hh := congrArg (fun b : Divisor k M ↦ (b Q : ZMod N)) hf
    simpa only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, Divisor.principalOfCurve_apply]
      using hh
  rw [← hq, hcoeff, Int.cast_mul, hD]

/-- In an unramified layer of degree divisible by `N`, a divisor modulo `N` has a principal
representative with the same coefficient at every prolongation. -/
theorem exists_ord_eq_mod_of_dvd_finrank
    (hE : IsCurveFunctionField k E) (hM : IsCurveFunctionField k M) {N : ℕ} (hN : 0 < N)
    (hdeg : N ∣ Module.finrank E M)
    (hunram : ∀ (P : Place k E) (Q : Place k M),
      Q.valuationSubring.comap (algebraMap E M) = P.valuationSubring →
      ∀ u : Eˣ, Q.ord (algebraMap E M (u : E)) = P.ord (u : E))
    (d : Place k E →₀ ZMod N) :
    ∃ f : Mˣ, ∀ (P : Place k E) (Q : Place k M),
      Q.valuationSubring.comap (algebraMap E M) = P.valuationSubring →
      (Q.ord (f : M) : ZMod N) = d P := by
  obtain ⟨f, hf⟩ := exists_ord_eq_conorm_mod_of_dvd_finrank hE hM hN hdeg d
  refine ⟨f, fun P Q hQ ↦ ?_⟩
  obtain ⟨u, hu0, hu⟩ := P.exists_ord_one_ne_zero
  have h := hunram P Q hQ (Units.mk0 u hu0)
  change Q.ord (algebraMap E M u) = P.ord u at h
  rw [hf P Q hQ u hu, h, hu, Int.cast_one, one_mul]

end

end SectionConjecture.Standard
