import SectionConjecture.PartI.IntrinsicDivisor
import SectionConjecture.PartI.PointKummer
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Degree
import Mathlib.Data.ZMod.Basic

/-!
# Principal representatives for divisors modulo an integer

Divisibility of the Jacobian on algebraically closed points identifies the degree
quotient of geometric divisor classes modulo `N` with `ℤ/N` (draft §5, eq:metrogeo).
-/

namespace SectionConjecture.Standard

noncomputable section

open scoped BigOperators

variable {k L : Type} [Field k] [IsAlgClosed k]
  [Field L] [Algebra k L] (hL : IsCurveFunctionField k L)

include hL in
/-- Every place of a curve function field over algebraically closed constants has degree one. -/
theorem degree_eq_one_of_isAlgClosed (P : Place k L) : P.degree = 1 := by
  have : Algebra.EssFiniteType k L := IntermediateField.fg_top_iff.mp hL.fg
  have h : TauCeti.IsFunctionField k L :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hL.trdeg_eq_one
  rw [← Place.degree_tauCetiEquiv (AlgEquiv.refl : L ≃ₐ[k] L) P]
  exact TauCeti.Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ h

include hL in
/-- A curve function field over algebraically closed constants has a rational place. -/
theorem exists_rational_place_of_isAlgClosed : ∃ P : Place k L, P.IsRational := by
  have : Algebra.EssFiniteType k L := IntermediateField.fg_top_iff.mp hL.fg
  have h : TauCeti.IsFunctionField k L :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hL.trdeg_eq_one
  obtain ⟨Q⟩ := TauCeti.Place.nonempty h
  let P := (Place.tauCetiEquiv (AlgEquiv.refl : L ≃ₐ[k] L)).symm Q
  exact ⟨P, degree_eq_one_of_isAlgClosed hL P⟩

variable [CharZero k]

/-- A divisor whose degree is divisible by `N` is congruent to a principal divisor modulo
`N`. The degree-zero component is divisible on the Jacobian, and a rational place accounts
for the degree. -/
theorem exists_principalOfCurve_add_nsmul_of_dvd_deg {N : ℕ} (hN : 0 < N)
    (D : Divisor k L) (hD : (N : ℤ) ∣ D.deg) :
    ∃ (f : Lˣ) (E : Divisor k L), D = Divisor.principalOfCurve hL (f : L) + N • E := by
  obtain ⟨Q, hQ⟩ := exists_rational_place_of_isAlgClosed hL
  obtain ⟨z, hz⟩ := hD
  let T : Divisor k L := Finsupp.single Q z
  have hT : T.deg = z := by
    rw [Divisor.deg_single, show Q.degree = 1 from hQ, Nat.cast_one, mul_one]
  let d : Divisor.degZero k L := ⟨D - N • T, by
    rw [Divisor.mem_degZero_iff, ← Divisor.degHom_apply, map_sub, map_nsmul,
      Divisor.degHom_apply, Divisor.degHom_apply, hz, hT, nsmul_eq_mul, sub_self]⟩
  obtain ⟨J, cl, -, hsurj, hker, -⟩ := PointKummer.exists_abel_map_of_charZero hL hQ
  obtain ⟨y, hy⟩ := SAV.PowAPI.surj J k hN (cl d)
  change N • y = cl d at hy
  obtain ⟨B, hB⟩ := hsurj y
  have hP : (d - N • B).val ∈ Divisor.principals k L :=
    (hker _).mp (by rw [map_sub, map_nsmul, hB, hy, sub_self])
  obtain ⟨f, hf, he⟩ := Divisor.mem_principals_iff.mp hP
  refine ⟨Units.mk0 f hf, T + B.val, ?_⟩
  have hp : (d - N • B).val = Divisor.principalOfCurve hL f := by
    ext P
    exact (he P).trans (Divisor.principalOfCurve_apply hL f P).symm
  change D - N • T - N • B.val = _ at hp
  change D = Divisor.principalOfCurve hL f + N • (T + B.val)
  rw [nsmul_add, ← hp]
  abel

/-- Every finitely supported divisor modulo `N` of total residue zero is the reduction of
the principal divisor of a nonzero function. -/
theorem exists_principalOfCurve_mod_of_sum_eq_zero {N : ℕ} (hN : 0 < N)
    (d : Place k L →₀ ZMod N) (hd : d.sum (fun _ z ↦ z) = 0) :
    ∃ f : Lˣ, ∀ P, ((Divisor.principalOfCurve hL (f : L) P : ℤ) : ZMod N) = d P := by
  have : NeZero N := ⟨hN.ne'⟩
  let D : Divisor k L := d.mapRange (fun z ↦ (z.val : ℤ)) (by simp)
  have hc (P : Place k L) : (D P : ZMod N) = d P := by
    simp [D]
  have hD : (N : ℤ) ∣ D.deg := by
    apply (CharP.intCast_eq_zero_iff (ZMod N) N D.deg).mp
    unfold Divisor.deg
    change ((D.sum fun P z ↦ z * P.degree : ℤ) : ZMod N) = 0
    rw [show (D.sum fun P z ↦ z * P.degree : ℤ) = D.sum (fun _ z ↦ z) by
      exact Finsupp.sum_congr fun P _ ↦ by
        rw [degree_eq_one_of_isAlgClosed hL P, Nat.cast_one, mul_one]]
    change (↑(D.sum fun _ z ↦ z) : ZMod N) = 0
    rw [show (↑(D.sum fun _ z ↦ z) : ZMod N) = D.sum (fun _ z ↦ (z : ZMod N)) from
      map_finsuppSum (Int.castAddHom (ZMod N)) D (fun _ z ↦ z)]
    dsimp only [D]
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hd
  obtain ⟨f, E, hf⟩ := exists_principalOfCurve_add_nsmul_of_dvd_deg hL hN D hD
  refine ⟨f, fun P ↦ ?_⟩
  have hp := congrArg (fun d : Divisor k L ↦ ((d P : ℤ) : ZMod N)) hf
  simpa only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, hc] using hp.symm

end

end SectionConjecture.Standard
