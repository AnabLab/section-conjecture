import SectionConjecture.LogBound.GeneratingLine.LineFraction
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Variables

/-! Squarefreeness of multivariate polynomials under extension of a
characteristic-zero coefficient field. -/

set_option autoImplicit false

noncomputable section
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {K L ι : Type} [Field K] [Field L]

/-- A repeated factor after an injective change of coefficient domain is
constant in the polynomial variable. -/
private lemma squarefactor_constant_aux {R S : Type} [CommRing R] [CommRing S] [CharZero K]
    [Algebra R K] [IsFractionRing R K] (f : R →+* S) (hf : Function.Injective f)
    (p : R[X]) (hs : Squarefree (p.map (algebraMap R K)))
    (j : S →+* L) (hj : Function.Injective j)
    (q : S[X]) (hq : q * q ∣ p.map f) : q.natDegree = 0 := by
  let h := j.comp f
  have hh : Function.Injective h := hj.comp hf
  let e : K →+* L := IsFractionRing.lift hh
  have he : e.comp (algebraMap R K) = h :=
    RingHom.ext fun x => IsFractionRing.lift_algebraMap hh x
  have hs' := ((PerfectField.separable_iff_squarefree.mpr hs).map (f := e)).squarefree
  rw [Polynomial.map_map, he] at hs'
  have hd := Polynomial.map_dvd j hq
  rw [Polynomial.map_mul, Polynomial.map_map] at hd
  have hu := natDegree_eq_zero_of_isUnit (hs' _ hd)
  rwa [natDegree_map_eq_of_injective hj] at hu

private lemma squarefactor_constant {R S : Type} [CommRing R] [IsDomain R] [CharZero R]
    [UniqueFactorizationMonoid R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hf : Function.Injective f) (p : R[X]) (hp : Squarefree p)
    (q : S[X]) (hq : q * q ∣ p.map f) : q.natDegree = 0 := by
  let _ : CharZero (FractionRing R) :=
    charZero_of_injective_ringHom (IsFractionRing.injective R _)
  exact squarefactor_constant_aux (K := FractionRing R) (L := FractionRing S)
    f hf p (squarefree_fraction p hp) _ (IsFractionRing.injective S _) q hq

private lemma map_option_equiv (f : K →+* L) (p : MvPolynomial (Option ι) K) :
    MvPolynomial.optionEquivLeft L ι (MvPolynomial.map f p) =
      (MvPolynomial.optionEquivLeft K ι p).map (MvPolynomial.map f) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

/-- The selected variable is arbitrary, so the squarefactor has
degree zero in each variable. -/
private lemma squarefactor_degreeOf [CharZero K] (f : K →+* L)
    (g : MvPolynomial ι K) (hg : Squarefree g) (p : MvPolynomial ι L)
    (hp : p * p ∣ MvPolynomial.map f g) (i : ι) : p.degreeOf i = 0 := by
  classical
  let e := (Equiv.optionSubtypeNe i).symm
  let u := (MvPolynomial.renameEquiv K e).trans (MvPolynomial.optionEquivLeft K _)
  let v := (MvPolynomial.renameEquiv L e).trans (MvPolynomial.optionEquivLeft L _)
  have hg' : Squarefree (u g) := by
    intro y hy
    obtain ⟨r, rfl⟩ := u.surjective y
    rw [← _root_.map_mul, map_dvd_iff] at hy
    exact (hg _ hy).map _
  have he : v (MvPolynomial.map f g) = (u g).map (MvPolynomial.map f) := by
    simp only [v, u, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      ← MvPolynomial.map_rename, map_option_equiv]
  have hd := _root_.map_dvd v hp
  rw [_root_.map_mul, he] at hd
  let _ : CharZero (MvPolynomial {j // j ≠ i} K) :=
    charZero_of_injective_ringHom (MvPolynomial.C_injective _ _)
  rw [MvPolynomial.degreeOf_eq_natDegree]
  exact squarefactor_constant _ (MvPolynomial.map_injective f f.injective) _ hg' _ hd

/-- Extending a field of characteristic zero preserves squarefreeness
of a multivariate polynomial. -/
theorem squarefree_extension [CharZero K] (f : K →+* L) (g : MvPolynomial ι K)
    (hg : Squarefree g) : Squarefree (MvPolynomial.map f g) := by
  intro p hp
  have hvars : p.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
    (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) (squarefactor_degreeOf f g hg p hp i)
  have hconst := MvPolynomial.vars_eq_empty_iff_eq_C.mp hvars
  have hg' : MvPolynomial.map f g ≠ 0 := fun he =>
    hg.ne_zero (MvPolynomial.map_injective f f.injective (he.trans (_root_.map_zero _).symm))
  have hp' := ne_zero_of_dvd_ne_zero hg' ((dvd_mul_right p p).trans hp)
  rw [hconst, Ne, MvPolynomial.C_eq_zero] at hp'
  rw [hconst]
  exact (isUnit_iff_ne_zero.mpr hp').map _

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
