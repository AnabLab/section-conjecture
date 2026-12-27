import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Quotient.Operations
import OAI.NumberTheory.Transcendence.AffineSol

/-!
# Interpolation at all lifts of the fixed centre

Trmark 95–119, 178–186. On an affine spread above a rational point
of the base, prescribe a value at each distinct lift. Over the
algebraically closed ground field of the tower, these are all the
primes of the fibre. In particular checking avoidance on the given
values suffices for the principal shrink below the cover.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts.CentreFibre

noncomputable section

open OAI.NumberTheory.Transcendence

variable {k S E : Type} [Field k] [CommRing S] [Algebra k S]
  [CommRing E] [Algebra S E] {u : S →ₐ[k] k}

private def constMap (k S E : Type) [Field k] [CommRing S] [Algebra k S]
    [CommRing E] [Algebra S E] : k →+* E :=
  (algebraMap S E).comp (algebraMap k S)

private theorem on_const (x : Sol u.toRingHom E) (a : k) :
    x (constMap k S E a) = a :=
  (x.commutes _).trans (u.commutes a)

/-- Each rational point of the fibre is determined by its kernel. -/
theorem ker_injective : Function.Injective (fun x : Sol u.toRingHom E => RingHom.ker x) := by
  intro x y h
  apply Sol.ext
  intro a
  have hx : a - constMap k S E (x a) ∈ RingHom.ker x := by
    rw [RingHom.mem_ker, map_sub, on_const, sub_self]
  change RingHom.ker x = RingHom.ker y at h
  rw [h, RingHom.mem_ker, map_sub, on_const, sub_eq_zero] at hx
  exact hx.symm

/-- Finite algebras suffice. No global choice of a basis over the
base or of a numbering of the lifts is required. -/
theorem finite (u : S →ₐ[k] k) (E : Type) [CommRing E] [Algebra S E] [Module.Finite S E] :
    Finite (Sol u.toRingHom E) := by
  let := u.toRingHom.toAlgebra
  exact Finite.of_equiv (E →ₐ[S] k) Sol.equivAlgHom.symm

/-- Regular interpolation on the spread, simultaneously at all
lifts of the centre. -/
theorem interpolate [Module.Finite S E] (v : Sol u.toRingHom E → k) :
    ∃ a : E, ∀ x : Sol u.toRingHom E, x a = v x := by
  have := finite u E
  have hm (x : Sol u.toRingHom E) : (RingHom.ker x).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective x fun a => ⟨_, on_const x a⟩
  let J (x : Sol u.toRingHom E) := RingHom.ker x
  have hc : Pairwise (Function.onFun IsCoprime J) :=
    fun _ _ h => Ideal.isCoprime_of_isMaximal (ker_injective.ne h)
  obtain ⟨a, ha⟩ := Ideal.pi_quotient_surjective hc fun x =>
    Ideal.Quotient.mk (J x) (constMap k S E (v x))
  refine ⟨a, fun x => ?_⟩
  have h : a - constMap k S E (v x) ∈ RingHom.ker x := Ideal.Quotient.eq.mp (ha x)
  rwa [RingHom.mem_ker, map_sub, on_const, sub_eq_zero] at h

/-- A prime over the centre arises from a geometric lift, even
for an integral algebra with nilpotents. -/
theorem exists_lift [IsAlgClosed k] [Algebra.IsIntegral S E]
    (Q : Ideal E) [Q.IsPrime] (hQ : Q.under S = RingHom.ker u) :
    ∃ x : Sol u.toRingHom E, RingHom.ker x = Q := by
  let p := Ideal.Quotient.mk Q
  let := (p.comp (constMap k S E)).toAlgebra
  have h : (algebraMap k (E ⧸ Q)).comp u.toRingHom = p.comp (algebraMap S E) := by
    ext a
    change p (algebraMap S E (algebraMap k S (u a))) = p (algebraMap S E a)
    rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_under S, hQ, RingHom.mem_ker,
      map_sub, u.commutes]
    exact sub_self (u a)
  have : Algebra.IsIntegral k (E ⧸ Q) := by
    constructor
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact IsIntegral.map_of_comp_eq _ _ h (Algebra.IsIntegral.isIntegral a)
  let f : (E ⧸ Q) →ₐ[k] k := IsAlgClosed.lift
  have hmax : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := S) Q (by
      rw [hQ]
      exact RingHom.ker_isMaximal_of_surjective u fun x => ⟨_, u.commutes x⟩)
  let x : Sol u.toRingHom E := ⟨f.toRingHom.comp p, fun s => by
    change f (p (algebraMap S E s)) = u s
    rw [← RingHom.comp_apply, ← h, RingHom.comp_apply, f.commutes]
    rfl⟩
  refine ⟨x, (hmax.eq_of_le (RingHom.ker_isPrime x).ne_top ?_).symm⟩
  intro a ha
  change f (p a) = 0
  rw [show p a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- Avoidance at all primes over the original centre is equivalent
to the test on the values at the lifts. -/
theorem avoid_iff [IsAlgClosed k] [Algebra.IsIntegral S E] (u : S →ₐ[k] k)
    {ι : Type} (g : ι → E) :
    (∀ Q : Ideal E, Q.IsPrime → Q.under S = RingHom.ker u → ∀ i, g i ∉ Q) ↔
      ∀ x : Sol u.toRingHom E, ∀ i, x (g i) ≠ 0 := by
  constructor
  · intro good x
    apply good _ (RingHom.ker_isPrime x)
    ext a
    rw [Ideal.mem_under, RingHom.mem_ker, RingHom.mem_ker, Sol.commutes]
    rfl
  · intro good Q hQ he
    obtain ⟨x, rfl⟩ := exists_lift Q he
    exact good x

end
end SectionConjecture.LogBound.TorusCharts.CentreFibre
