import SectionConjecture.LogBound.PlaneAnchor.GenericScalars
import SectionConjecture.LogBound.PlaneAnchor.NodalDescent
import SectionConjecture.LogBound.PlaneAnchor.PlaneTangent
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Descent of a primitive on the component with its joining line

The affine function on the component is extended by a constant along the
line. All descent is through the original equation, including its line
factor. No smoothness of the plane model at a branch is required.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

variable {k B : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing B] [Algebra k B]

/-- Closed-point tests for the affine image of the curve and the line. -/
structure JoinedChart (f : MvPolynomial (Fin 2) k)
    (π : MvPolynomial (Fin 2) k →ₐ[k] B) : Prop where
  ne : f ≠ 0
  ordinary : ∀ z : Fin 2 → k, eval z f = 0 →
    eval z (pderiv 0 f) = 0 → eval z (pderiv 1 f) = 0 →
    let d := fun i j => eval z (pderiv i (pderiv j f))
    d 1 1 ≠ 0 ∧ d 1 1 * d 0 0 - (d 1 0) ^ 2 ≠ 0
  finite : π.Finite
  equation : π f = 0
  line : ∀ x : k, eval ![x, 0] f = 0
  hit : ∀ z : Fin 2 → k, eval z f = 0 → z 1 ≠ 0 →
    ∃ v : B →ₐ[k] k, ∀ i, v (π (X i)) = z i

/-- The full affine diagram, with the line in its given coordinate. -/
def joinLine (π : MvPolynomial (Fin 2) k →ₐ[k] B) :
    MvPolynomial (Fin 2) k →ₐ[k] B × Polynomial k :=
  π.prod (aeval ![Polynomial.X, 0])

omit [IsAlgClosed k] [CharZero k] in
/-- A point of a product of algebras that is one on the first idempotent
factors through the first projection. -/
private theorem point_fst {C D : Type} [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
    (v : C × D →ₐ[k] k) (hv : v (1, 0) = 1) : ∃ v₁ : C →ₐ[k] k, ∀ t, v t = v₁ t.1 := by
  have h₀ : v (0, 1) = 0 := by
    have hs : v (1, 0) + v (0, 1) = 1 := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact map_one v
    linear_combination hs - hv
  refine ⟨{ toFun := fun a => v (a, 0),
             map_one' := hv,
             map_mul' := fun a b => by rw [← map_mul, Prod.mk_mul_mk, mul_zero],
             map_zero' := map_zero v,
             map_add' := fun a b => by rw [← map_add, Prod.mk_add_mk, add_zero],
             commutes' := fun r => ?_ }, fun t => ?_⟩
  · have e : ((algebraMap k C r, 0) : C × D) = algebraMap k (C × D) r * (1, 0) := by
      ext <;> simp
    change v (algebraMap k C r, 0) = algebraMap k k r
    rw [e, map_mul, AlgHom.commutes, hv, mul_one]
  · have e : t = (t.1, 0) + (0, 1) * (0, t.2) := by ext <;> simp
    change v t = v (t.1, 0)
    rw [e, map_add, map_mul, h₀, zero_mul, add_zero]
    simp

omit [IsAlgClosed k] [CharZero k] in
/-- The same for the second idempotent and the second projection. -/
private theorem point_snd {C D : Type} [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
    (v : C × D →ₐ[k] k) (hv : v (0, 1) = 1) : ∃ v₂ : D →ₐ[k] k, ∀ t, v t = v₂ t.2 := by
  have h₀ : v (1, 0) = 0 := by
    have hs : v (1, 0) + v (0, 1) = 1 := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact map_one v
    linear_combination hs - hv
  refine ⟨{ toFun := fun a => v (0, a),
             map_one' := hv,
             map_mul' := fun a b => by rw [← map_mul, Prod.mk_mul_mk, mul_zero],
             map_zero' := map_zero v,
             map_add' := fun a b => by rw [← map_add, Prod.mk_add_mk, add_zero],
             commutes' := fun r => ?_ }, fun t => ?_⟩
  · have e : ((0, algebraMap k D r) : C × D) = algebraMap k (C × D) r * (0, 1) := by
      ext <;> simp
    change v (0, algebraMap k D r) = algebraMap k k r
    rw [e, map_mul, AlgHom.commutes, hv, mul_one]
  · have e : t = (1, 0) * (t.1, 0) + (0, t.2) := by ext <;> simp
    change v t = v (0, t.2)
    rw [e, map_add, map_mul, h₀, zero_mul, zero_add]
    simp

variable {f : MvPolynomial (Fin 2) k} {π : MvPolynomial (Fin 2) k →ₐ[k] B}
  (h : JoinedChart f π) [IsReduced B] (u : B) (c : k)
  (same : ∀ v w : B →ₐ[k] k, (∀ i, v (π (X i)) = w (π (X i))) → v u = w u)
  (meet : ∀ v : B →ₐ[k] k, v (π (X 1)) = 0 → v u = c)

set_option linter.unusedSectionVars false in
include h same meet in
/-- Present the plane image, including the dimension and fibre tests needed
for descent. A repeated irreducible factor would give a singular point at
which the Hessian has rank at most one. Apply the Nullstellensatz and
`hit` to compute the kernel. Use `ne` and the dimension of the polynomial
ring for the prime test. The product is finite over the image since both
factors are finite over the polynomial ring. Separate its points by the
two complementary idempotents and apply `same` and `meet`. -/
theorem JoinedChart.presentation :
    let j := joinLine π
    RingHom.ker j.rangeRestrict.toRingHom = Ideal.span {f} ∧
    Algebra.FiniteType k j.range ∧ Module.Finite j.range (B × Polynomial k) ∧
    (∀ p : Ideal j.range, p.IsPrime → p.IsMaximal ∨ p ∈ minimalPrimes j.range) ∧
    ∀ v w : B × Polynomial k →ₐ[k] k,
      (∀ a : j.range, v (algebraMap j.range (B × Polynomial k) a) =
        w (algebraMap j.range (B × Polynomial k) a)) →
      v (u, Polynomial.C c) = w (u, Polynomial.C c) := by
  intro j
  have hj (P : MvPolynomial (Fin 2) k) : j P = (π P, aeval ![Polynomial.X, 0] P) := rfl
  -- The restriction to the joining line.
  have eval_line (P : MvPolynomial (Fin 2) k) (x : k) :
      (aeval ![Polynomial.X, 0] P).eval x = eval ![x, 0] P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simp [hP, hQ]
    | mul_X P i hP => fin_cases i <;> simp [hP]
  have line_f : aeval ![Polynomial.X, 0] f = 0 :=
    Polynomial.funext fun x => by rw [eval_line, h.line, Polynomial.eval_zero]
  -- A repeated factor would give a point with a degenerate Hessian.
  have sqfree : Squarefree f := by
    intro g hg
    obtain ⟨e, he⟩ := hg
    by_contra hu
    obtain ⟨m, hm, hgm⟩ := Ideal.exists_le_maximal (Ideal.span {g})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    obtain ⟨z, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hm
    have hz : eval z g = 0 := by
      rw [← aeval_eq_eval]
      exact (mem_vanishingIdeal_singleton_iff z g).mp (hgm (Ideal.mem_span_singleton_self g))
    have f0 : eval z f = 0 := by
      rw [he]
      simp [hz]
    have f1 (i : Fin 2) : eval z (pderiv i f) = 0 := by
      rw [he]
      simp [hz]
    have f2 (i l : Fin 2) : eval z (pderiv i (pderiv l f)) =
        2 * eval z (pderiv i g) * eval z (pderiv l g) * eval z e := by
      rw [he]
      simp only [pderiv_mul, map_add, map_mul, hz, zero_mul, mul_zero, add_zero, zero_add]
      ring
    obtain ⟨-, det⟩ := h.ordinary z f0 (f1 0) (f1 1)
    apply det
    dsimp only
    rw [f2 1 1, f2 0 0, f2 1 0]
    ring
  have radical : (Ideal.span {f}).IsRadical :=
    isRadical_iff_span_singleton.mp sqfree.isRadical
  -- The kernel.
  have mem_ker (P : MvPolynomial (Fin 2) k) :
      P ∈ RingHom.ker j.rangeRestrict.toRingHom ↔
        π P = 0 ∧ aeval ![(Polynomial.X : Polynomial k), 0] P = 0 := by
    rw [RingHom.mem_ker]
    change j.rangeRestrict P = 0 ↔ _
    rw [← Subtype.coe_inj, Subalgebra.coe_zero]
    change j P = 0 ↔ _
    rw [hj]
    exact Prod.mk_eq_zero
  have ker : RingHom.ker j.rangeRestrict.toRingHom = Ideal.span {f} := by
    refine le_antisymm (fun P hP => ?_) ?_
    · rw [mem_ker] at hP
      rw [← radical.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := k),
        mem_vanishingIdeal_iff]
      intro z hz
      rw [aeval_eq_eval]
      have hfz : eval z f = 0 := by
        have := (mem_zeroLocus_iff.mp hz) f (Ideal.mem_span_singleton_self f)
        rwa [aeval_eq_eval] at this
      by_cases h1 : z 1 = 0
      · have hz' : z = ![z 0, 0] := by
          funext i
          fin_cases i <;> simp [h1]
        rw [hz', ← eval_line P (z 0), hP.2, Polynomial.eval_zero]
      · obtain ⟨v, hv⟩ := h.hit z hfz h1
        have hvπ : v.comp π = aeval z :=
          MvPolynomial.algHom_ext fun i => by rw [AlgHom.comp_apply, hv, aeval_X]
        rw [← aeval_eq_eval, ← hvπ, AlgHom.comp_apply, hP.1, map_zero]
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_ker]
      exact ⟨h.equation, line_f⟩
  refine ⟨ker, Algebra.FiniteType.of_surjective j.rangeRestrict j.rangeRestrict_surjective,
    ?_, ?_, ?_⟩
  -- Both factors are finite over the plane.
  · let _ : Algebra (MvPolynomial (Fin 2) k) B := π.toRingHom.toAlgebra
    let _ : Algebra (MvPolynomial (Fin 2) k) (Polynomial k) :=
      (aeval ![Polynomial.X, 0]).toRingHom.toAlgebra
    let _ : Algebra (MvPolynomial (Fin 2) k) j.range := j.rangeRestrict.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin 2) k) B := h.finite
    have : Module.Finite (MvPolynomial (Fin 2) k) (Polynomial k) :=
      RingHom.Finite.of_surjective _ fun p => ⟨Polynomial.aeval (X 0) p, by
        change aeval ![Polynomial.X, 0] (Polynomial.aeval (X 0) p) = p
        rw [← Polynomial.aeval_algHom_apply, aeval_X]
        simp⟩
    have : IsScalarTower (MvPolynomial (Fin 2) k) j.range (B × Polynomial k) :=
      ⟨fun r a t => Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)⟩
    exact Module.Finite.of_restrictScalars_finite (MvPolynomial (Fin 2) k) j.range _
  -- The image is the plane curve, of dimension one.
  · have fmem : j.rangeRestrict.toRingHom f = 0 := by
      rw [← RingHom.mem_ker, ker]
      exact Ideal.mem_span_singleton_self f
    have h0 : Ring.KrullDimLE 0 k := Ring.KrullDimLE.mk₀ fun I hI => by
      rw [Ideal.eq_bot_of_prime I]
      exact Ideal.bot_isMaximal
    have h2 : ringKrullDim (MvPolynomial (Fin 2) k) ≤ 2 := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
      have hk : ringKrullDim k ≤ 0 := by simpa using Ring.krullDimLE_iff.mp h0
      calc ringKrullDim k + (Nat.card (Fin 2) : WithBot ℕ∞)
          ≤ 0 + (Nat.card (Fin 2) : WithBot ℕ∞) := by gcongr
        _ = 2 := by simp
    have hs := (ringKrullDim_succ_le_of_surjective j.rangeRestrict.toRingHom
      j.rangeRestrict_surjective (mem_nonZeroDivisors_of_ne_zero h.ne) fmem).trans h2
    have hle : ringKrullDim j.range ≤ (1 : ℕ) := by
      revert hs
      induction ringKrullDim j.range using WithBot.recBotCoe with
      | bot => exact fun _ => bot_le
      | coe n =>
        intro hs
        rw [← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_ofNat,
          WithBot.coe_le_coe] at hs
        rw [Nat.cast_one, ← WithBot.coe_one, WithBot.coe_le_coe]
        induction n using ENat.recTopCoe with
        | top => exact absurd hs (by decide)
        | coe m =>
          have hm : m + 1 ≤ 2 := by exact_mod_cast hs
          exact_mod_cast (by omega : m ≤ 1)
    have : Ring.KrullDimLE 1 j.range := Ring.krullDimLE_iff.mpr hle
    exact fun p hp => (Ring.krullDimLE_one_iff.mp this p hp).symm
  -- Separate the points of the two factors.
  · intro v w hvw
    have hX (i : Fin 2) : v (j (X i)) = w (j (X i)) := hvw (j.rangeRestrict (X i))
    have hline : (j (X 1)).2 = 0 := by simp [hj]
    have split (v : B × Polynomial k →ₐ[k] k) : v (1, 0) = 1 ∨ v (0, 1) = 1 := by
      have hs : v (1, 0) + v (0, 1) = 1 := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
        exact map_one v
      have hp : v (1, 0) * v (0, 1) = 0 := by
        rw [← map_mul, Prod.mk_mul_mk, mul_zero, zero_mul]
        exact map_zero v
      rcases mul_eq_zero.mp hp with h0 | h0
      · exact .inr (by linear_combination hs - h0)
      · exact .inl (by linear_combination hs - h0)
    have const (v₂ : Polynomial k →ₐ[k] k) : v₂ (Polynomial.C c) = c := by
      rw [← Polynomial.algebraMap_eq]
      exact v₂.commutes c
    rcases split v with hv | hv <;> rcases split w with hw | hw
    · obtain ⟨v₁, ev⟩ := point_fst v hv
      obtain ⟨w₁, ew⟩ := point_fst w hw
      rw [ev, ew]
      exact same v₁ w₁ fun i => ((ev _).symm.trans (hX i)).trans (ew _)
    · obtain ⟨v₁, ev⟩ := point_fst v hv
      obtain ⟨w₂, ew⟩ := point_snd w hw
      rw [ev, ew, const]
      refine meet v₁ ?_
      rw [← map_zero w₂, ← hline]
      exact ((ev _).symm.trans (hX 1)).trans (ew _)
    · obtain ⟨v₂, ev⟩ := point_snd v hv
      obtain ⟨w₁, ew⟩ := point_fst w hw
      rw [ev, ew, const]
      refine (meet w₁ ?_).symm
      rw [← map_zero v₂, ← hline]
      exact ((ew _).symm.trans (hX 1).symm).trans (ev _)
    · obtain ⟨v₂, ev⟩ := point_snd v hv
      obtain ⟨w₂, ew⟩ := point_snd w hw
      rw [ev, ew, const, const]

include h same meet in
/-- The primitive descends through the actual plane equation. -/
theorem JoinedChart.primitive :
    RingHom.ker (joinLine π).rangeRestrict.toRingHom = Ideal.span {f} ∧
    ∃ R, π R = u ∧ (joinLine π R).2 = Polynomial.C c := by
  let j := joinLine π
  obtain ⟨ker, ft, fin, dim, compat⟩ := h.presentation u c same meet
  have inj : Function.Injective (algebraMap j.range (B × Polynomial k)) :=
    Subtype.val_injective
  have : IsReduced j.range := isReduced_of_injective j.range.val Subtype.val_injective
  have tang := plane_tangent f j.rangeRestrict j.rangeRestrict_surjective ker h.ordinary
  obtain ⟨a, ha⟩ := nodal_descent inj dim tang (generic_scalars inj)
    (u, Polynomial.C c) compat
  obtain ⟨R, hR⟩ := j.rangeRestrict_surjective a
  rw [← hR] at ha
  exact ⟨ker, R, congrArg Prod.fst ha.symm, congrArg Prod.snd ha.symm⟩

include h in
/-- Contract a differential equality with the tangent derivation. Work at
each minimal prime of the reduced image of the joined chart. On the fraction
field of that component the tangent derivation is defined by f_y and -f_x.
It extends to a finite field above it by separability. Apply the given
differential equality there. On the joining line use the constant primitive
and P(x,0) = 0. Intersect the primes and use the given kernel equality. -/
theorem JoinedChart.contract (ker : RingHom.ker (joinLine π).rangeRestrict.toRingHom =
    Ideal.span {f}) (P Q R : MvPolynomial (Fin 2) k)
    (line : ∀ x : k, eval ![x, 0] P = 0)
    (const : ∃ b : k, (joinLine π R).2 = Polynomial.C b)
    (diff : KaehlerDifferential.D k B (π R) =
      π P • KaehlerDifferential.D k B (π (X 0)) +
      π Q • KaehlerDifferential.D k B (π (X 1))) :
    f ∣ (pderiv 0 R * pderiv 1 f - pderiv 1 R * pderiv 0 f) -
      (P * pderiv 1 f - Q * pderiv 0 f) := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
