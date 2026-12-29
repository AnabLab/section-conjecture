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

/-- Restriction to the joining line commutes with the first partial derivative. -/
private theorem line_pderiv {k : Type} [Field k] (H : MvPolynomial (Fin 2) k) :
    aeval ![Polynomial.X, (0 : Polynomial k)] (pderiv 0 H) =
      Polynomial.derivative (aeval ![Polynomial.X, (0 : Polynomial k)] H) := by
  induction H using MvPolynomial.induction_on with
  | C z => simp
  | add P Q e f => simp only [map_add, e, f]
  | mul_X P i e =>
    fin_cases i
    · simp [pderiv_X, Polynomial.derivative_mul, e]
      ring
    · simp [pderiv_X, e]

/-- Values of the restriction to the joining line. -/
private theorem line_eval {k : Type} [Field k] (H : MvPolynomial (Fin 2) k) (x : k) :
    (aeval ![Polynomial.X, (0 : Polynomial k)] H).eval x = eval ![x, 0] H := by
  induction H using MvPolynomial.induction_on with
  | C z => simp
  | add P Q e f => simp [e, f]
  | mul_X P i e => fin_cases i <;> simp [e]

/-- On the joining line the contracted difference vanishes: `f` and `P` vanish there and
the primitive is constant. -/
private theorem line_vanish {k : Type} [Field k] [Infinite k] {f P Q R : MvPolynomial (Fin 2) k}
    (hf : ∀ x : k, eval ![x, 0] f = 0) (hP : ∀ x : k, eval ![x, 0] P = 0) {b : k}
    (hR : aeval ![Polynomial.X, (0 : Polynomial k)] R = Polynomial.C b) :
    aeval ![Polynomial.X, (0 : Polynomial k)] ((pderiv 0 R * pderiv 1 f -
      pderiv 1 R * pderiv 0 f) - (P * pderiv 1 f - Q * pderiv 0 f)) = 0 := by
  have h0 : ∀ H : MvPolynomial (Fin 2) k, (∀ x : k, eval ![x, 0] H = 0) →
      aeval ![Polynomial.X, (0 : Polynomial k)] H = 0 := fun H hH =>
    Polynomial.funext fun x => by rw [line_eval, hH, Polynomial.eval_zero]
  have hfx : aeval ![Polynomial.X, (0 : Polynomial k)] (pderiv 0 f) = 0 := by
    rw [line_pderiv, h0 f hf, Polynomial.derivative_zero]
  have hRx : aeval ![Polynomial.X, (0 : Polynomial k)] (pderiv 0 R) = 0 := by
    rw [line_pderiv, hR, Polynomial.derivative_C]
  simp only [map_sub, map_mul, hfx, hRx, h0 P hP]
  ring

/-- The chain rule for a derivation after an algebra map out of the plane. -/
private theorem chain_rule {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
    (δ : Derivation k E E) (θ : MvPolynomial (Fin 2) k →ₐ[k] E) (H : MvPolynomial (Fin 2) k) :
    δ (θ H) = θ (pderiv 0 H) * δ (θ (X 0)) + θ (pderiv 1 H) * δ (θ (X 1)) := by
  induction H using MvPolynomial.induction_on with
  | C z => simp
  | add P Q e f => simp only [map_add, e, f]; ring
  | mul_X P i e =>
    rw [map_mul, Derivation.leibniz, e, smul_eq_mul, smul_eq_mul]
    fin_cases i <;> simp [pderiv_X] <;> ring

/-- A relation between Kähler differentials holds for every derivation of a target. -/
private theorem derivation_transfer {k B E : Type} [CommRing k] [CommRing B] [Algebra k B]
    [CommRing E] [Algebra k E] (ψ : B →ₐ[k] E) (δ : Derivation k E E) {a b c u v : B}
    (h : KaehlerDifferential.D k B a =
      b • KaehlerDifferential.D k B u + c • KaehlerDifferential.D k B v) :
    δ (ψ a) = ψ b * δ (ψ u) + ψ c * δ (ψ v) := by
  let : Algebra B E := ψ.toRingHom.toAlgebra
  have : IsScalarTower k B E := IsScalarTower.of_algebraMap_eq fun x => (ψ.commutes x).symm
  have e := congrArg (δ.compAlgebraMap B).liftKaehlerDifferential h
  simp only [map_add, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.compAlgebraMap_apply, Algebra.smul_def] at e
  exact e

/-- Derivations extend along formally étale algebras. -/
private theorem extend_etale {k A L : Type} [CommRing k] [CommRing A] [CommRing L]
    [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L] [Algebra.FormallyEtale A L]
    (D : Derivation k A A) :
    ∃ D' : Derivation k L L, ∀ a, D' (algebraMap A L a) = algebraMap A L (D a) := by
  let F := ((Algebra.linearMap A L).compDer D).liftKaehlerDifferential.liftBaseChange L
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A L
  refine ⟨(F.comp e.symm.toLinearMap).compDer (KaehlerDifferential.D k L), fun a => ?_⟩
  change F (e.symm (KaehlerDifferential.D k L (algebraMap A L a))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [F]

/-- An element of a minimal prime over a radical ideal is moved into the ideal by an element
outside the prime. The proof follows that of `Ideal.iUnion_minimalPrimes`. -/
private theorem exists_mul_mem_of_isRadical {R : Type} [CommRing R] {I p : Ideal R}
    (hI : I.IsRadical) (hp : p ∈ I.minimalPrimes) {x : R} (hx : x ∈ p) :
    ∃ s ∉ p, s * x ∈ I := by
  have := hp.1.1
  have h : p.map (algebraMap R (Localization.AtPrime p)) ≤
      (I.map (algebraMap R (Localization.AtPrime p))).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro q ⟨hq', hq⟩
    obtain ⟨h₁, h₂⟩ := ((IsLocalization.AtPrime.orderIsoOfPrime _ p) ⟨q, hq⟩).2
    rw [Ideal.map_le_iff_le_comap] at hq' ⊢
    exact hp.2 ⟨h₁, hq'⟩ h₂
  obtain ⟨n, hn⟩ := h (Ideal.mem_map_of_mem _ hx)
  rw [IsLocalization.mem_map_algebraMap_iff (M := p.primeCompl)] at hn
  obtain ⟨⟨a, b⟩, hn⟩ := hn
  rw [← map_pow, ← map_mul, IsLocalization.eq_iff_exists p.primeCompl] at hn
  obtain ⟨t, ht⟩ := hn
  refine ⟨t * b, (t * b).2, hI ⟨n + 1, ?_⟩⟩
  simp only at ht
  have : (t.1 * b.1 * x) ^ (n + 1) = (t.1 ^ n * b.1 ^ n * x) * (t.1 * a) := by
    rw [← ht]
    ring
  rw [this]
  exact I.mul_mem_left _ (I.mul_mem_left _ a.2)

/-- A derivation preserving a radical ideal preserves its minimal primes. -/
private theorem derivation_mem_minimal {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) {I p : Ideal R} (hI : I.IsRadical) (hDI : ∀ a ∈ I, D a ∈ I)
    (hp : p ∈ I.minimalPrimes) {x : R} (hx : x ∈ p) : D x ∈ p := by
  obtain ⟨s, hs, hsx⟩ := exists_mul_mem_of_isRadical hI hp hx
  have h1 : D (s * x) ∈ p := hp.1.2 (hDI _ hsx)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h3 : s * D x ∈ p := by simpa using p.sub_mem h1 (p.mul_mem_right (D s) hx)
  exact (hp.1.1.mem_or_mem h3).resolve_left hs

/-- An integral extension of domains maps to the algebraic closure of the fraction field of the
base, which carries a derivation extending a given one, by separability in characteristic
zero. -/
private theorem exists_component_field {k R S : Type} [Field k] [CharZero k] [CommRing R]
    [IsDomain R] [Algebra k R] [CommRing S] [IsDomain S] [Algebra k S] (φ : R →ₐ[k] S)
    (inj : Function.Injective φ) (int : φ.toRingHom.IsIntegral) (D : Derivation k R R) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (θ : R →ₐ[k] E) (ψ : S →ₐ[k] E)
      (δ : Derivation k E E), Function.Injective θ ∧ (∀ r, ψ (φ r) = θ r) ∧
        ∀ r, δ (θ r) = θ (D r) := by
  let K := FractionRing R
  let E := AlgebraicClosure K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.FormallyEtale R K :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  obtain ⟨DK, hDK⟩ := extend_etale (L := K) D
  have : Algebra.FormallyEtale K E := Algebra.FormallyEtale.of_isSeparable K E
  obtain ⟨DE, hDE⟩ := extend_etale (L := E) DK
  let : Algebra R S := φ.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have : Algebra.IsIntegral R S := ⟨int⟩
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  have injE : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective R K)
  have : Module.IsTorsionFree R E := Module.isTorsionFree_iff_algebraMap_injective.mpr injE
  let ψ : S →ₐ[R] E := IsAlgClosed.lift
  refine ⟨E, inferInstance, inferInstance, IsScalarTower.toAlgHom k R E, ψ.restrictScalars k, DE,
    injE, fun r => ψ.commutes r, fun r => ?_⟩
  simp only [IsScalarTower.coe_toAlgHom']
  rw [IsScalarTower.algebraMap_apply R K E, hDE, hDK, ← IsScalarTower.algebraMap_apply]

/-- On a component of the plane image coming from a prime of `B`, contract with the tangent
derivation `f_y ∂_x - f_x ∂_y`, which preserves the component. -/
private theorem mem_component {k B : Type} [Field k] [CharZero k] [CommRing B] [Algebra k B]
    {f : MvPolynomial (Fin 2) k} {π : MvPolynomial (Fin 2) k →ₐ[k] B} (hfin : π.Finite)
    (rad : (Ideal.span {f}).IsRadical) (p : Ideal B) [p.IsPrime]
    (hp : p.comap π ∈ (Ideal.span {f}).minimalPrimes) {P Q R : MvPolynomial (Fin 2) k}
    (diff : KaehlerDifferential.D k B (π R) =
      π P • KaehlerDifferential.D k B (π (X 0)) + π Q • KaehlerDifferential.D k B (π (X 1))) :
    (pderiv 0 R * pderiv 1 f - pderiv 1 R * pderiv 0 f) - (P * pderiv 1 f - Q * pderiv 0 f) ∈
      p.comap π := by
  let D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
    pderiv 1 f • pderiv 0 - pderiv 0 f • pderiv 1
  have hD : ∀ a, D a = pderiv 1 f * pderiv 0 a - pderiv 0 f * pderiv 1 a := fun a => by
    simp [D]
  have hDI : ∀ a ∈ Ideal.span {f}, D a ∈ Ideal.span {f} := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have hDf : D f = 0 := by rw [hD]; ring
    rw [Derivation.leibniz, hDf, smul_zero, zero_add, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f)
  have hd : ∀ a, Ideal.Quotient.mkₐ k (p.comap π) a = 0 →
      Ideal.Quotient.mkₐ k (p.comap π) (D a) = 0 := by
    intro a ha
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at ha ⊢
    exact derivation_mem_minimal D rad hDI hp ha
  let D0 := Derivation.liftOfSurjective (Ideal.Quotient.mkₐ_surjective k (p.comap π)) hd
  have hD0 : ∀ a, D0 (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (D a) := fun a =>
    Derivation.liftOfSurjective_apply _ hd a
  let φ := Ideal.quotientMapₐ p π (le_refl (p.comap π))
  have inj : Function.Injective φ := Ideal.quotientMap_injective
  have int : φ.toRingHom.IsIntegral :=
    RingHom.IsIntegral.quotient π.toRingHom (RingHom.Finite.to_isIntegral hfin)
  obtain ⟨E, _, _, θ, ψ, δ, hθ, hψ, hδ⟩ := exists_component_field φ inj int D0
  let Θ := θ.comp (Ideal.Quotient.mkₐ k (p.comap π))
  let Ψ := ψ.comp (Ideal.Quotient.mkₐ k p)
  have hΨ : ∀ a, Ψ (π a) = Θ a := fun a => hψ (Ideal.Quotient.mk _ a)
  have hΘ : ∀ a, δ (Θ a) = Θ (D a) := fun a => by
    change δ (θ (Ideal.Quotient.mk _ a)) = θ (Ideal.Quotient.mk _ (D a))
    rw [hδ, hD0]
  have h0 : δ (Θ (X 0)) = Θ (pderiv 1 f) := by rw [hΘ, hD]; simp [pderiv_X]
  have h1 : δ (Θ (X 1)) = -Θ (pderiv 0 f) := by rw [hΘ, hD]; simp [pderiv_X]
  have chain := chain_rule δ Θ R
  have tr := derivation_transfer Ψ δ diff
  simp only [hΨ] at tr
  rw [h0, h1] at chain tr
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply hθ
  rw [map_zero]
  change Θ _ = 0
  simp only [map_sub, map_mul]
  linear_combination tr - chain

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
  obtain ⟨b, hb⟩ := const
  have kerj : RingHom.ker (joinLine π).toRingHom = Ideal.span {f} := by
    rw [← ker]
    ext a
    simp only [RingHom.mem_ker]
    exact ⟨fun ha => Subtype.ext ha, fun ha => congrArg Subtype.val ha⟩
  have rad : (Ideal.span {f}).IsRadical := by
    rw [← kerj]
    rintro a ⟨n, hn⟩
    rw [RingHom.mem_ker, map_pow] at hn
    exact RingHom.mem_ker.mpr (IsReduced.eq_zero _ ⟨n, hn⟩)
  rw [← Ideal.mem_span_singleton]
  apply rad
  rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
  intro q hq
  rw [← kerj] at hq
  obtain ⟨M, hM, -, rfl⟩ :=
    Ideal.exists_comap_eq_of_mem_minimalPrimes (I := ⊥) (joinLine π).toRingHom q hq
  rcases (Ideal.ideal_prod_prime M).mp hM with ⟨p, hp, rfl⟩ | ⟨r, -, rfl⟩
  · have e : Ideal.comap (joinLine π).toRingHom (p.prod ⊤) = p.comap π := by
      ext a
      simp [joinLine, Ideal.mem_prod]
    rw [e] at hq ⊢
    rw [kerj] at hq
    exact mem_component h.finite rad p hq diff
  · rw [Ideal.mem_comap, Ideal.mem_prod]
    refine ⟨trivial, ?_⟩
    have hb' : aeval ![Polynomial.X, (0 : Polynomial k)] R = Polynomial.C b := hb
    rw [show ((joinLine π).toRingHom _).2 = aeval ![Polynomial.X, (0 : Polynomial k)] _ from rfl,
      line_vanish h.line line hb']
    exact r.zero_mem

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
