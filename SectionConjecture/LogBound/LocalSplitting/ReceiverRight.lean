import SectionConjecture.LogBound.LocalSplitting.ReceiverArc

/-!
# The independent argument at the new centre

Trperiod 982–1013. The comparison of the two expansions fixes the
ground field. The entire Taylor expansion on the perturbation chart
uses only the independent variables, so its point stays fixed too.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MovingGates Specialize PadicMatch
open scoped Classical

variable {k R I A J K : Type} [CommRing k] [CommRing R]
  [Fintype A] [Fintype J] {qa qb : R →+* qbar}
  {D : Axes J} {E E' : IntermediateField ℚ qbar}
  [NormedField K] (σ : qbar →+* K) (z : A → K)

section

variable {Y Z : Type} [Fintype Y] [Fintype Z] [Algebra (MvPolynomial I k) R]
  {η : I → Option Y} {η' : I → Option Z}
  (l : Lift k qa η) (l' : Lift k qb η')
  (u : Axes.Inputs (D.right A) E Y) (v : Axes.Inputs D E' Z)

/-- The identity on the chart ring preserves the coefficient embedding. -/
theorem same_ground (h : ∀ a, spec σ z (l.read u a) = up σ (l'.read v a)) :
    ground (k := k) I qa = ground I qb := by
  refine RingHom.ext fun x => σ.injective ?_
  have hc := h (algebraMap (MvPolynomial I k) R (MvPolynomial.C x))
  rw [l.read_ground, l'.read_ground, spec_C, up_C] at hc
  exact HahnSeries.C_injective hc

/-- In the tower of algebras, both points agree on every element of the base. -/
theorem same_base [Algebra k R] [IsScalarTower k (MvPolynomial I k) R]
    (h : ∀ a, spec σ z (l.read u a) = up σ (l'.read v a)) :
    qa.comp (algebraMap k R) = qb.comp (algebraMap k R) := by
  rw [IsScalarTower.algebraMap_eq k (MvPolynomial I k) R]
  exact same_ground σ z l l' u v h

end

variable {X B : Type} [Fintype I] [Fintype X] [CommRing B]
  [Algebra (MvPolynomial (X ⊕ I) k) R] [Algebra (MvPolynomial I k) B]
  (l : Lift k qa (some : X ⊕ I → Option (X ⊕ I)))
  {η : X ⊕ I → Option I} (l' : Lift k qb η)
  (u : Axes.Inputs (D.right A) E (X ⊕ I)) (v : Axes.Inputs D E' I)
  (d : B →+* R)
  (hd : ∀ x, d (algebraMap (MvPolynomial I k) B (MvPolynomial.C x)) =
    algebraMap (MvPolynomial (X ⊕ I) k) R (MvPolynomial.C x))
  (hc : ∀ i : I, d (coord k B i) = coord k R (Sum.inr i : X ⊕ I))
  (hu : ∀ i, u.val (Sum.inr i) =
    rename (Function.Embedding.inr : J ↪ A ⊕ J) (v.val i))

include hd hc hu in
/-- Before specialization the independent subchart is exactly its
own Taylor expansion, with no powers of the time or error variables. -/
theorem read_right [Algebra.FormallyUnramified (MvPolynomial I k) B]
    (b : Lift k (qa.comp d) (some : I → Option I)) :
    (l.read u).comp d =
      (rename (Function.Embedding.inr : J ↪ A ⊕ J)).comp (b.read v) := by
  let ι : J ↪ A ⊕ J := Function.Embedding.inr
  refine puiseux_ext_of (R₀ := MvPolynomial I k) (fun x => l.read_nonneg u (d x))
    (fun x => ?_) ?_ (fun x => ?_)
  · change ∀ a ∈ (rename ι (b.read v x)).support, 0 ≤ a
    rw [support_rename]
    rintro _ ⟨a, ha, rfl⟩
    exact (pad_nonneg ι _).mpr (b.read_nonneg v x a ha)
  · refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · change l.read u (d (algebraMap (MvPolynomial I k) B (MvPolynomial.C x))) =
        rename ι (b.read v (algebraMap (MvPolynomial I k) B (MvPolynomial.C x)))
      rw [hd, l.read_ground, b.read_ground, rename_C]
      exact congrArg HahnSeries.C (congrArg qa (hd x).symm)
    · change l.read u (d (coord k B i)) = rename ι (b.read v (coord k B i))
      rw [hc, l.read_coord, b.read_coord, Option.elim_some, Option.elim_some,
        map_add, rename_C, RingHom.comp_apply, hc, hu]
  · change (l.read u (d x)).coeff 0 = (rename ι (b.read v x)).coeff 0
    have h := coeff_rename ι (b.read v x) 0
    rw [map_zero, b.read_constant] at h
    rw [l.read_constant, h]
    rfl

include hd hc hu in
/-- Taking constant terms after specialization fixes the point on
every function of the independent chart. -/
theorem same_right [Algebra.Etale (MvPolynomial I k) B]
    (h : ∀ a, spec σ z (l.read u a) = up σ (l'.read v a)) :
    qa.comp d = qb.comp d := by
  obtain ⟨b⟩ := exists_lift (k := k) (qa.comp d) (some : I → Option I)
  refine RingHom.ext fun x => σ.injective ?_
  have he := h (d x)
  have hr := RingHom.congr_fun (read_right l u v d hd hc hu b) x
  simp only [RingHom.comp_apply] at hr
  rw [hr, spec_rename_inr] at he
  have h₀ := congrArg (fun f : Puiseux J K => f.coeff 0) he
  simpa only [coeff_up, b.read_constant, l'.read_constant, RingHom.comp_apply] using h₀

section

variable [Algebra k B] [Algebra k R] [IsScalarTower k (MvPolynomial I k) B]
  [IsScalarTower k (MvPolynomial (X ⊕ I) k) R] [Algebra.Etale (MvPolynomial I k) B]
  (j : B →ₐ[k] R) (hj : ∀ i : I, j (coord k B i) = coord k R (Sum.inr i : X ⊕ I))

include hj hu in
/-- Algebra-map form for an independent chart in the full ring. -/
theorem same_right_algebra (h : ∀ a, spec σ z (l.read u a) = up σ (l'.read v a)) :
    qa.comp j.toRingHom = qb.comp j.toRingHom := by
  refine same_right σ z l l' u v j.toRingHom ?_ hj hu h
  intro x
  change j (algebraMap (MvPolynomial I k) B (algebraMap k (MvPolynomial I k) x)) =
    algebraMap (MvPolynomial (X ⊕ I) k) R (algebraMap k (MvPolynomial (X ⊕ I) k) x)
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, j.commutes]

open Radial Ground

variable {F V H : Type} [Field F] {ψ : F →+* qbar} {ω : Emb qbar}
  {p : Nat.Primes} {b : ℕ} (U : Rule ψ ω p b) [Fintype H] {a : ℕ} {M L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart ψ V H a M L) (y : H → Small ψ ω U.t b)

include hj in
/-- For the corrected arc the right arguments are the common powers
by construction, independently of the truncation or root orders. -/
theorem same_right_arc (hE : ∀ x, ψ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+)
    (t : A) (r : X → A) (n : ℕ) (slot : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ D.free)
    (E' : IntermediateField ℚ qbar) :
    let u₀ := Axes.arc U w c P y E eA e t r n slot δ hE hd
    let v₀ := Axes.common E' e δ hd
    (∀ a, spec σ z (l.read u₀ a) = up σ (l'.read v₀ a)) →
    qa.comp j.toRingHom = qb.comp j.toRingHom := by
  intro u₀ v₀ h
  refine same_right_algebra σ z l l' u₀ v₀ ?_ j hj h
  intro i
  exact (rename_power Function.Embedding.inr (Sum.elim eA e) (δ i)).symm

end

end SectionConjecture.LogBound.LocalSplitting.Receiver
