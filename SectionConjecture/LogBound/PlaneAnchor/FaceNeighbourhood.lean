import SectionConjecture.LogBound.PlaneAnchor.PlaneFibre
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Punctured lifts near the entire time-zero face

This file glues local punctured lifts and identifies their polynomial evaluation,
as in C2.14 of the plan on issue #2721 (issue #3560).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport MvPolynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A}

/-- Glue the local punctured lifts near the entire time-zero set.
The resulting point evaluates polynomials by first separating the
time variable from the full face, including all free coordinates. -/
theorem PlaneChart.face_neighbourhood (P : PlaneChart S z F)
    (π : Pass (polyChart S τ).H S.H) (hπ : π.ψ = MvPolynomial.C (σ := τ) (R := S.A))
    {T : Type*} [TopologicalSpace T]
    (d : C(T, (polyChart S τ).H.Pt)) (w : C(T, ℂ))
    (local_lift :
      let b : T → S.H.Pt := π.pt ∘ d
      let G : T → τ → ℂ := fun t j => d t (X j)
      ∀ t₀ : T, w t₀ = 0 →
        ∃ U : Set T, IsOpen U ∧ t₀ ∈ U ∧
          ∃ x : C(↥{t : T | t ∈ U ∧ w t ≠ 0}, P.star.U.H.Pt), ∀ t,
            P.coords (x t) = eval₂Hom (b t.val).toRingHom (splice (G t.val) (w t.val)) ∧
            ∀ s : P.star.U.H.Mark, P.star.U.H.loc s = x t ↔
              P.base.pt (P.star.U.H.loc s) = b t.val ∧
              (∀ j, P.coords (P.star.U.H.loc s) (X (some j)) = G t.val j) ∧
              P.coords (P.star.U.H.loc s) (X none) = w t.val) :
    ∃ U : Set T, IsOpen U ∧ {t | w t = 0} ⊆ U ∧
      ∃ x : C(↥{t : T | t ∈ U ∧ w t ≠ 0}, P.star.U.H.Pt), ∀ t,
        P.coords (x t) = (Polynomial.eval₂RingHom (d t.val).toRingHom (w t.val)).comp
          (MvPolynomial.optionEquivLeft S.A τ).toAlgHom.toRingHom := by
  classical
  let b : T → S.H.Pt := π.pt ∘ d
  let G : T → τ → ℂ := fun t j ↦ d t (X j)
  have lifts := fun t₀ : {t : T // w t = 0} ↦ local_lift t₀.val t₀.property
  choose V hV hv y hy using lifts
  let U : Set T := ⋃ i, V i
  let D := ↥{t : T | t ∈ U ∧ w t ≠ 0}
  let W (i : {t : T // w t = 0}) : Set D := {t | t.val ∈ V i}
  let f (i : {t : T // w t = 0}) : C(W i, P.star.U.H.Pt) :=
    (y i).comp
      ⟨fun t ↦ ⟨t.val.val, t.property, t.val.property.2⟩,
        continuous_subtype_val.subtype_val.subtype_mk _⟩
  have hf (i : {t : T // w t = 0}) (t : W i) :
      P.coords (f i t) =
        eval₂Hom (b t.val.val).toRingHom (splice (G t.val.val) (w t.val.val)) :=
    (hy i _).1
  have agree (i j : {t : T // w t = 0}) (t : D) (hi : t ∈ W i) (hj : t ∈ W j) :
      f i ⟨t, hi⟩ = f j ⟨t, hj⟩ :=
    P.coords_inj ((hf i ⟨t, hi⟩).trans (hf j ⟨t, hj⟩).symm)
  have cover (t : D) : ∃ i, W i ∈ nhds t := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp t.property.1
    exact ⟨i, ((hV i).preimage continuous_subtype_val).mem_nhds hi⟩
  let x : C(D, P.star.U.H.Pt) := ContinuousMap.liftCover W f agree cover
  refine ⟨U, isOpen_iUnion hV, ?_, x, ?_⟩
  · intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hv ⟨t, ht⟩⟩
  · intro t
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp t.property.1
    have hx : x t = f i ⟨t, hi⟩ := ContinuousMap.liftCover_coe ⟨t, hi⟩
    rw [hx, hf]
    let q : MvPolynomial τ S.A →+* ℂ := (d t.val).toRingHom
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun j ↦ ?_)
    · change eval₂ (b t.val).toRingHom (splice (G t.val) (w t.val)) (C a) =
        Polynomial.eval₂ q (w t.val) ((optionEquivLeft S.A τ) (C a))
      rw [eval₂_C, optionEquivLeft_C, Polynomial.eval₂_C]
      change π.pt (d t.val) a = d t.val (C a)
      rw [Hom.pt_apply, hπ]
      rfl
    · change eval₂ (b t.val).toRingHom (splice (G t.val) (w t.val)) (X j) =
        Polynomial.eval₂ q (w t.val) ((optionEquivLeft S.A τ) (X j))
      cases j with
      | none =>
        rw [eval₂_X, optionEquivLeft_X_none, Polynomial.eval₂_X]
        rfl
      | some j =>
        rw [eval₂_X, optionEquivLeft_X_some, Polynomial.eval₂_C]
        rfl

end SectionConjecture.LogBound.PlaneAnchor
