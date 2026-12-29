import SectionConjecture.LogBound.MarkedCharts.ChartDescent
import Mathlib.Algebra.Polynomial.Eval.Subring

/-!
# Descent of the moving neighbourhood

Use the étale neighbourhood of the σ-line with its actual zero section
(trmark 189–209, 226–231). The finitely many functions to keep on the
spread include the zero-section readings of generators of the moving
algebra. This lets the section itself descend.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts
open Polynomial
open scoped TensorProduct

variable {k E T : Type} [Field k] [CharZero k] [CommRing E] [CommRing T] {g : ℕ}
  {f : MvPolynomial (Fin g) k →+* E}

/-- A model of the étale neighbourhood over the rational chart.
Both the structure map and its zero section commute with base change. -/
structure MovingChart (A : RationalChart f) (p : E[X] →+* T) (q : T →+* E) where
  R : Type
  [ring : CommRing R]
  [param : Algebra A.R[X] R]
  etale : Algebra.Etale A.R[X] R
  incl : R →+* T
  inj : Function.Injective incl
  comm : ∀ z : A.R[X], incl (algebraMap A.R[X] R z) = p (z.map A.incl)
  baseChange :
    letI := p.toAlgebra
    letI := (mapRingHom A.incl).toAlgebra
    ∃ e : E[X] ⊗[A.R[X]] R ≃ₐ[E[X]] T,
      ∀ x z, e (x ⊗ₜ[A.R[X]] z) = p x * incl z
  ev : R →+* A.R
  zero : ev.comp (algebraMap A.R[X] R) = evalRingHom 0
  section_eq : A.incl.comp ev = q.comp incl

attribute [instance] MovingChart.ring MovingChart.param

private theorem factors {A B : Type} [CommRing A] [CommRing B]
    (u : A →+* E) (hu : Function.Injective u) (v : B →+* E)
    (h : ∀ x, v x ∈ u.range) : ∃ w : B →+* A, u.comp w = v := by
  let e := RingEquiv.ofBijective u.rangeRestrict
    ⟨fun _ _ he => hu (congrArg Subtype.val he), u.rangeRestrict_surjective⟩
  let j := v.codRestrict u.range h
  refine ⟨e.symm.toRingHom.comp j, ?_⟩
  exact RingHom.ext fun x => congrArg Subtype.val (e.apply_symm_apply (j x))

/-- Descend the étale neighbourhood and its section simultaneously with
the spread, retaining the ground field and finite lists on both rings. -/
theorem exists_movingChart_over [Algebra.IsAlgebraic ℚ k]
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
    (f : MvPolynomial (Fin g) k →+* E) (hf : f.Etale)
    (p : E[X] →+* T) (hp : p.Etale) (q : T →+* E) (he : q.comp p = evalRingHom 0)
    (s : Set E) (hs : s.Finite) (t : Set T) (ht : t.Finite) :
    ∃ (A : RationalChart f) (D : MovingChart A p q),
      F₀ ≤ A.F ∧ s ⊆ Set.range A.incl ∧ t ⊆ Set.range D.incl := by
  classical
  let := p.toAlgebra
  have : Algebra.Etale E[X] T := hp
  obtain ⟨b, hb, v, hv, aux⟩ := descendEtale E[X] t ht
  let a : Set E := ⋃ r ∈ b, (r.coeffs : Set E)
  have ha : a.Finite := hb.biUnion fun _ _ => Finset.finite_toSet _
  obtain ⟨A, hF, hA⟩ := exists_rationalChart_over F₀ f hf (s ∪ a ∪ q '' v)
    ((hs.union ha).union (hv.image q))
  let := (mapRingHom A.incl).toAlgebra
  have : FaithfulSMul A.R[X] E[X] :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (map_injective A.incl A.inj)
  have hb' : b ⊆ Set.range (algebraMap A.R[X] E[X]) := by
    intro r hr
    refine (mem_map_range A.incl).mpr fun n => ?_
    by_cases h : r.coeff n = 0
    · exact ⟨0, by rw [h, map_zero]⟩
    · exact hA (.inl (.inr (Set.mem_iUnion₂.mpr ⟨r, hr, coeff_mem_coeffs h⟩)))
  obtain ⟨B, _, _, hB, i, hi, hit, hi', e, hv'⟩ := aux A.R[X] hb'
  have hq (z : A.R[X]) : q (p (z.map A.incl)) = A.incl (eval 0 z) := by
    change q.comp p _ = _
    rw [he]
    change eval 0 _ = _
    simpa only [map_zero] using eval_map_apply (p := z) A.incl 0
  have hD : ∀ x, (q.comp i) x ∈ A.incl.range :=
    hv' (A.incl.range.comap q) (fun _ hx => hA (.inr ⟨_, hx, rfl⟩))
      (fun z => ⟨_, (hq z).symm⟩)
  obtain ⟨w, hw⟩ := factors A.incl A.inj (q.comp i) hD
  refine ⟨A, ⟨B, hB, i, hi, hi', e, w, ?_, hw⟩, hF, fun _ hx => hA (.inl (.inl hx)), hit⟩
  refine RingHom.ext fun z => A.inj ?_
  change (A.incl.comp w) (algebraMap A.R[X] B z) = A.incl (eval 0 z)
  rw [hw, RingHom.comp_apply, hi']
  exact hq z

/-- Descend the étale neighbourhood and its section simultaneously with
the spread, retaining finite lists on both rings. -/
theorem exists_movingChart [Algebra.IsAlgebraic ℚ k]
    (f : MvPolynomial (Fin g) k →+* E) (hf : f.Etale)
    (p : E[X] →+* T) (hp : p.Etale) (q : T →+* E) (he : q.comp p = evalRingHom 0)
    (s : Set E) (hs : s.Finite) (t : Set T) (ht : t.Finite) :
    ∃ (A : RationalChart f) (D : MovingChart A p q),
      s ⊆ Set.range A.incl ∧ t ⊆ Set.range D.incl := by
  obtain ⟨A, D, _, hA, hD⟩ := exists_movingChart_over ⊥ f hf p hp q he s hs t ht
  exact ⟨A, D, hA, hD⟩

end SectionConjecture.LogBound.MarkedCharts
