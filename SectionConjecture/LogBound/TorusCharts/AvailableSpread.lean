import SectionConjecture.LogBound.MarkedCharts.VertexDensity
import SectionConjecture.LogBound.TorusCharts.FixedSections

/-!
# A finite request before descending the ordered detector chart

Trmark 155–186. Separate the reference lifts on the original spread.
Include the witnesses and one square root of minus one among the
requested constants. Only their images on the lifted base are needed.
All later paths use the same embedding of the ground field.
-/

set_option autoImplicit false
noncomputable section

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.Centre

open Vertical AV MvPolynomial MarkedCharts

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {n N : ℕ} {V : Universal G n} {U : ScalarOpen V.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
    (B : Centre U N K L) (σ : k →+* ℂ)

/-- A sufficient finite list of extra base functions. In particular
the map from the original spread into the lifted base need not be
surjective. Its specified images must lie on the chosen chart. -/
theorem extra_vertices :
    ∃ s : Set B.ring, s.Finite ∧
    ∀ {E A : Type} [CommRing E] [CommRing A] (base : B.ring →+* E) (incl : A →+* E),
      (ℚ →+* A) → (∀ a ∈ s, base a ∈ Set.range incl) →
      DenseRange (fun a : available base incl => fun x : B.Fibre => σ (x a.val)) := by
  let : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  let read (x : B.Fibre) := σ.comp x.toRingHom
  have inj : Function.Injective read := by
    intro x y h
    exact Sol.ext fun a => σ.injective (RingHom.congr_fun h a)
  let scalar := (algebraMap (Localization.Away B.chart.h) B.ring).comp
    (algebraMap k (Localization.Away B.chart.h))
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < 2 by decide)
  have sq : σ i ^ 2 = Complex.I ^ 2 := by rw [← map_pow, hi, map_neg, map_one, Complex.I_sq]
  have root : ∃ u : k, σ u = Complex.I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
    · exact ⟨i, e⟩
    · exact ⟨-i, by rw [map_neg, e, neg_neg]⟩
  obtain ⟨u, hu⟩ := root
  have eq (x : B.Fibre) : read x (scalar u) = Complex.I := by
    have on : x (scalar u) = u := (x.commutes _).trans (B.chart.centre.commutes u)
    exact (congrArg σ on).trans hu
  obtain ⟨s, hs, h⟩ := dense_extra read inj ⟨_, eq⟩
  refine ⟨s, hs, ?_⟩
  intro E A _ _ base incl rat mem
  exact h (available base incl) (fun a ha => mem a ha)
    (availableRat base incl (scalar.comp (algebraMap ℚ k)) rat)

end SectionConjecture.LogBound.TorusCharts.Centre
