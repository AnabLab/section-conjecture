import SectionConjecture.LogBound.Division.Relift
import SectionConjecture.LogBound.Division.Tower
import SectionConjecture.LogBound.Equations.Common

/-!
# The equation list at every embedding after division

For Lemma 12.2 the list is defined over the original coefficient
field, including the monomial multiples. The same choice works
before and after embedding, for all orders up to the cutoff.
-/

open SAV MvPolynomial Module

namespace SectionConjecture.LogBound.Division

open AV Vertical Equations Clearing

noncomputable section

namespace Tower

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G} {σ ρ : Type} {n h : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R}
  (b : Tower s u) {E : Relations.System k (Slots σ ρ n) h} (H : Forms E.poly)

/-- The equation list, chosen before the centre and the embedding. -/
def equations (r R : ℕ) :=
  Jet.equations R ((b.level r).equations H b.chart (2 ^ r))

/-- Its index type is fixed, independently of the level and point. -/
theorem finite [Finite σ] [Finite ρ] (E : Relations.System k (Slots σ ρ n) h) (R : ℕ) :
    Finite (Jet.Labels (Slots σ ρ n) (Fin b.chart.count ⊕ ↥(E.freeᶜ)) R) :=
  Jet.labels_finite R

variable {r : ℕ} {x y : Tuple O ρ n L}

/-- Vanishing in the original field. -/
theorem vanish (hm : Maps s (2 ^ r) x y) (hb : b.Allowed r x.q) (hy : E.At (y.entries u))
    (R : ℕ) (j) : aeval (x.entries u) (b.equations H r R j) = 0 := by
  have ht : IsUnit (aeval (x.entries u) ((b.level r).bottom ρ)) := by
    rw [Formula.bottom_eval]
    exact (b.unit_iff _ _).mpr hb
  exact Jet.equations_vanish _ (Formula.vanish H b.chart (b.works r) hm ht hy.vanish) j

/-- Compatibility of the whole list, including the monomial factors,
with the coefficient embedding. -/
theorem images (z : Slots σ ρ n → L) (e : L →+* ℂ) (r R d : ℕ) :
    let : Algebra k ℂ := (e.comp (algebraMap k L)).toAlgebra
    Jet.images d e z (b.equations H r R) =
      Jet.Ambient.span d R (e ∘ z) ((b.level r).complex H b.chart (2 ^ r)) := by
  let : Algebra k ℂ := (e.comp (algebraMap k L)).toAlgebra
  unfold Jet.images equations Jet.Ambient.span
  congr 2
  funext j
  rw [Jet.equations, map_mul, map_monomial, map_one]
  rfl

/-- Scalar extension of a tuple preserves the chosen minor. -/
theorem map_minor {M : Type} [Field M] [Algebra k M]
    {y : Tuple O ρ n L} (hy : E.At (y.entries u)) (f : L →ₐ[k] M) :
    E.At ((y.map f).entries u) := by
  rw [Tuple.map_entries]
  constructor
  · intro j
    rw [Function.comp_def, ← comp_aeval_apply, hy.vanish, map_zero]
  · intro j
    rw [Function.comp_def, ← comp_aeval_apply, ne_eq, map_eq_zero_iff f f.injective]
    exact hy.pivot j

/-- The stated bound for the rank deficit, with no further choice
of chart, row list or centre after the embedding is specified. -/
theorem rank [Fintype σ] [Fintype ρ] (hm : Maps s (2 ^ r) x y)
    (hb : b.Allowed r x.q) (hy : E.At (y.entries u))
    (e : L →+* ℂ) (i R : ℕ) (hr : i + 1 ≤ R) :
    finrank ℂ (Jet.Ambient.Space ℂ (Slots σ ρ n) (i + 1)) -
      finrank ℂ (Jet.images (i + 1) e (x.entries u) (b.equations H r R)) ≤
        (i + 1) ^ (h - 1) := by
  let : Algebra k ℂ := (e.comp (algebraMap k L)).toAlgebra
  let f : L →ₐ[k] ℂ := { e with commutes' := fun _ => rfl }
  have ht : IsUnit (aeval ((x.map f).entries u) ((b.level r).bottom ρ)) := by
    rw [Formula.bottom_eval]
    exact (b.unit_iff r (f.comp x.q)).mpr ((b.extension f r _).mpr hb)
  have he := map_minor hy f
  have hh := Formula.rank H b.chart (by positivity) (b.works r) (hm.map f) ht he i R hr
  rw [Tuple.map_entries] at hh
  rw [images]
  exact hh

end Tower

end
end SectionConjecture.LogBound.Division
