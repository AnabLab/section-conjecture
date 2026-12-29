import SectionConjecture.LogBound.InverseChart.Regular

/-!
# Regular germs in the chosen formal chart

Trperiod 779–815. Realize regular functions as fractions whose
denominators are nonzero at the origin. This subalgebra is closed
under division by a member with nonzero constant coefficient.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

noncomputable section

open InverseChart MvPowerSeries

variable {k R J : Type} [Field k] [CommRing R] [Algebra k R]
  (q : R →ₐ[k] k) (f : R →ₐ[k] MvPowerSeries J k)

/-- Series represented by a regular function at the origin. -/
def germs : Subalgebra k (MvPowerSeries J k) where
  carrier := {x | ∃ r : Regular q, f r.den * x = f r.num}
  algebraMap_mem' a := ⟨⟨algebraMap k R a, 1, by simp⟩, by simp⟩
  zero_mem' := ⟨⟨0, 1, by simp⟩, by simp⟩
  one_mem' := ⟨⟨1, 1, by simp⟩, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨⟨a.num * b.den + a.den * b.num, a.den * b.den, by
      rw [map_mul]; exact mul_ne_zero a.nz b.nz⟩, ?_⟩
    simp only [map_mul, map_add, ← ha, ← hb]
    ring
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨⟨a.num * b.num, a.den * b.den, by
      rw [map_mul]; exact mul_ne_zero a.nz b.nz⟩, ?_⟩
    simp only [map_mul, ← ha, ← hb]
    ring

theorem image (x : R) : f x ∈ germs q f := ⟨⟨x, 1, by simp⟩, by simp⟩

variable {q f}

theorem divide {x y z : MvPowerSeries J k}
    (hf : ∀ a, constantCoeff (f a) = q a) (hx : x ∈ germs q f) (hz : z ∈ germs q f)
    (hu : IsUnit x) (he : x * y = z) : y ∈ germs q f := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hz
  have hn : q a.num ≠ 0 := by
    rw [← hf, ← ha, map_mul, hf]
    exact mul_ne_zero a.nz (isUnit_iff_constantCoeff.mp hu).ne_zero
  refine ⟨⟨a.den * b.num, a.num * b.den, by
    rw [map_mul]; exact mul_ne_zero hn b.nz⟩, ?_⟩
  simp only [map_mul, ← ha, ← hb, ← he]
  ring

end
end SectionConjecture.LogBound.RegularForms
