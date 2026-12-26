import SectionConjecture.LogBound.TorusCharts.SpreadRoot

/-!
# Simultaneous finite étale spread of the generic data

Trmark 95–119. After one more principal shrink the specified functions
are regular on a finite free étale cover. We keep the embedding into the
generic field, so identities between regular functions can be tested there.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts.Spread

noncomputable section

open Polynomial

variable {R : Type} [CommRing R]

/-- A monogenic finite étale model over a principal subopen of `D(h)`,
with its embedding into the specified field extension of `K`. -/
structure Model (h : R) (K L : Type) [Field K] [Field L] [Algebra R K] [Algebra K L] where
  b : R
  ne : b ≠ 0
  p : (Localization.Away (h * b))[X]
  monic : p.Monic
  sep : p.Separable
  degree : p.natDegree = Module.finrank K L
  e : AdjoinRoot p →+* L
  injective : Function.Injective e
  base : ∀ r : R, e (algebraMap (Localization.Away (h * b)) _
    (algebraMap R _ r)) = algebraMap K L (algebraMap R K r)
  fractions : ∀ y : L, ∃ u v, y = e u / e v

namespace Model

variable {h : R} {K L : Type} [Field K] [Field L] [Algebra R K] [Algebra K L]
  (M : Model h K L)

/-- The coordinate ring of the spread. -/
abbrev ring := AdjoinRoot M.p

theorem domain : IsDomain M.ring := Function.Injective.isDomain M.e M.injective

theorem finite : Module.Finite (Localization.Away (h * M.b)) M.ring :=
  M.monic.finite_adjoinRoot

theorem free : Module.Free (Localization.Away (h * M.b)) M.ring :=
  M.monic.free_adjoinRoot

theorem etale : Algebra.Etale (Localization.Away (h * M.b)) M.ring :=
  Spread.etale M.monic M.sep

/-- The embedding identifies the generic field with the field of fractions. -/
theorem isFractionRing : letI := M.e.toAlgebra; IsFractionRing M.ring L := by
  let := M.e.toAlgebra
  have : FaithfulSMul M.ring L := (faithfulSMul_iff_algebraMap_injective _ _).mpr M.injective
  exact IsFractionRing.of_field _ _ M.fractions

/-- Inverting a nonzero marked function in the generic data makes
its regular representative a unit everywhere on the cover. -/
theorem unit {y : L} (hy : y ≠ 0) (ha : y ∈ Set.range M.e) (hb : y⁻¹ ∈ Set.range M.e) :
    ∃ a : M.ringˣ, M.e a = y := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have h : a * b = 1 := M.injective (by rw [map_mul, ha, hb, mul_inv_cancel₀ hy, map_one])
  exact ⟨⟨a, b, h, (mul_comm b a).trans h⟩, ha⟩

end Model

variable [IsDomain R] {L : Type} [Field L]

/-- Spread the finite separable extension, a finite family of functions
and all the inverses of its nonzero members on one principal open. -/
theorem model {h : R} (hh : h ≠ 0) (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (s : Set L) (hs : s.Finite) :
    ∃ M : Model h K L, s ⊆ Set.range M.e ∧ ∀ y ∈ s, y ≠ 0 → ∃ a : M.ringˣ, M.e a = y := by
  let t := s ∪ (fun y => y⁻¹) '' s
  have ht : t.Finite := hs.union (hs.image _)
  obtain ⟨b, hb, f, hf, he, x, p, hx, ep, hm, hsep, hreg⟩ := polynomial hh K t ht
  obtain ⟨e, hi, ha, _, hq⟩ := embed f hf hm x ep
  have hd : p.natDegree = Module.finrank K L := by
    rw [← natDegree_map_eq_of_injective hf, ep]
    exact (Field.primitive_element_iff_minpoly_natDegree_eq K x).mp hx
  let M : Model h K L := ⟨b, hb, p, hm, hsep, hd, e, hi, fun r => by rw [ha, he], fun y => by
    obtain ⟨u, r, _, hy⟩ := fraction f he x hx e ha hq y
    exact ⟨u, _, hy⟩⟩
  have hall : t ⊆ Set.range M.e := by
    intro y hy
    obtain ⟨q, eq⟩ := hreg y hy
    exact ⟨AdjoinRoot.mk p q, (hq q).trans eq⟩
  exact ⟨M, fun _ hy => hall (.inl hy), fun y hy hn =>
    M.unit hn (hall (.inl hy)) (hall (.inr ⟨y, hy, rfl⟩))⟩

end
end SectionConjecture.LogBound.TorusCharts.Spread
