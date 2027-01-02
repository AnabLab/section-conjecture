import SectionConjecture.Phase2.OuterNorm.Nonvanishing
import SectionConjecture.Phase2.OuterNorm.Reduction
import SectionConjecture.Phase2.OuterNorm.SpecialFibre

/-!
# Integrality of the coordinates of a geometric solution

Use the roots of D and one additional point as the sample for the second
quotient. At the roots the first quotient has the same values, and its value
at the additional point is prescribed separately. Thus only one set of
sample points is needed for the two interpolations.
-/

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {q n d : ℕ}

/-- Of the two quotients exactly one vanishes at each exceptional node. -/
private theorem sum_ne_zero {a b : L} {P U H : L[X]} (hq : 2 < q)
    (he : P * U = ((X - C a) * (X - C b)) ^ (q - 2) * H ^ q)
    (ha : U.eval a ≠ 0) (hb : P.eval b ≠ 0) :
    ∀ s, s = a ∨ s = b → (P + U).eval s ≠ 0 := by
  have hz (s : L) (hs : s = a ∨ s = b) : P.eval s * U.eval s = 0 := by
    rw [← eval_mul, he]
    rcases hs with rfl | rfl <;> simp [zero_pow (Nat.sub_pos_of_lt hq).ne']
  rintro s (rfl | rfl)
  · rwa [eval_add, (mul_eq_zero_iff_right ha).mp (hz _ (.inl rfl)), zero_add]
  · rwa [eval_add, (mul_eq_zero_iff_left hb).mp (hz _ (.inr rfl)), add_zero]

/-- All the coordinates are coefficients of one of the five polynomials. -/
private theorem integral_of_decode {x : Var n d → L}
    (hP : (Unknowns.decode x).P₁ ∈ integralPolys k L)
    (hB : (Unknowns.decode x).B ∈ integralPolys k L)
    (hH : (Unknowns.decode x).H₁ ∈ integralPolys k L)
    (he : (Unknowns.decode x).e ∈ integralPolys k L)
    (hc : (Unknowns.decode x).c ∈ integralPolys k L) : ∀ i, IsIntegral k (x i) := by
  intro i
  rw [← Unknowns.coords_decode x]
  rcases i with i | i | i | i | i
  · exact mem_integralPolys.mp hP _
  · exact mem_integralPolys.mp hB _
  · exact mem_integralPolys.mp hH _
  · exact mem_integralPolys.mp he _
  · exact mem_integralPolys.mp hc _

namespace Parameters

/-- Conditions on the parameters and sample points used to test isolation. -/
structure Sampling (s : Parameters k d) : Prop where
  zero : s.u = 0
  distinct : s.a ≠ s.b
  monic : s.D.Monic
  degree : s.D.natDegree = d
  inj : Function.Injective s.v
  avoidA : ∀ i, s.v i ≠ s.a
  avoidB : ∀ i, s.v i ≠ s.b
  nodes : ∀ i, s.v i = s.t ∨ s.D.eval (s.v i) = 0

/-- All solutions of the equations on the chosen open have coordinates
integral over the residue field. The field L can have any transcendence
degree over k. -/
theorem Sampling.integral [IsAlgClosed L] {s : Parameters k d} (hs : s.Sampling)
    (hq : 2 < q) (hn : n = q - 2 + q * d) (x : Var n d → L)
    (hx : ∀ j, (s.map (algebraMap k L)).values q n (Unknowns.decode x) j = 0)
    (ho : let f := Unknowns.decode x
      openValue f.P₁ (f.P₁ + s.D.map (algebraMap k L) * f.B) n
        (algebraMap k L s.a) (algebraMap k L s.b) ≠ 0) :
    ∀ i, IsIntegral k (x i) := by
  classical
  let φ := algebraMap k L
  let f := Unknowns.decode x
  let D := s.D.map φ
  let U := f.P₁ + D * f.B
  have hD : D.natDegree = d :=
    (natDegree_map_eq_of_injective φ.injective s.D).trans hs.degree
  have hd : d ≤ n := (Nat.le_mul_of_pos_left d (show 0 < q by omega)).trans (by omega)
  have hd' : D ∈ integralPolys k L :=
    mem_integralPolys.mpr fun i ↦ by unfold D; rw [coeff_map]; exact isIntegral_algebraMap
  have hf := Unknowns.bounded_decode x
  obtain ⟨hp, hu, ha, hb, hcop⟩ :=
    (openValue_ne_zero_iff hf.degP (hf.degree_quotient hd hD.le)).mp ho
  obtain ⟨hz, hv, ht⟩ := ((s.map φ).values_zero_iff q n f).mp hx
  change f.Vanishes q n (φ s.u) (φ s.a) (φ s.b) D at hz
  rw [hs.zero, map_zero] at hz
  obtain ⟨he, hc, hw⟩ := (f.vanishes_zero_iff hf hq hn
    (φ.injective.ne hs.distinct) hD).mp hz
  let S := Finset.univ.image (φ ∘ s.v)
  have hS : d < S.card := by
    rw [Finset.card_image_of_injective _ (φ.injective.comp hs.inj), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hi (z : L) (hz : z ∈ S) : IsIntegral k z := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact isIntegral_algebraMap
  have hout (z : k) (h : ∀ i, s.v i ≠ z) : φ z ∉ S := by
    intro hz
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hz
    exact h i (φ.injective hi)
  have hU (z : L) (hz : z ∈ S) : IsIntegral k (U.eval z) := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    rw [show U.eval ((φ ∘ s.v) i) = φ (s.w i) from hv i]
    exact isIntegral_algebraMap
  have hP (z : L) (hz : z ∈ S) : IsIntegral k (f.P₁.eval z) ∨ D.eval z = 0 := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    rw [Function.comp_apply]
    rcases hs.nodes i with h | h
    · left
      rw [h, show f.P₁.eval (φ s.t) = φ s.r from ht]
      exact isIntegral_algebraMap
    · right
      rw [show D = s.D.map φ from rfl, eval_map_apply, h, map_zero]
  obtain ⟨hp', hu', hh', hb'⟩ := integral_factors (show 0 < q by omega)
    (a := φ s.a) (b := φ s.b) isIntegral_algebraMap isIntegral_algebraMap
    (hs.monic.map φ) hd' rfl hcop he ha hb (hp.trans hn) (hu.trans hn)
    hS hS (hout _ hs.avoidB) (hout _ hs.avoidA) hi hi hU hP
  obtain ⟨hc', he'⟩ := integral_corrections (show 0 < q by omega)
    (a := φ s.a) (b := φ s.b) isIntegral_algebraMap isIntegral_algebraMap
    (φ.injective.ne hs.distinct) hp' hu' hh' hb' hf.degC hf.degE
    (sum_ne_zero hq he ha hb) hc hw
  exact integral_of_decode hp' hb' hh' he' hc'

end Parameters

end SectionConjecture.Phase2.OuterNorm
