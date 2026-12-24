import SectionConjecture.Phase2.RationalCollar

/-!
# Points of the full preimage of a closed collar

The patching in §3 of *The p-adic section conjecture* (`prop:patching`) splits the local
factors over the algebra of analytic functions on the full preimage of a closed annulus.
Its supremum norm runs over all points of that affinoid, including those where evaluation
of the regular functions has a kernel. `SplitsOnRationalCollar` only bounds the norm by
rank-one valuations of `Ω F`. A monic equation over the Laurent polynomials in the
parameter compares the two bounds.
-/

namespace SectionConjecture.Phase2

open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- A point of the full preimage of the closed collar `|p|^b ≤ |t|^r ≤ |p|^a` in the
patching of §3 (`prop:patching`) of *The p-adic section conjecture*: a nonarchimedean
multiplicative seminorm on the functions regular over the punctured line. It restricts to
the absolute value of `W` on the algebraic constants, normalized by `|p| = 1/p`. Its kernel
need not be trivial. -/
def IsCollarPoint (p : ℕ) (W : ValuationSubring (Ω F)) (D : IntermediateField K₀ (Ω F))
    (t : K₀) (ht : t ≠ 0) (r a b : ℕ) (φ : MulRingSeminorm (collarRing D t)) : Prop :=
  IsNonarchimedean φ ∧
    (∀ (z : collarRing D t) (c : Kbar k F), (z : Ω F) = c → ∀ n : ℤ,
      (φ z ≤ (p : ℝ) ^ n ↔ W.valuation (c : Ω F) ≤ W.valuation (p : Ω F) ^ (-n))) ∧
    (1 / (p : ℝ)) ^ b ≤ φ (collarUnit D t ht : collarRing D t) ^ r ∧
    φ (collarUnit D t ht : collarRing D t) ^ r ≤ (1 / (p : ℝ)) ^ a

/-- Splitting on the closed collar of rational depths `[a/r, b/r]` used in §3
(`prop:patching`) of *The p-adic section conjecture*, tested against every point of its
full preimage. This is the bound satisfied by the supremum norm of the affinoid algebra
on that preimage. -/
def SplitsOnSpectralCollar (p : ℕ) (W : ValuationSubring (Ω F)) (D : IntermediateField K₀ (Ω F))
    (t : K₀) (N : ℕ) {s : ℕ} (e : Fin s → ℕ) : Prop :=
  ∃ ht : t ≠ 0, ∃ r : ℕ, 0 < r ∧
    ∃ a b : ℕ, r * N ≤ a ∧ a < b ∧
      ∀ (C A : Type) [Field C] [CharZero C] [IsAlgClosed C]
        [NormedCommRing A] [CompleteSpace A] [Algebra C A] (f : collarRing D t →+* A),
        (∀ (x : collarRing D t) (n : ℕ),
          (∀ φ : MulRingSeminorm (collarRing D t), IsCollarPoint p W D t ht r a b φ →
            φ x ≤ (1 / (p : ℝ)) ^ n) →
          ‖f x‖ ≤ (1 / (p : ℝ)) ^ n) →
        Nonempty ((∀ i, AdjoinRoot ((X : A[X]) ^ e i -
            Polynomial.C (f (collarUnit D t ht : collarRing D t)))) ≃ₐ[A]
              ((Σ i, rootsOfUnity (e i) C) → A))

/-- **A monic equation with collar bounds on its coefficients**, for the norm test in
the patching of §3 (`prop:patching`) of *The p-adic section conjecture*; see
`blueprint/Phase2.md`, "Remaining gluing step". Let `x` be regular over the punctured line
for `t`, with `|x| ≤ |p|^n` at every rank-one point of the closed collar. Take the minimal
polynomial `Q` of `x` over `k̄(t)`. Its coefficients are Laurent polynomials in `t`, since
`x` is integral over `k̄[t, t⁻¹]`. Prolong the Gauss norms of the two boundary circles to
`Ω F`; they lie in the collar. All conjugates of `x` there have absolute value at most
`|p|^n`, so the coefficient of `X^j` has Gauss norm at most `|p|^(n (deg Q - j))` on both
circles. A Laurent polynomial is bounded at every point of the closed annulus by the larger
of its two boundary Gauss norms, which gives the bound at every collar point.
This needs further decomposition. -/
theorem exists_monic_of_collar_bounds [CharZero k] {p : ℕ} [Fact p.Prime]
    (hF : IsCurveFunctionField k F) {W : ValuationSubring (Ω F)} (hp : (p : Ω F)⁻¹ ∉ W)
    (hr : IsCoatom W) {D : IntermediateField K₀ (Ω F)} {t : K₀} (ht : t ≠ 0)
    (htK : (t : Ω F) ∉ Kbar k F) {r a b : ℕ} (hr0 : 0 < r) (x : collarRing D t) (n : ℕ)
    (hx : ∀ V : ValuationSubring (Ω F), IsCoatom V →
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
      V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r →
      V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a →
      V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ n) :
    ∃ Q : (collarRing D t)[X], Q.Monic ∧ 0 < Q.natDegree ∧ Q.eval x = 0 ∧
      ∀ j < Q.natDegree, ∀ φ : MulRingSeminorm (collarRing D t),
        IsCollarPoint p W D t ht r a b φ →
          φ (Q.coeff j) ≤ (1 / (p : ℝ)) ^ (n * (Q.natDegree - j)) := by
  sorry

/-- A root of a monic polynomial is bounded by `c` at a nonarchimedean multiplicative
seminorm once each coefficient of `X^j` is bounded by `c ^ (deg - j)`. -/
theorem le_of_monic_eval_eq_zero {R : Type*} [CommRing R] {φ : MulRingSeminorm R}
    (hφ : IsNonarchimedean φ) {Q : R[X]} (hQ : Q.Monic) (hd : 0 < Q.natDegree) {x : R}
    (hx : Q.eval x = 0) {c : ℝ} (hc : 0 ≤ c)
    (hcoeff : ∀ j < Q.natDegree, φ (Q.coeff j) ≤ c ^ (Q.natDegree - j)) : φ x ≤ c := by
  by_contra hlt
  rw [not_le] at hlt
  set d := Q.natDegree
  have hsum : x ^ d = -∑ j ∈ Finset.range d, Q.coeff j * x ^ j := by
    have h := hx
    rw [hQ.as_sum, eval_add, eval_finsetSum] at h
    simp only [eval_pow, eval_X, eval_mul, eval_C] at h
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨j, hj, hle⟩ := IsNonarchimedean.finset_image_add_of_nonempty (hna := hφ)
    (g := fun j ↦ Q.coeff j * x ^ j) (hs := Finset.nonempty_range_iff.mpr hd.ne')
  have hjd : j < d := Finset.mem_range.mp hj
  have hx0 : 0 < φ x := hc.trans_lt hlt
  have hlt' : φ (Q.coeff j * x ^ j) < φ x ^ d := by
    rw [map_mul, map_pow]
    calc φ (Q.coeff j) * φ x ^ j ≤ c ^ (d - j) * φ x ^ j :=
          mul_le_mul_of_nonneg_right (hcoeff j hjd) (pow_nonneg hx0.le _)
      _ < φ x ^ (d - j) * φ x ^ j :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hc (by omega)) (pow_pos hx0 _)
      _ = φ x ^ d := by rw [← pow_add, Nat.sub_add_cancel hjd.le]
  have h := congrArg φ hsum
  rw [map_pow, map_neg_eq_map] at h
  exact not_lt_of_ge (h.le.trans hle) hlt'

/-- **The norm test at points with a kernel**, for the patching in §3 (`prop:patching`) of
*The p-adic section conjecture*. A bound `|x| ≤ |p|^n` at all rank-one points of the closed
collar holds at every point of its full preimage. The monic equation of
`exists_monic_of_collar_bounds` rules out a larger value. -/
theorem collarPoint_le_of_valuation_bounds [CharZero k] {p : ℕ} [Fact p.Prime]
    (hF : IsCurveFunctionField k F) {W : ValuationSubring (Ω F)} (hp : (p : Ω F)⁻¹ ∉ W)
    (hr : IsCoatom W) {D : IntermediateField K₀ (Ω F)} {t : K₀} (ht : t ≠ 0)
    (htK : (t : Ω F) ∉ Kbar k F) {r a b : ℕ} (hr0 : 0 < r) (x : collarRing D t) (n : ℕ)
    (hx : ∀ V : ValuationSubring (Ω F), IsCoatom V →
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
      V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r →
      V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a →
      V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ n)
    (φ : MulRingSeminorm (collarRing D t)) (hφ : IsCollarPoint p W D t ht r a b φ) :
    φ x ≤ (1 / (p : ℝ)) ^ n := by
  obtain ⟨Q, hQ, hd, hQx, hcoeff⟩ := exists_monic_of_collar_bounds hF hp hr ht htK hr0 x n hx
  refine le_of_monic_eval_eq_zero hφ.1 hQ hd hQx (by positivity) fun j hj ↦ ?_
  rw [← pow_mul]
  exact hcoeff j hj φ hφ

/-- The rank-one norm test of `SplitsOnRationalCollar` implies the test at all points
of the full preimage of the collar, as used in §3 (`prop:patching`). -/
theorem SplitsOnRationalCollar.toSpectral [CharZero k] {p N s : ℕ} [Fact p.Prime]
    {W : ValuationSubring (Ω F)} {D : IntermediateField K₀ (Ω F)} {t : K₀} {e : Fin s → ℕ}
    (h : SplitsOnRationalCollar p W D t N e) (hF : IsCurveFunctionField k F)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (htK : (t : Ω F) ∉ Kbar k F) :
    SplitsOnSpectralCollar p W D t N e := by
  obtain ⟨ht, r, hr0, a, b, ha, hab, hs⟩ := h
  refine ⟨ht, r, hr0, a, b, ha, hab, fun C A _ _ _ _ _ _ f hnorm ↦ hs C A f ?_⟩
  exact fun x n hx ↦ hnorm x n fun φ hφ ↦
    collarPoint_le_of_valuation_bounds hF hp hr ht htK hr0 x n hx φ hφ

end SectionConjecture.Phase2
