import SectionConjecture.LogBound.Complexity.Uniform
import Mathlib.RingTheory.Algebraic.Integral

/-!
# One number field and one denominator for the constants

In Lemma 12.2 the leaf bound controls denominators without a
factor for the number of monomials. It suffices to clear each
constant from the fixed finite set once per leaf. The result
is uniform in both the division level and the cutoff.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Complexity

noncomputable section

variable {k σ : Type} [Field k] {S : Set k}

/-- The coefficients after multiplying by a to the leaf bound
belong to every subring containing a and all the cleared constants. -/
theorem Built.subring {w : σ → ℕ} {p : MvPolynomial σ k} {N m : ℕ}
    (h : Built S w p N m) (U : Subring k) {a : k} (ha : a ∈ U)
    (hs : ∀ x ∈ S, a * x ∈ U) (d : σ →₀ ℕ) : a ^ N * AddMonoidAlgebra.coeff p d ∈ U := by
  classical
  induction h generalizing d with
  | const hx =>
    rw [pow_one, MvPolynomial.coeff_C d]
    split
    · exact hs _ hx
    · rw [mul_zero]; exact U.zero_mem
  | var i =>
    rw [pow_one, MvPolynomial.coeff_X i d]
    split
    · rwa [mul_one]
    · rw [mul_zero]; exact U.zero_mem
  | add _ _ hi hj =>
    rw [pow_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
    apply U.add_mem
    · rw [mul_right_comm]
      exact U.mul_mem (hi d) (U.pow_mem ha _)
    · rw [mul_assoc]
      exact U.mul_mem (U.pow_mem ha _) (hj d)
  | mul _ _ hi hj =>
    rw [pow_add, MvPolynomial.coeff_mul _ _ d, Finset.mul_sum]
    apply U.sum_mem
    intro t _
    rw [mul_mul_mul_comm]
    exact U.mul_mem (hi t.1) (hj t.2)
  | @increase p n N m m' _ hn _ ih =>
    have he : a ^ N = a ^ (N - n) * a ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]
    rw [he, mul_assoc]
    exact U.mul_mem (U.pow_mem ha _) (ih d)

/-- A fixed finite extension and one positive integral denominator
clearing all the constants in S. -/
structure Ground (S : Set k) [CharZero k] where
  field : IntermediateField ℚ k
  finite : FiniteDimensional ℚ field
  contains : S ⊆ field
  den : ℕ
  pos : 0 < den
  integral : ∀ x ∈ S, IsIntegral ℤ ((den : k) * x)

namespace Ground

variable [CharZero k]

/-- Choose a common denominator before the level and jet orders. -/
theorem exists_for [Algebra.IsAlgebraic ℚ k] (hS : S.Finite) : Nonempty (Ground S) := by
  have : Finite S := hS.to_subtype
  let K := IntermediateField.adjoin ℚ S
  have hk : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  have h (x : S) : IsAlgebraic ℤ x.val :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (Algebra.IsAlgebraic.isAlgebraic x.val)
  choose d y hd hy using fun x : S => (h x).exists_nsmul_eq (integralClosure ℤ k)
  obtain ⟨N, hN⟩ := Finite.exists_le d
  refine ⟨⟨K, hk, IntermediateField.subset_adjoin ℚ S, N.factorial, Nat.factorial_pos _, ?_⟩⟩
  intro x hx
  let s : S := ⟨x, hx⟩
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero (hd s)) (hN s)
  have he : IsIntegral ℤ (d s • x) := by
    change IsIntegral ℤ (d s • s.val)
    rw [hy]
    exact (y s).property
  rw [ht, ← nsmul_eq_mul, Nat.mul_comm, mul_smul]
  exact he.nsmul t

variable (G : Ground S) {w : σ → ℕ} {p : MvPolynomial σ k} {N m : ℕ}

/-- Multiply the polynomial by the common denominator to the
specified power. For the equation list this power is shared by
all the rows. -/
def clear (N : ℕ) (p : MvPolynomial σ k) := C ((G.den : k) ^ N) * p

theorem coeff (d : σ →₀ ℕ) :
    AddMonoidAlgebra.coeff (G.clear N p) d =
      (G.den : k) ^ N * AddMonoidAlgebra.coeff p d := coeff_C_mul _ _ _

theorem in_field (h : Built S w p N m) (d : σ →₀ ℕ) :
    AddMonoidAlgebra.coeff (G.clear N p) d ∈ G.field := by
  rw [G.coeff]
  have hd : (G.den : k) ∈ G.field := G.field.natCast_mem _
  exact h.subring G.field.toSubfield.toSubring hd
    (fun _ hx => G.field.mul_mem hd (G.contains hx)) d

theorem isIntegral (h : Built S w p N m) (d : σ →₀ ℕ) :
    IsIntegral ℤ (AddMonoidAlgebra.coeff (G.clear N p) d) := by
  rw [G.coeff]
  let U := integralClosure ℤ k
  have hd : (G.den : k) ∈ U := U.natCast_mem _
  exact h.subring U.toSubring hd G.integral d

theorem nonzero (N : ℕ) : (G.den : k) ^ N ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr G.pos.ne')

/-- Scaling neither changes the supported exponents nor forces any
additional chart restriction. -/
theorem support (N : ℕ) (p : MvPolynomial σ k) : (G.clear N p).support = p.support := by
  ext d
  rw [mem_support_iff, mem_support_iff, G.coeff]
  exact mul_ne_zero_iff.trans (and_iff_right (G.nonzero N))

/-- The same vanishing conditions over every extension field. -/
theorem vanish_iff {L : Type} [Field L] [Algebra k L] (z : σ → L) :
    aeval z (G.clear N p) = 0 ↔ aeval z p = 0 := by
  rw [clear, map_mul, aeval_C, mul_eq_zero]
  exact or_iff_right ((map_ne_zero_iff _ (algebraMap k L).injective).mpr (G.nonzero N))

/-- Clearing denominators does not change the space of Taylor
rows at any complex embedding. -/
theorem images {L τ : Type} [Field L] [Algebra k L] (N d : ℕ) (e : L →+* ℂ)
    (w : σ → L) (g : τ → MvPolynomial σ k) :
    Equations.Jet.images d e w (G.clear N ∘ g) = Equations.Jet.images d e w g := by
  let f := e.comp (algebraMap k L)
  let t := Equations.Jet.Ambient.taylor d (e ∘ w)
  let v (j : τ) := t (MvPolynomial.map f (g j))
  let a := f ((G.den : k) ^ N)
  have ha : a ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (G.nonzero _)
  have he : (fun j => t (MvPolynomial.map f ((G.clear N ∘ g) j))) =
      fun j => a • v j := by
    funext j
    rw [Function.comp_apply, clear, map_mul, map_C, map_mul]
    unfold t
    rw [Equations.Jet.Ambient.taylor, aeval_C]
    exact (Algebra.smul_def a (v j)).symm
  change Submodule.span ℂ (Set.range fun j => t (MvPolynomial.map f ((G.clear N ∘ g) j))) =
    Submodule.span ℂ (Set.range v)
  rw [he]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨j, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · rintro _ ⟨j, rfl⟩
    have h : a • v j ∈ Submodule.span ℂ (Set.range fun j => a • v j) :=
      Submodule.subset_span (Set.mem_range_self j)
    have h' := Submodule.smul_mem _ a⁻¹ h
    rw [inv_smul_smul₀ ha] at h'
    exact h'

end Ground

end
end SectionConjecture.LogBound.Complexity
