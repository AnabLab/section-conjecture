import SectionConjecture.LogBound.UnitGrid.Multiplicity

/-!
# Coordinates for bounded total degree

The two recoveries in Lemma 23.3 (`lem:mass`) use the same
monomial set. Its size is bounded by the size of the degree box.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

variable {n D : ℕ} {K R : Type} [CommRing R] [CommRing K]

/-- Index set of a coefficient vector. -/
@[ext]
structure Power (n D : ℕ) where
  val : Fin n →₀ ℕ
  le : order val ≤ D
  deriving DecidableEq

namespace Power

private def box (a : Power n D) (i : Fin n) : Fin (D+1) :=
  ⟨a.val i, Nat.lt_succ_of_le (le_trans (by
    rw [order, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.single_le_sum (f := fun i => a.val i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
      a.le)⟩

private theorem box_injective : Function.Injective (box (n := n) (D := D)) := by
  intro a b h
  exact Power.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))

instance : Fintype (Power n D) := Fintype.ofInjective box box_injective

theorem card_le (n D : ℕ) : Fintype.card (Power n D) ≤ (D + 1) ^ n := by
  simpa using Fintype.card_le_of_injective _ (box_injective (n := n) (D := D))

/-- Polynomial associated to the coefficient vector. -/
def pack (v : Power n D → R) : MvPolynomial (Fin n) R :=
  ∑ a, monomial a.val (v a)

theorem coeff_pack (v : Power n D → R) (a : Power n D) :
    (pack v).coeff a.val = v a := by
  rw [pack, MvPolynomial.coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b _ h
    exact (coeff_monomial _ _ _).trans (ite_eq_right (fun he => h (Power.ext he)))
  · simp

theorem degree_pack (v : Power n D → R) : (pack v).totalDegree ≤ D :=
  totalDegree_finsetSum_le fun a _ => (totalDegree_monomial_le _ _).trans a.le

theorem pack_inj (v : Power n D → R) (h : pack v = 0) : v = 0 := by
  funext a
  rw [← coeff_pack v a, h]
  rfl

theorem pack_coeff (P : MvPolynomial (Fin n) R) (hP : P.totalDegree ≤ D) :
    pack (fun a : Power n D => P.coeff a.val) = P := by
  apply MvPolynomial.ext
  intro d
  by_cases hd : order d ≤ D
  · exact coeff_pack _ ⟨d, hd⟩
  · rw [pack, MvPolynomial.coeff_sum, Finset.sum_eq_zero]
    · exact Eq.symm (of_not_not fun hn => hd ((le_totalDegree
        (mem_support_iff.mpr hn)).trans hP))
    · intro a _
      rw [coeff_monomial, ite_eq_right]
      intro he
      exact hd (he ▸ a.le)

end Power

/-- Translation commutes with reducing or extending the coefficients. -/
theorem map_shift (φ : R →+* K) (x : Fin n → R) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (shift x P) = shift (φ ∘ x) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [shift_C, map_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, shift_X, map_add, map_C, map_X, Function.comp_apply]

/-- Evaluation is Taylor extraction at the zero monomial. -/
theorem shift_coeff_zero (x : Fin n → R) (P : MvPolynomial (Fin n) R) :
    (shift x P).coeff 0 = eval x P := by
  rw [← constantCoeff_eq]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [shift_X, hp]

end
end SectionConjecture.LogBound.UnitGrid
