import SectionConjecture.Masser.S8.Core.Main
import SectionConjecture.Masser.S8.Poincare.HeightMap
import SectionConjecture.Masser.S8.Poincare.Poincare

/-!
# S8c. Masser's theorem for an embedded abelian variety (Masser 1984, §5)

Let `q` satisfy `q(m P) = m² q(P)` and `h(P) ≤ 2 q(P) + C₁` on algebraic points. By
Poincaré (`poincare`) there are simple abelian subvarieties `Bᵢ ⊆ E` and algebraic
homomorphisms `fᵢ : E → Bᵢ` with `∑ fᵢ = [n]`. If `q(P) < c D^(-κ)`, then for
`m ≤ Cᵢ (Aᵢ D)^κᵢ` we have `m² q(P) ≤ 1`, so by Lemma 16
`h(m fᵢ P) ≤ d (2 m² q(P) + C₁) + C ≤ c₀`, and `deg fᵢ P ≤ Aᵢ D`. Masser's theorem for the
simple `Bᵢ` (`masser_core`, S8a) makes every `fᵢ P` torsion, hence `n P` and `P` are
torsion.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial

namespace SectionConjecture.Masser.S8c

noncomputable section

open SectionConjecture.Masser.S8a

variable {σ : Type} [Fintype σ]

/-- Multiples of algebraic points are algebraic. -/
theorem isAlgPt_nsmul (E : ProjGroup σ) (hQ : E.IsDefinedOverQbar) {P : E.G}
    (hP : PS.IsAlgPt (E.ι P)) (m : ℕ) : PS.IsAlgPt (E.ι (m • P)) := by
  rcases m with _ | m
  · rw [zero_smul]
    exact hQ.2.1
  obtain ⟨K₀, hK₀, hK⟩ := exists_lawField E hQ
  let R := IntermediateField.adjoin ℚ (PS.ratios (E.ι P))
  have hR : FiniteDimensional ℚ R := finiteDimensional_ratios hP
  have hF : InField (K₀ ⊔ R) (E.ι ((m + 1) • P)) :=
    inField_succ_nsmul E hK le_sup_left (fun i => le_sup_right (a := K₀) (inField_ratios _ i)) m
  exact isAlgPt_iff.mpr fun i => isAlgebraic_of_mem (hF i)

/-- **Masser's theorem for an embedded abelian variety**: the statement of
`Masser.masser_embedded`. -/
theorem masser_embedded (E : ProjGroup σ) (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar)
    (hM : E.HasModel)
    (q : E.G → ℝ) (C₁ : ℝ)
    (hq : ∀ (m : ℕ) (P : E.G), PS.IsAlgPt (E.ι P) → q (m • P) = (m : ℝ) ^ 2 * q P)
    (hh : ∀ P : E.G, PS.IsAlgPt (E.ι P) → PS.height (E.ι P) ≤ 2 * q P + C₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ κ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ P : E.G, PS.IsAlgPt (E.ι P) →
      PS.degree (E.ι P) ≤ D → ¬IsOfFinAddOrder P → c / (D : ℝ) ^ κ ≤ q P := by
  classical
  obtain ⟨k, B, hc, hi, d, n, f, hn, hsum, hfac⟩ := S8b.poincare E hE hQ
  have hU := exists_uniformization E hM
  -- Lemma 16 for the projections
  have hL : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ x : E.G, PS.IsAlgPt (E.ι x) →
      PS.IsAlgPt ((E.restrict (B i) (hc i) (hi i)).ι (f i x)) ∧
      PS.height ((E.restrict (B i) (hc i) (hi i)).ι (f i x)) ≤ d * PS.height (E.ι x) + C ∧
      (PS.degree ((E.restrict (B i) (hc i) (hi i)).ι (f i x)) : ℝ) ≤
        C * PS.degree (E.ι x) := fun i =>
    S8b.exists_height_map_le E (E.restrict (B i) (hc i) (hi i)) d (f i) (hfac i).2.2.2
  choose Ch hCh hL using hL
  let c₀ : ℝ := d * (2 + C₁) + ∑ i, Ch i
  -- Masser's theorem for the factors
  have hMC := fun i => S8a.masser_core (E.restrict (B i) (hc i) (hi i)) (hfac i).1
    (hfac i).2.1 ((hfac i).2.2.1 hU) c₀
  choose Cm hCm κm μm hm using hMC
  let A : Fin k → ℕ := fun i => ⌈Ch i⌉₊
  have hA : ∀ i, 1 ≤ A i := fun i => Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (hCh i)).ne'
  let κ : ℕ := ∑ i, 2 * κm i
  have hκ : ∀ i, 2 * κm i ≤ κ := fun i =>
    Finset.single_le_sum (f := fun i => 2 * κm i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let S : ℝ := ∑ i, Cm i ^ 2 * (A i : ℝ) ^ (2 * κm i)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  have hSi : ∀ i, Cm i ^ 2 * (A i : ℝ) ^ (2 * κm i) ≤ S := fun i =>
    Finset.single_le_sum (f := fun i => Cm i ^ 2 * (A i : ℝ) ^ (2 * κm i))
      (fun _ _ => by positivity) (Finset.mem_univ i)
  refine ⟨1 / (1 + S), by positivity, κ, fun D hD P hPa hPd hnt => ?_⟩
  by_contra hlt
  push Not at hlt
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDκ : (0 : ℝ) < (D : ℝ) ^ κ := by positivity
  -- every projection of `P` is torsion
  have htor : ∀ i, ∃ T : ℕ, 1 ≤ T ∧ T • f i P = 0 := by
    intro i
    obtain ⟨hPi, -, hdeg⟩ := hL i P hPa
    have hDi : 1 ≤ A i * D := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.mp (hA i)) (by omega))
    have hdegi : PS.degree ((E.restrict (B i) (hc i) (hi i)).ι (f i P)) ≤ A i * D := by
      have h1 : (PS.degree ((E.restrict (B i) (hc i) (hi i)).ι (f i P)) : ℝ) ≤
          (A i : ℝ) * D := by
        refine hdeg.trans ?_
        have hPd' : (PS.degree (E.ι P) : ℝ) ≤ D := by exact_mod_cast hPd
        exact mul_le_mul (Nat.le_ceil _) hPd' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact_mod_cast h1
    obtain ⟨T, hT, -, hTP⟩ := hm i (A i * D) hDi (f i P) hPi hdegi fun m hmC => by
      suffices hb : PS.height ((E.restrict (B i) (hc i) (hi i)).ι (f i (m • P))) ≤ c₀ by
        convert hb using 3
        exact congrArg _ (map_nsmul (f i) m P).symm
      have hmP := isAlgPt_nsmul E hQ hPa m
      obtain ⟨-, hh', -⟩ := hL i (m • P) hmP
      refine hh'.trans ?_
      have hq' : (m : ℝ) ^ 2 * q P ≤ 1 := by
        rcases le_or_gt (q P) 0 with hq0 | hq0
        · nlinarith [sq_nonneg (m : ℝ)]
        · have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have hm2 : (m : ℝ) ^ 2 ≤ Cm i ^ 2 * (A i : ℝ) ^ (2 * κm i) * (D : ℝ) ^ κ := by
            calc (m : ℝ) ^ 2 ≤ (Cm i * ((A i * D : ℕ) : ℝ) ^ κm i) ^ 2 :=
                  pow_le_pow_left₀ hm0 hmC 2
              _ = Cm i ^ 2 * (A i : ℝ) ^ (2 * κm i) * (D : ℝ) ^ (2 * κm i) := by
                  push_cast
                  ring
              _ ≤ Cm i ^ 2 * (A i : ℝ) ^ (2 * κm i) * (D : ℝ) ^ κ := by
                  gcongr
                  exact hκ i
          have hqc : q P * (D : ℝ) ^ κ < 1 / (1 + S) := by
            rwa [lt_div_iff₀ hDκ] at hlt
          calc (m : ℝ) ^ 2 * q P ≤ Cm i ^ 2 * (A i : ℝ) ^ (2 * κm i) * (D : ℝ) ^ κ * q P :=
                mul_le_mul_of_nonneg_right hm2 hq0.le
            _ = Cm i ^ 2 * (A i : ℝ) ^ (2 * κm i) * (q P * (D : ℝ) ^ κ) := by ring
            _ ≤ S * (1 / (1 + S)) := by
                refine mul_le_mul (hSi i) hqc.le (by positivity) hS0
            _ ≤ 1 := by
                rw [mul_one_div, div_le_one (by positivity)]
                linarith
      have hhm := hh (m • P) hmP
      rw [hq m P hPa] at hhm
      have hChi : Ch i ≤ ∑ j, Ch j :=
        Finset.single_le_sum (fun j _ => (hCh j).le) (Finset.mem_univ i)
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      calc (d : ℝ) * PS.height (E.ι (m • P)) + Ch i ≤ d * (2 * ((m : ℝ) ^ 2 * q P) + C₁) +
            Ch i := by gcongr
        _ ≤ d * (2 + C₁) + ∑ j, Ch j := by
            have : (d : ℝ) * (2 * ((m : ℝ) ^ 2 * q P) + C₁) ≤ d * (2 + C₁) := by
              gcongr
              linarith
            linarith
    exact ⟨T, hT, hTP⟩
  choose T hT hTP using htor
  apply hnt
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n * ∏ i, T i, ?_, ?_⟩
  · exact Nat.mul_pos hn (Finset.prod_pos fun i _ => hT i)
  · rw [mul_nsmul, ← hsum P, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem T (Finset.mem_univ i)
    have : (T i • (f i P : E.G)) = 0 := by
      rw [← AddSubgroup.coe_nsmul, hTP i, AddSubgroup.coe_zero]
    rw [hr, mul_nsmul]
    rw [this, smul_zero]

end

end SectionConjecture.Masser.S8c
