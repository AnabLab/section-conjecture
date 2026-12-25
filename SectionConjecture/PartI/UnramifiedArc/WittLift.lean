import Mathlib.RingTheory.WittVector.Basic
import Mathlib.NumberTheory.Basic
import SectionConjecture.PartI.UnramifiedArc.Integers
import SectionConjecture.Standard.PadicFrobeniusLift
import SectionConjecture.PartI.UnramifiedArc.Residue

/-!
# Compatible Witt lifts on unramified subfields

Draft §2, proof of Lemma 2.5 (`intnorms.tex`, lines 365–416).
-/

noncomputable section

open scoped Function

namespace SectionConjecture.LocalCover

variable (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R]

private theorem ghostComponent_eq_sum (n : ℕ) (w : WittVector p R) :
    WittVector.ghostComponent n w =
      ∑ i ∈ Finset.range (n + 1), (p : R) ^ i * w.coeff i ^ (p ^ (n - i)) := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial]

private theorem coeff_eq_of_ghostComponents_eq [IsDomain R] [CharZero R] {w z : WittVector p R}
    {n : ℕ} (h : ∀ i ≤ n, WittVector.ghostComponent i w = WittVector.ghostComponent i z) :
    w.coeff n = z.coeff n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := h n le_rfl
    rw [ghostComponent_eq_sum, ghostComponent_eq_sum, Finset.sum_range_succ,
      Finset.sum_range_succ] at hn
    have hsum : (∑ i ∈ Finset.range n, (p : R) ^ i * w.coeff i ^ (p ^ (n - i))) =
        ∑ i ∈ Finset.range n, (p : R) ^ i * z.coeff i ^ (p ^ (n - i)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin := Finset.mem_range.mp hi
      rw [ih i hin (fun j hj ↦ h j (hj.trans hin.le))]
    simp only [hsum, Nat.sub_self, pow_zero, pow_one, add_right_inj] at hn
    have hp : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact mul_left_cancel₀ (pow_ne_zero n hp) hn

private theorem exists_iterate_ghostComponents_to (σ : R →+* R)
    (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) (a : R) (N : ℕ) :
    ∃ w : WittVector p R, ∀ n ≤ N, WittVector.ghostComponent n w = (σ : R → R)^[n] a := by
  classical
  induction N with
  | zero =>
    refine ⟨WittVector.mk p (fun _ ↦ a), ?_⟩
    intro n hn
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    simp [ghostComponent_eq_sum]
  | succ N ih =>
    obtain ⟨w, hw⟩ := ih
    let partialSum := ∑ i ∈ Finset.range (N + 1), (p : R) ^ i * w.coeff i ^ (p ^ (N + 1 - i))
    have hd : (p : R) ^ (N + 1) ∣ (σ : R → R)^[N + 1] a - partialSum := by
      dsimp only [partialSum]
      rw [Function.iterate_succ_apply', ← hw N le_rfl, ghostComponent_eq_sum, map_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro i hi
      have hle : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hd' := dvd_sub_pow_of_dvd_sub (hσ (w.coeff i)) (N - i)
      rw [map_mul, map_pow, map_pow, map_natCast, ← mul_sub,
        show N + 1 - i = (N - i) + 1 by omega, pow_succ' p (N - i), pow_mul,
        show N + 1 = i + (N - i + 1) by omega, pow_add]
      exact mul_dvd_mul_left _ hd'
    obtain ⟨b, hb⟩ := hd
    let z := WittVector.mk p (Function.update w.coeff (N + 1) b)
    have hcoeff {i : ℕ} (hi : i < N + 1) : z.coeff i = w.coeff i := by
      change Function.update w.coeff (N + 1) b i = w.coeff i
      exact Function.update_of_ne hi.ne b w.coeff
    refine ⟨z, fun n hn ↦ ?_⟩
    rcases lt_or_eq_of_le hn with hlt | rfl
    · rw [← hw n (Nat.le_of_lt_succ hlt), ghostComponent_eq_sum, ghostComponent_eq_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [hcoeff ((Finset.mem_range.mp hi).trans_le (Nat.succ_le_of_lt hlt))]
    · rw [ghostComponent_eq_sum, Finset.sum_range_succ]
      have hsum : (∑ i ∈ Finset.range (N + 1), (p : R) ^ i * z.coeff i ^ (p ^ (N + 1 - i))) =
          partialSum :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hcoeff (Finset.mem_range.mp hi)]
      have hz : z.coeff (N + 1) = b := Function.update_self _ _ _
      rw [hsum, hz, Nat.sub_self, pow_zero, pow_one, ← hb, add_sub_cancel]

private theorem exists_iterate_ghostComponents [IsDomain R] [CharZero R] (σ : R →+* R)
    (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) (a : R) :
    ∃ w : WittVector p R, ∀ n, WittVector.ghostComponent n w = (σ : R → R)^[n] a := by
  choose w hw using exists_iterate_ghostComponents_to p σ hσ a
  refine ⟨WittVector.mk p fun n ↦ (w n).coeff n, fun n ↦ ?_⟩
  rw [← hw n n le_rfl, ghostComponent_eq_sum, ghostComponent_eq_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : (w i).coeff i = (w n).coeff i :=
    coeff_eq_of_ghostComponents_eq p fun j hj ↦ (hw i j hj).trans (hw n j (hj.trans hle)).symm
  rw [WittVector.coeff_mk, he]

/-- A Frobenius lift on a characteristic-zero domain gives a ring homomorphism to its
(p)-typical Witt vectors with zeroth coordinate the identity. Its ghost components are the
iterates of the Frobenius lift. -/
theorem exists_witt_of_frobenius [IsDomain R] [CharZero R] (σ : R →+* R)
    (hσ : ∀ a, (p : R) ∣ σ a - a ^ p) :
    ∃ θ : R →+* WittVector p R, WittVector.constantCoeff.comp θ = RingHom.id R := by
  choose θ hθ using exists_iterate_ghostComponents p σ hσ
  let iter : ℕ → (R →+* R) := Nat.rec (RingHom.id R) (fun _ f ↦ σ.comp f)
  have hiter (n : ℕ) (a : R) : iter n a = (σ : R → R)^[n] a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change σ (iter n a) = _
      rw [ih]
  have hθ' (a : R) (n : ℕ) : WittVector.ghostComponent n (θ a) = iter n a :=
    (hθ a n).trans (hiter n a).symm
  have hext {w z : WittVector p R}
      (h : ∀ n, WittVector.ghostComponent n w = WittVector.ghostComponent n z) : w = z :=
    WittVector.ext fun n ↦ coeff_eq_of_ghostComponents_eq p fun i _ ↦ h i
  let φ : R →+* WittVector p R :=
    { toFun := θ
      map_zero' := hext fun n ↦ by simp only [hθ', map_zero]
      map_one' := hext fun n ↦ by simp only [hθ', map_one]
      map_add' := fun a b ↦ hext fun n ↦ by simp only [hθ', map_add]
      map_mul' := fun a b ↦ hext fun n ↦ by simp only [hθ', map_mul] }
  refine ⟨φ, RingHom.ext fun a ↦ ?_⟩
  change (θ a).coeff 0 = a
  simpa [ghostComponent_eq_sum] using hθ a 0

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open CpExt IsLocalRing

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  (E : IntermediateField k ℂ_[p])

private theorem residue_frob (σ : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p])
    (hf : ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1)
    (x y : PadicComplexInt p) (h : (y : ℂ_[p]) = σ x) :
    residue _ y = residue _ (x ^ p) := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    Standard.valuation_padicComplexInt_lt_one_iff]
  push_cast
  rw [h]
  exact hf _ (mem_padicComplexInt_iff.mp x.2)

private theorem frob_of_root (σ : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p])
    (hi : ∀ x, ‖σ x‖ = ‖x‖) (hf : ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1)
    (z : intSubring p E) (hz : z = 0 ∨
      ∃ n : ℕ, 0 < n ∧ n.Coprime p ∧ IsUnit (n : PadicComplexInt p) ∧ z ^ n = 1) :
    σ (z : E) = ((z : E) : ℂ_[p]) ^ p := by
  rcases hz with rfl | ⟨n, hn, _, hu, hz⟩
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  let a := intSubringToPadicComplexInt p E z
  let b : PadicComplexInt p :=
    ⟨σ a, mem_padicComplexInt_iff.mpr ((hi _).le.trans (mem_padicComplexInt_iff.mp a.2))⟩
  have ha : a ^ n = 1 := by unfold a; rw [← map_pow, hz, map_one]
  have hb : b ^ n = 1 := by
    refine Subtype.ext ?_
    change (σ a) ^ n = 1
    rw [← map_pow, ← SubmonoidClass.coe_pow, ha]
    simp
  have hab := eq_of_pow_eq_one_of_residue_eq hu hn.ne' hb
    (show (a ^ p) ^ n = 1 by rw [← pow_mul, mul_comm, pow_mul, ha, one_pow])
    (residue_frob p σ hf a b rfl)
  exact congrArg (fun x : PadicComplexInt p ↦ (x : ℂ_[p])) hab

/-- Arithmetic Frobenius preserves a closed unramified subfield. At each successive
precision, separate a lift of the residue and divide the remaining difference by `p`. -/
private theorem frob_mem (hE : ∀ x ∈ E, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m)
    (hcl : IsClosed (E : Set ℂ_[p]))
    (σ : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p]) (hi : ∀ x, ‖σ x‖ = ‖x‖)
    (hf : ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1) (x : intSubring p E) :
    σ (x : E) ∈ E := by
  have := isAdicComplete_maximalIdeal_intSubring p E hE hcl
  let ι := (E.val : E →+* ℂ_[p]).comp (intSubring p E).subtype
  have h (n : ℕ) (u : intSubring p E) : ∃ y ∈ E, ‖σ (ι u) - y‖ ≤ (p : ℝ)⁻¹ ^ n := by
    induction n generalizing u with
    | zero =>
      exact ⟨0, E.zero_mem, by rw [sub_zero, hi, pow_zero]; exact mem_intSubring_iff.mp u.2⟩
    | succ n ih =>
      obtain ⟨z, he, hz⟩ := exists_residue_lift_root p E u
      have hd : (p : intSubring p E) ∣ u - z := by
        apply dvd_intSubring_of_residue_zero p E hE
        have := isLocalHom_intSubringToPadicComplexInt p E
        rw [← ResidueField.map_residue, map_sub, he, sub_self, map_zero]
      obtain ⟨w, hw⟩ := hd
      obtain ⟨y, hy, hnorm⟩ := ih w
      refine ⟨ι z ^ p + (p : ℂ_[p]) * y,
        E.add_mem (E.pow_mem (z : E).2 p) (E.mul_mem (E.natCast_mem p) hy), ?_⟩
      have heq : σ (ι u) - (ι z ^ p + (p : ℂ_[p]) * y) = (p : ℂ_[p]) * (σ (ι w) - y) := by
        have h₀ : σ (ι z) = ι z ^ p := frob_of_root p E σ hi hf z hz
        rw [sub_eq_iff_eq_add.mp hw, map_add, map_mul, map_natCast, map_add, map_mul,
          map_natCast, h₀]
        ring
      rw [heq, norm_mul, norm_natCast_p, pow_succ']
      exact mul_le_mul_of_nonneg_left hnorm (by positivity)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  apply hcl.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹)
        (inv_lt_one_of_one_lt₀ hp)).eventually (gt_mem_nhds hε))
  obtain ⟨y, hy, he⟩ := h n x
  exact ⟨y, hy, by rw [dist_eq_norm]; exact he.trans_lt (hn n le_rfl)⟩

/-- A residue embedding lifts to a Witt map over a closed unramified field.
The lift here can be chosen once on the completion, before varying the finite subextension
in the proof of (eq:unrclose), draft §2, lines 384–395. -/
theorem exists_witt_lift_unramified
    (hE : ∀ x ∈ E, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m)
    (hcl : IsClosed (E : Set ℂ_[p]))
    (ι : ResidueField (PadicComplexInt p) →+* AlgebraicClosure (ZMod p)) :
    ∃ θ : intSubring p E →+* WittVector p (AlgebraicClosure (ZMod p)),
      WittVector.constantCoeff.comp θ =
        ι.comp ((residue (PadicComplexInt p)).comp (intSubringToPadicComplexInt p E)) := by
  obtain ⟨σ, hi, hf⟩ := Standard.exists_padicComplex_p_frobeniusLift p
  let τ : intSubring p E →+* intSubring p E :=
    { toFun := fun x ↦ ⟨⟨σ (x : E), frob_mem p E hE hcl σ hi hf x⟩,
        mem_intSubring_iff.mpr ((hi _).le.trans (mem_intSubring_iff.mp x.2))⟩
      map_one' := Subtype.ext (Subtype.ext (map_one σ))
      map_zero' := Subtype.ext (Subtype.ext (map_zero σ))
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (map_add σ ((x : E) : ℂ_[p]) ((y : E) : ℂ_[p])))
      map_mul' := fun x y ↦ Subtype.ext (Subtype.ext (map_mul σ ((x : E) : ℂ_[p]) ((y : E) : ℂ_[p]))) }
  have hτ (x : intSubring p E) : (p : intSubring p E) ∣ τ x - x ^ p := by
    apply dvd_intSubring_of_residue_zero p E hE
    rw [map_sub, map_pow, map_sub, sub_eq_zero]
    exact residue_frob p σ hf _ _ rfl
  obtain ⟨ψ, hψ⟩ := exists_witt_of_frobenius p τ hτ
  let ρ := ι.comp ((residue (PadicComplexInt p)).comp (intSubringToPadicComplexInt p E))
  refine ⟨(WittVector.map ρ).comp ψ, ?_⟩
  ext1 a
  exact congrArg ρ (RingHom.congr_fun hψ a)

end SectionConjecture.LocalCover

namespace SectionConjecture.CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  (L : IntermediateField k ℂ_[p])

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- `O_L` lies over `O_k`. -/
theorem comap_intSubring :
    (intSubring p L).comap (algebraMap k L) = placeSubring p (algebraMap k ℂ_[p]) :=
  rfl

end SectionConjecture.CpExt

namespace SectionConjecture.LocalCover

open CpExt IsLocalRing

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

omit [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
theorem maxUnramified_le_unramifiedCompletion (L : IntermediateField k ℂ_[p]) :
    (maxUnramified p k L).toSubalgebra ≤ unramifiedCompletion p k := by
  refine le_trans ?_ (Subalgebra.le_topologicalClosure _)
  rw [maxUnramified, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic]
  · exact Algebra.adjoin_mono Set.inter_subset_right
  · rintro x ⟨-, m, hm, -, hx⟩
    exact ⟨Polynomial.X ^ m - 1, Polynomial.X_pow_sub_C_ne_zero hm 1, by simp [hx]⟩

local notation "F̄" => AlgebraicClosure (ZMod p)

/-- The Witt lift in Lemma 2.5 can be chosen compatibly over all maximal unramified
subfields. The lift and the residue embedding on the base field are fixed before the
finite extension varies (draft §2, lines 384–395). -/
theorem exists_compatible_witt_lift
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (ι : ResidueField (PadicComplexInt p) →+* F̄) :
    ∃ θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p F̄,
      ∀ L : IntermediateField k ℂ_[p], let E := maxUnramified p k L
        ∃ τ : intSubring p E →+* WittVector p F̄,
          τ.comp (integralMap (comap_intSubring p E)) = θ ∧
          WittVector.constantCoeff.comp τ =
            ι.comp ((residue (PadicComplexInt p)).comp (intSubringToPadicComplexInt p E)) := by
  let B := unramifiedCompletionField p k
  have hB : ∀ x ∈ B, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m :=
    fun _ hx hx' ↦ exists_norm_eq_zpow p hk hx hx'
  have hc : IsClosed (B : Set ℂ_[p]) := by
    change IsClosed (unramifiedCompletion p k : Set ℂ_[p])
    rw [unramifiedCompletion, Subalgebra.topologicalClosure_coe]
    exact isClosed_closure
  obtain ⟨ψ, hψ⟩ := exists_witt_lift_unramified p B hB hc ι
  refine ⟨ψ.comp (integralMap (comap_intSubring p B)), fun L ↦ ?_⟩
  let E := maxUnramified p k L
  let i : E →ₐ[k] B := IntermediateField.inclusion (maxUnramified_le_unramifiedCompletion p L)
  let j : intSubring p E →+* intSubring p B :=
    (i.toRingHom.comp (intSubring p E).subtype).codRestrict (intSubring p B).toSubring
      fun x ↦ x.2
  refine ⟨ψ.comp j, rfl, ?_⟩
  rw [← RingHom.comp_assoc, hψ]
  rfl

end SectionConjecture.LocalCover
