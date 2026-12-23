import SectionConjecture.LogBound.RelativeHeight.Tuples

/-!
# The subfield of controlled height is relatively algebraically closed

Lift a single polynomial from the ultrapower to a polynomial over
sequences. It specializes to nonzero polynomials with the prescribed
root on a set in the ultrafilter. The estimate of Lemma 12.2
(`lem:equations`) here uses the absolute polynomial root bound
of OpenAI/math, with no extension degree loss.
-/

open Filter Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

namespace SectionConjecture.LogBound.RelativeHeight

noncomputable section

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {U : Ultrafilter ℕ} {b : ℕ → ℝ}

open Polynomial

variable (hb : ∀ n, 1 ≤ b n)

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
/-- An equation over the ultrapower is an actual nonzero equation
for the representatives on a common set in U. -/
theorem specialize (P : (ℕ → K)[X]) (x : ℕ → K)
    (hp : P.map (Germ.coeRingHom U.toFilter) ≠ 0)
    (hx : (P.map (Germ.coeRingHom U.toFilter)).IsRoot (seqGerm U x)) :
    ∀ᶠ n in U,
      let Q := P.map (Pi.evalRingHom (fun _ : ℕ => K) n)
      Q ≠ 0 ∧ Q.IsRoot (x n) := by
  let g := Germ.coeRingHom (R := K) U.toFilter
  let j := (P.map g).natDegree
  have h₁ : ∀ᶠ n in U, P.coeff j n ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro h
    have hz : (P.map g).coeff j = 0 := by
      rw [coeff_map]
      exact Germ.coe_eq.mpr h
    exact (leadingCoeff_ne_zero.mpr hp) hz
  have h₂ : ∀ᶠ n in U, P.eval x n = 0 := by
    change (P.map g).eval (g x) = 0 at hx
    rw [eval_map_apply] at hx
    exact Germ.coe_eq.mp hx
  filter_upwards [h₁, h₂] with n hn he
  let f := Pi.evalRingHom (fun _ : ℕ => K) n
  constructor
  · intro h
    have h' := congrArg (fun Q : K[X] => Q.coeff j) h
    exact hn (by simpa only [coeff_map, coeff_zero, Pi.evalRingHom_apply] using h')
  · change (P.map f).eval (f x) = 0
    rw [eval_map_apply]
    exact he

include hb in
/-- Root heights are O(b) whenever all coefficient heights are O(b). -/
theorem root (P : (UltraGerm U K)[X]) (hp : P ≠ 0)
    (hc : ∀ j, Controlled b (P.coeff j)) (x : UltraGerm U K) (hx : P.IsRoot x) :
    Controlled b x := by
  let g := Germ.coeRingHom (R := K) U.toFilter
  have hg : Function.Surjective g := fun y => Germ.inductionOn y fun z => ⟨z, rfl⟩
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective g hg P
  obtain ⟨y, rfl⟩ := hg x
  have hu (j) : Controlled b (seqGerm U (Q.coeff j)) := by
    have h := hc j
    rwa [coeff_map] at h
  obtain ⟨C, hC, he⟩ := specializations Q hu
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine (controlled_iff _).mpr ⟨log 2 + C, by positivity, ?_⟩
  filter_upwards [specialize Q y hp hx, he] with n hn h
  rw [add_mul]
  exact (height_root_le hn.1 hn.2).trans (add_le_add (le_mul_of_one_le_right hl (hb n)) h)

/-- Relative algebraic closedness of the subfield. -/
theorem closed {x : UltraGerm U K} (h : IsAlgebraic (field U K hb) x) : Controlled b x := by
  obtain ⟨P, hp, hx⟩ := h
  let f := algebraMap (field U K hb) (UltraGerm U K)
  apply root hb (P.map f) (Polynomial.map_ne_zero hp)
  · intro j
    rw [coeff_map]
    exact (P.coeff j).property
  · rw [IsRoot, eval_map]
    exact hx

end
end SectionConjecture.LogBound.RelativeHeight
