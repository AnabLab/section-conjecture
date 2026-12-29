import SectionConjecture.LogBound.PlaneAnchor.InfinityCut
import SectionConjecture.LogBound.PlaneAnchor.NodalForm
import Mathlib.FieldTheory.Separable

/-!
# Counting attachments on the coordinate line of a nodal plane curve
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

private theorem pderiv_isHomogeneous {σ R : Type*} [CommSemiring R] {n : ℕ} (i : σ)
    {φ : MvPolynomial σ R} (h : φ.IsHomogeneous n) : (pderiv i φ).IsHomogeneous (n - 1) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have hn := h (left_ne_zero_of_mul hm)
  simp only [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at hn
  omega

private theorem pderiv_comm {σ R : Type*} [CommSemiring R] (i j : σ)
    (F : MvPolynomial σ R) : pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    have hX (a b : σ) : pderiv a (pderiv b (X k : MvPolynomial σ R)) = 0 := by
      rcases eq_or_ne k b with rfl | h
      · simp
      · simp [pderiv_X_of_ne h]
    simp only [pderiv_mul, map_add, hP, hX]
    ring

private theorem line_chart_coefficients {d : ℕ} (F : MvPolynomial (Fin 3) ℂ)
    (hom : F.IsHomogeneous d) :
    let g := eval₂ Polynomial.C ![0, 1, Polynomial.X] F
    g.natDegree ≤ d ∧ g.coeff d = eval ![0, 0, 1] F := by
  intro g
  have hsum (m : Fin 3 →₀ ℕ) (hm : m ∈ F.support) : m 0 + m 1 + m 2 = d := by
    simpa only [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_three] using
      (hom.degree_eq_sum_deg_support hm).symm
  have hcoeff (n : ℕ) : g.coeff n =
      ∑ m ∈ F.support, if m 0 = 0 ∧ n = m 2 then F.coeff m else 0 := by
    dsimp only [g]
    rw [eval₂_eq', Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    by_cases h : m 0 = 0 <;> simp [h]
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [hcoeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    have h := hsum m hm
    have hne : n ≠ m 2 := by omega
    simp [hne]
  · rw [hcoeff, eval_eq']
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Fin.prod_univ_three]
    have h := hsum m hm
    by_cases h₀ : m 0 = 0
    · by_cases h₁ : m 1 = 0
      · have hd : d = m 2 := by omega
        simp [h₀, h₁, hd]
      · have hd : d ≠ m 2 := by omega
        simp [h₀, h₁, hd]
    · simp [h₀]

private theorem eval_line_chart (z : ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    (eval₂ Polynomial.C ![0, 1, Polynomial.X] F).eval z = eval ![0, 1, z] F := by
  change Polynomial.evalRingHom z (eval₂ Polynomial.C ![0, 1, Polynomial.X] F) =
    eval₂ (RingHom.id ℂ) ![0, 1, z] F
  rw [eval₂_comp_left]
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp

private theorem derivative_line_chart (F : MvPolynomial (Fin 3) ℂ) :
    Polynomial.derivative (eval₂ Polynomial.C ![0, 1, Polynomial.X] F) =
      eval₂ Polynomial.C ![0, 1, Polynomial.X] (pderiv 2 F) := by
  let e := eval₂Hom Polynomial.C (![0, 1, Polynomial.X] : Fin 3 → Polynomial ℂ)
  change Polynomial.derivative (e F) = e (pderiv 2 F)
  induction F using MvPolynomial.induction_on with
  | C a => simp [e]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    have he (j : Fin 3) : e (X j) = ![0, 1, Polynomial.X] j :=
      eval₂Hom_X' _ _ j
    simp only [pderiv_mul, map_add, map_mul, Polynomial.derivative_mul, hP, he]
    fin_cases i <;> simp [e, pderiv_X, mul_comm, add_comm]

private theorem card_eq_natDegree_of_simple {g : Polynomial ℂ} (hg : g ≠ 0)
    (hsimple : ∀ z : ℂ, g.IsRoot z → ¬ (Polynomial.derivative g).IsRoot z)
    {I : Type} [Fintype I] (x : I → ℂ) (hx : Function.Injective x)
    (all : ∀ z : ℂ, g.IsRoot z ↔ z ∈ Set.range x) :
    Fintype.card I = g.natDegree := by
  classical
  have hnodup : g.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [Polynomial.count_roots]
    by_contra h
    obtain ⟨h1, h2⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hg).mp (not_le.mp h)
    exact hsimple z h1 h2
  rw [← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.toFinset_card_of_nodup hnodup,
    ← Finset.card_univ, ← Finset.card_image_of_injective _ hx]
  congr 1
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Multiset.mem_toFinset,
    Polynomial.mem_roots hg, all, Set.mem_range]

/-- On the joining line Y=0, every zero of the normal partial is a
simple attachment. The leading coefficient is tested on Z=0. -/
theorem attachment_count {d : ℕ} (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous d)
    (line : ∀ z : ℂ, eval ![0, 1, z] F = 0)
    (lead : eval ![0, 0, 1] (pderiv 0 F) ≠ 0)
    (node : ∀ z : ℂ, eval ![0, 1, z] (pderiv 0 F) = 0 →
      eval ![0, 1, z] (pderiv 0 (pderiv 0 F)) * eval ![0, 1, z] (pderiv 2 (pderiv 2 F)) -
        eval ![0, 1, z] (pderiv 0 (pderiv 2 F)) ^ 2 ≠ 0)
    {I : Type} [Fintype I] (x : I → ℂ) (hx : Function.Injective x)
    (all : ∀ z : ℂ, eval ![0, 1, z] (pderiv 0 F) = 0 ↔ z ∈ Set.range x) :
    Fintype.card I = d - 1 := by
  have hTF : eval₂ Polynomial.C ![0, 1, Polynomial.X] F = 0 :=
    Polynomial.funext fun z => by rw [eval_line_chart, line, Polynomial.eval_zero]
  have h22 (z : ℂ) : eval ![0, 1, z] (pderiv 2 (pderiv 2 F)) = 0 := by
    rw [← eval_line_chart, ← derivative_line_chart, ← derivative_line_chart, hTF,
      Polynomial.derivative_zero, Polynomial.derivative_zero, Polynomial.eval_zero]
  obtain ⟨hle, hlead⟩ := line_chart_coefficients (pderiv 0 F) (pderiv_isHomogeneous 0 hF)
  have hc : (eval₂ Polynomial.C ![0, 1, Polynomial.X] (pderiv 0 F)).coeff (d - 1) ≠ 0 :=
    hlead ▸ lead
  rw [← Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hc]
  refine card_eq_natDegree_of_simple (fun h => hc (by rw [h, Polynomial.coeff_zero])) ?_ x hx
    fun z => by rw [Polynomial.IsRoot.def, eval_line_chart, all]
  intro z hz hd
  rw [Polynomial.IsRoot.def, eval_line_chart] at hz
  rw [Polynomial.IsRoot.def, derivative_line_chart, eval_line_chart, ← pderiv_comm] at hd
  apply node z hz
  rw [h22, hd]
  ring

/-- A form in which every monomial contains `y` vanishes on the joining line, and so does its
derivative along the line. -/
private theorem vanish_on_line {d : ℕ} {a : Terms d → ℂ}
    (line : ∀ t : Terms d, t.val 0 = 0 → a t = 0) (v : Fin 3 → ℂ) (hv : v 0 = 0) :
    eval v (form a) = 0 ∧ eval v (pderiv 2 (form a)) = 0 := by
  simp only [form, map_sum]
  constructor <;> refine Finset.sum_eq_zero fun t _ => ?_
  · by_cases ht : t.val 0 = 0
    · simp [line t ht]
    · simp [eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_three, hv, zero_pow ht]
  · by_cases ht : t.val 0 = 0
    · simp [line t ht]
    · simp [pderiv_monomial, eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_three, hv,
        zero_pow ht]

/-- The labels on the joining line `y = 0`, which is a component of the curve, are the `d - 1`
points where the line meets the other component. -/
theorem NodalForm.card_line {d : ℕ} {N : Type} {a : Terms d → ℂ} {v : N → Fin 3 → ℂ}
    (h : NodalForm a v) (hv : Function.Injective v)
    (line : ∀ t : Terms d, t.val 0 = 0 → a t = 0) [Fintype {e // v e 0 = 0}] :
    Fintype.card {e // v e 0 = 0} = d - 1 := by
  have vec (e : {e // v e 0 = 0}) : v e = ![0, 1, v e 2] := by
    funext i
    fin_cases i
    exacts [e.2, h.affine e, rfl]
  have off (z : ℂ) (hz : eval ![0, 1, z] (pderiv 0 (form a)) = 0) : ∃ e, v e = ![0, 1, z] :=
    h.off z 0 (vanish_on_line line _ rfl).1 hz (vanish_on_line line _ rfl).2
  refine attachment_count (form a) (homogeneous a) (fun z => (vanish_on_line line _ rfl).1)
    (h.infinity 0 (vanish_on_line line _ rfl).1) (fun z hz => ?_) (fun e => v e 2) ?_ fun z => ?_
  · obtain ⟨e, he⟩ := off z hz
    exact he ▸ (h.node e).2.2.2.2
  · intro e e' eq
    exact Subtype.ext (hv ((vec e).trans ((congrArg (fun z => ![0, 1, z]) eq).trans (vec e').symm)))
  · constructor
    · intro hz
      obtain ⟨e, he⟩ := off z hz
      exact ⟨⟨e, congrFun he 0⟩, congrFun he 2⟩
    · rintro ⟨e, rfl⟩
      exact vec e ▸ (h.node e).2.1

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
