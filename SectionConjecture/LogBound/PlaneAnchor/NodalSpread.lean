import SectionConjecture.LogBound.PlaneAnchor.NodalForm
import SectionConjecture.LogBound.PlaneAnchor.SpreadZeros
import SectionConjecture.LogBound.PlaneAnchor.InfinityCut
import SectionConjecture.LogBound.PlaneAnchor.InfinityOpen
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Retaining the joined equation on the incidence open

The critical locus is tested in homogeneous coordinates with Z fixed
to one. The denominators for the labelled Hessians and the simple
roots at infinity are chosen before the final base restriction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

variable {R : Type} [CommRing R] {N : Type} {d : ℕ}

private def critical (F : MvPolynomial (Fin 3) R) : Fin 4 → MvPolynomial (Fin 3) R :=
  ![F, pderiv 0 F, pderiv 2 F, X 1 - 1]

private theorem critical_iff (F : MvPolynomial (Fin 3) R) (u : R →+* ℂ) (v : Fin 3 → ℂ) :
    (∀ j, eval₂ u v (critical F j) = 0) ↔
      eval v (MvPolynomial.map u F) = 0 ∧
      eval v (pderiv 0 (MvPolynomial.map u F)) = 0 ∧
      eval v (pderiv 2 (MvPolynomial.map u F)) = 0 ∧ v 1 = 1 := by
  simp only [eval₂_eq_eval_map, pderiv_map]
  simp [Fin.forall_fin_succ, critical, sub_eq_zero]

private def jetTest (F : MvPolynomial (Fin 3) R) (v : Fin 3 → R) : R :=
  let D (i j : Fin 3) := eval v (pderiv i (pderiv j F))
  D 0 0 * (D 0 0 * D 2 2 - (D 0 2) ^ 2)

private theorem jet_iff (F : MvPolynomial (Fin 3) R) (x : Fin 3 → R) (u : R →+* ℂ) :
    u (jetTest F x) ≠ 0 ↔
      let D (i j : Fin 3) := eval (u ∘ x) (pderiv i (pderiv j (MvPolynomial.map u F)))
      D 0 0 ≠ 0 ∧ D 0 0 * D 2 2 - (D 0 2) ^ 2 ≠ 0 := by
  simp only [jetTest, _root_.map_mul, _root_.map_sub, _root_.map_pow, eval₂_comp,
    eval₂_eq_eval_map, pderiv_map, mul_ne_zero_iff]

private theorem specialize_node (u : R →+* ℂ) (inj : Function.Injective u)
    (F : MvPolynomial (Fin 3) R) (x : Fin 3 → R)
    (h : ordinaryAt (MvPolynomial.map u F) (u ∘ x))
    (v : R →+* ℂ) (hv : v (jetTest F x) ≠ 0) :
    ordinaryAt (MvPolynomial.map v F) (v ∘ x) := by
  obtain ⟨h₀, h₁, h₂, _⟩ := h
  have zero (P : MvPolynomial (Fin 3) R) (hp : eval (u ∘ x) (MvPolynomial.map u P) = 0) :
      eval (v ∘ x) (MvPolynomial.map v P) = 0 := by
    rw [← eval₂_eq_eval_map, ← eval₂_comp, (map_eq_zero_iff u inj)] at hp
    rw [← eval₂_eq_eval_map, ← eval₂_comp, hp, map_zero]
  rw [pderiv_map] at h₁ h₂
  refine ⟨zero _ h₀, ?_, ?_, (jet_iff F x v).mp hv⟩
  · rw [pderiv_map]
    exact zero _ h₁
  · rw [pderiv_map]
    exact zero _ h₂

/-- A single exclusion for the entire labelled family, valid after
any further localization or re-embedding of the base. -/
theorem nodal_spread [IsDomain R] [Finite N]
    (a : Terms d → R) (x : N → Fin 3 → R) (hd : 3 ≤ d)
    (u : R →+* ℂ) (inj : Function.Injective u)
    (h : NodalForm (u ∘ a) (fun e => u ∘ x e)) :
    ∃ b : R, b ≠ 0 ∧ ∀ v : R →+* ℂ, v b ≠ 0 →
      NodalForm (v ∘ a) (fun e => v ∘ x e) := by
  classical
  let := Fintype.ofFinite N
  have all (z : Fin 3 → ℂ) (hz : ∀ i, eval₂ u z (critical (form a) i) = 0) :
      ∃ e, z = u ∘ x e := by
    rw [critical_iff, map_form] at hz
    have r : z = ![z 0, 1, z 2] := by
      funext j
      fin_cases j <;> simp [hz.2.2.2]
    obtain ⟨e, he⟩ := h.off (z 2) (z 0) (r ▸ hz.1) (r ▸ hz.2.1) (r ▸ hz.2.2.1)
    exact ⟨e, r.trans he.symm⟩
  obtain ⟨b, hb, live⟩ := spread_zeros u inj _ _ all
  have face (v : R →+* ℂ) :
      v (eval ![1, 0, 0] (form a)) = eval ![1, 0, 0] (form (v ∘ a)) := by
    rw [eval₂_comp, eval₂_eq_eval_map, map_form]
    have e : v ∘ ![1, 0, 0] = ![(1 : ℂ), 0, 0] := by
      funext j
      fin_cases j <;> simp
    rw [e]
  have monic : eval ![1, 0, 0] (form a) = 1 :=
    inj ((face u).trans (h.monic.trans (map_one u).symm))
  have inf : infinityTest a ≠ 0 := by
    apply (map_ne_zero_iff u inj).mp
    rw [map_infinityTest]
    exact (infinity_cut hd _ (homogeneous _)).mpr ⟨h.monic.trans_ne one_ne_zero, h.infinity⟩
  have jet (e) : jetTest (form a) (x e) ≠ 0 := by
    apply (map_ne_zero_iff u inj).mp
    rw [jet_iff, map_form]
    exact (h.node e).2.2.2
  refine ⟨b * infinityTest a * ∏ e, jetTest (form a) (x e),
    mul_ne_zero (mul_ne_zero hb inf) (Finset.prod_ne_zero_iff.mpr fun e _ => jet e), ?_⟩
  intro v hv
  rw [_root_.map_mul, _root_.map_mul, map_infinityTest, map_prod,
    mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hv
  refine ⟨by rw [← face, monic, map_one],
    ((infinity_cut hd _ (homogeneous _)).mp hv.1.2).2, ?_, ?_, ?_⟩
  · intro e
    have one : x e 1 = 1 := inj ((h.affine e).trans (map_one u).symm)
    exact (congrArg v one).trans (map_one v)
  · intro e
    have he := h.node e
    rw [← map_form] at he ⊢
    exact specialize_node u inj _ _ he v (hv.2 e (Finset.mem_univ _))
  · intro X Y h₀ h₁ h₂
    obtain ⟨e, he⟩ := live v hv.1.1 ![Y, 1, X]
      (by rw [critical_iff, map_form]; exact ⟨h₀, h₁, h₂, rfl⟩)
    exact ⟨e, he.symm⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
