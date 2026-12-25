import SectionConjecture.Standard.GeometricPi1.HomCount
import SectionConjecture.Standard.GeometricPi1.PermSign
import SectionConjecture.Standard.GeometricPi1.SurfaceGroupCount
import SectionConjecture.Standard.GeometricPi1.TriangulationCount

/-!
# Finite quotients of the fundamental group of a closed surface

Let `M` be a closed connected oriented surface with a triangulation with `V` vertices, `E` edges
and `F` triangles. Then `V - E + F = 2 - 2 h` for some `h : ℕ`, and `π₁(M)` has the same number of
homomorphisms to every finite group as the surface group `Γ_h`. So `π₁(M)` and `Γ_h` have the same
finite quotients (`IsTriangulation.exists_surjective_iff`).
-/

noncomputable section

open Set Function Topology
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

namespace SectionConjecture.Standard.GeometricPi1

namespace IsTriangulation

variable {M ι : Type} [TopologicalSpace M] {m : Mesh ι} {P : ι → C(ℂ, M)}
  (h : IsTriangulation m P)

include h

/-- The numbers `V` of vertices and `F` of triangles satisfy `F = 2 k` and `V ≡ k` modulo `2`,
so `V - E + F = V - k` is even. This is the comparison of the signs of the permutations of the
oriented edges given by the triangles, the gluing and the vertices. -/
theorem parity [Fintype ι] [Fintype (range (vertex P))] :
    ∃ k, Fintype.card ι = 2 * k ∧ Even (Fintype.card (range (vertex P)) + k) := by
  classical
  let α : Equiv.Perm (ι × Fin 3) := m.invol.toPerm
  let φ : Equiv.Perm (ι × Fin 3) := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
  have hα (e) : α e = m.twin e := rfl
  have hφ (e) : φ e = nextEdge e := rfl
  have hφs : Equiv.Perm.sign φ = 1 := by
    have h1 : φ ^ 3 = 1 := by
      ext e
      · rfl
      · obtain ⟨i, a⟩ := e
        fin_cases a <;> rfl
    have h2 := congrArg Equiv.Perm.sign h1
    rw [map_pow, map_one] at h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign φ) with h3 | h3
    · exact h3
    · rw [h3] at h2; exact absurd h2 (by decide)
  have hαs : Equiv.Perm.sign α = (-1) ^ (Fintype.card (ι × Fin 3) / 2) := by
    have h1 : α ^ 2 = 1 := by ext1 e; exact m.invol e
    rw [Equiv.Perm.sign_of_pow_two_eq_one h1]
    have : IsEmpty (fixedPoints α) := ⟨fun e ↦ h.twin_ne _ e.2⟩
    rw [show Fintype.card (fixedPoints α) = 0 from Fintype.card_eq_zero, Nat.sub_zero]
  have hV := sign_eq_of_orbits (φ * α) (fun e ↦ (⟨vertex P e, e, rfl⟩ : range (vertex P)))
    (by rintro ⟨_, e, rfl⟩; exact ⟨e, rfl⟩) fun x y ↦ by
      constructor
      · intro hxy
        have h1 := h.exists_eq_comp_vertex
          (fun e ↦ (Quotient.mk (Equiv.Perm.SameCycle.setoid (φ * α)) e)) (fun e ↦ ?_)
          (congrArg Subtype.val hxy)
        · exact Quotient.exact h1
        · exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (.refl _ _))
      · rintro ⟨n, rfl⟩
        have h1 (e) : vertex P ((φ * α) e) = vertex P e := h.vertex_nextEdge_twin e
        have h2 (n : ℕ) (e) : vertex P (((φ * α) ^ n) e) = vertex P e := by
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h1, ih]
        refine Subtype.ext ?_
        change vertex P x = vertex P (((φ * α) ^ n) x)
        obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
        · rw [zpow_natCast, h2]
        · rw [← h2 n (((φ * α) ^ (-n : ℤ)) x), zpow_neg, zpow_natCast]
          simp
  obtain ⟨S, hS⟩ := exists_orientation m.invol h.twin_ne
  have h2 := card_orientation m.invol S hS
  rw [Fintype.card_prod, Fintype.card_fin] at h2 hV hαs
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = 2 * k :=
    ⟨Fintype.card {e // S e} - Fintype.card ι, by omega⟩
  refine ⟨k, hk, ?_⟩
  rw [map_mul, hφs, hαs, one_mul, hk, show 2 * k * 3 / 2 = 3 * k by omega] at hV
  generalize Fintype.card (range (vertex P)) = V at hV ⊢
  have h3 : (-1 : ℤˣ) ^ (V + k) = 1 := by
    have h4 : (-1 : ℤˣ) ^ (2 * k * 3 + V) * (-1) ^ (3 * k) = 1 := by
      rw [hV, ← pow_add, ← two_mul, pow_mul, Int.units_sq, one_pow]
    refine Eq.trans ?_ h4
    rw [← pow_add, show 2 * k * 3 + V + 3 * k = V + k + 2 * (4 * k) by ring,
      pow_add _ _ (2 * _), pow_mul _ 2, Int.units_sq, one_pow, mul_one]
  by_contra hodd
  rw [Nat.not_even_iff_odd.mp hodd |>.neg_one_pow] at h3
  exact absurd h3 (by decide)

variable [Finite ι] [Nonempty ι] [T2Space M] [PathConnectedSpace M]
  [StronglyLocallyContractibleSpace M]

/-- The number of homomorphisms from the fundamental group to a finite group `G`, in terms of the
dimensions `d i` of the irreducible representations of `G`. -/
theorem exists_card_hom [Fintype (range (vertex P))] {k : ℕ} (hk : Nat.card ι = 2 * k)
    (e₀ : ι × Fin 3) (G : Type) [Group G] [Fintype G] [DecidableEq G] {n : ℕ} {d : Fin n → ℕ}
    (R : G →* Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℂ)
    (hχ : ∀ g, ∑ s, (d s.1 : ℂ) * R g s s = if g = 1 then (Fintype.card G : ℂ) else 0)
    (hR : ∀ s t t' s', ∑ g, R g s t * R g⁻¹ t' s' =
        if s = s' ∧ t = t' ∧ s.1 = t.1 then (Fintype.card G : ℂ) / d s.1 else 0) :
    (Fintype.card G : ℂ) ^ (2 * k) * (Nat.card (FundamentalGroup M (vertex P e₀) →* G) *
      (Fintype.card G : ℂ) ^ (Fintype.card (range (vertex P)) - 1)) =
      ∑ i, (d i : ℂ) ^ (Fintype.card (range (vertex P)) + 2 * k) *
        ((Fintype.card G : ℂ) / d i) ^ (3 * k) := by
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at hk
  have h1 := card_isFlat R hχ hR m.invol h.twin_ne
    (fun e ↦ (⟨vertex P e, e, rfl⟩ : range (vertex P))) (by rintro ⟨_, e, rfl⟩; exact ⟨e, rfl⟩)
    (fun e ↦ Subtype.ext (h.vertex_nextEdge_twin e)) (fun X a ha ↦ ?_)
    (fun X b hb ↦ h.eq_of_twin b hb) (3 * k) (by omega)
  · rw [h.card_isFlat_eq e₀, hk, Nat.card_eq_fintype_card (α := G),
      Nat.card_eq_fintype_card (α := range (vertex P))] at h1
    exact_mod_cast h1
  · refine ⟨fun v ↦ a v.2.choose, funext fun e ↦ h.exists_eq_comp_vertex a ha ?_⟩
    exact (⟨e, rfl⟩ : ∃ e', vertex P e' = vertex P e).choose_spec.symm

/-- The bound `V - E + F ≤ 2`, from the number of homomorphisms to the group with two elements. -/
theorem card_vertex_le [Fintype (range (vertex P))] {k : ℕ} (hk : Nat.card ι = 2 * k)
    (e₀ : ι × Fin 3) : Fintype.card (range (vertex P)) ≤ k + 2 := by
  classical
  let G := Multiplicative (ZMod 2)
  obtain ⟨n, d, R, hd, hχ, -, hR⟩ := exists_matrixCoefficients G
  have h1 := h.exists_card_hom hk e₀ G R hχ hR
  have hG : Fintype.card G = 2 := rfl
  have h2 : ∑ i, d i * d i = 2 := by
    have := hχ 1
    rw [map_one, ite_eq_left rfl, hG] at this
    simp only [Matrix.one_apply_eq, mul_one, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at this
    exact_mod_cast this
  have h3 (i : Fin n) : d i = 1 := by
    have h4 : d i * d i ≤ 2 := h2 ▸ Finset.single_le_sum (f := fun i ↦ d i * d i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h5 := Nat.pos_of_ne_zero (hd i)
    nlinarith
  simp only [h3, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  simp only [h3, hG, Nat.cast_one, one_pow, one_mul, div_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, h2] at h1
  have h4 : 2 ^ (2 * k) * (Nat.card (FundamentalGroup M (vertex P e₀) →* G) *
      2 ^ (Fintype.card (range (vertex P)) - 1)) = 2 * 2 ^ (3 * k) := by exact_mod_cast h1
  have := h.finite_hom (G := G) e₀
  have h5 : 1 ≤ Nat.card (FundamentalGroup M (vertex P e₀) →* G) := Nat.card_pos
  have h6 : 2 ^ (2 * k + (Fintype.card (range (vertex P)) - 1)) ≤ 2 ^ (3 * k + 1) := by
    rw [pow_succ', ← h4, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h5)
  have h7 := (Nat.pow_le_pow_iff_right (by norm_num)).mp h6
  omega

/-- **The fundamental group of a closed surface and a surface group have the same numbers of
homomorphisms to finite groups.** -/
theorem exists_card_hom_eq (e₀ : ι × Fin 3) : ∃ g : ℕ, ∀ (G : Type) [Group G] [Finite G],
    Nat.card (FundamentalGroup M (vertex P e₀) →* G) = Nat.card (SurfaceGroup g →* G) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite (range (vertex P))
  obtain ⟨k, hk, hp⟩ := h.parity
  rw [← Nat.card_eq_fintype_card] at hk
  have hV := h.card_vertex_le hk e₀
  have hk0 : 0 < k := by have := Nat.card_pos (α := ι); omega
  have hV0 : 0 < Fintype.card (range (vertex P)) :=
    Fintype.card_pos_iff.mpr ⟨⟨vertex P e₀, e₀, rfl⟩⟩
  set V := Fintype.card (range (vertex P))
  obtain ⟨r, hr⟩ := hp
  obtain ⟨g, hg⟩ : ∃ g, 2 * g + V = k + 2 := ⟨k + 1 - r, by omega⟩
  refine ⟨g, fun G _ _ ↦ ?_⟩
  have := Fintype.ofFinite G
  obtain ⟨n, d, R, hd, hχ, -, hR⟩ := exists_matrixCoefficients G
  have h1 := h.exists_card_hom hk e₀ G R hχ hR
  have h2 := card_hom_surfaceGroup R hχ hR g
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h3 (i : Fin n) : (d i : ℂ) ^ (V + 2 * k) * ((Fintype.card G : ℂ) / d i) ^ (3 * k) =
      (Fintype.card G : ℂ) ^ (2 * k + V - 2) *
        ((d i : ℂ) ^ 2 * ((Fintype.card G : ℂ) / d i) ^ (2 * g)) := by
    have hdi : (d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hd i)
    rw [show V + 2 * k = 2 + (2 * k + V - 2) by omega,
      show 3 * k = 2 * g + (2 * k + V - 2) by omega, pow_add, pow_add]
    nth_rw 3 [← mul_div_cancel₀ (Fintype.card G : ℂ) hdi]
    rw [mul_pow]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ h3 i, ← Finset.mul_sum] at h1
  rw [← h2] at h1
  have h4 : (Fintype.card G : ℂ) ^ (2 * k + V - 1) *
      (Nat.card (FundamentalGroup M (vertex P e₀) →* G) : ℂ) =
      (Fintype.card G : ℂ) ^ (2 * k + V - 1) * (Nat.card (SurfaceGroup g →* G) : ℂ) := by
    have h5 : (Fintype.card G : ℂ) ^ (2 * k + V - 1) =
        (Fintype.card G : ℂ) ^ (2 * k) * (Fintype.card G : ℂ) ^ (V - 1) := by
      rw [← pow_add]; congr 1; omega
    have h6 : (Fintype.card G : ℂ) ^ (2 * k + V - 1) =
        (Fintype.card G : ℂ) ^ (2 * k + V - 2) * Fintype.card G := by
      rw [← pow_succ]; congr 1; omega
    linear_combination h1 + (Nat.card (FundamentalGroup M (vertex P e₀) →* G) : ℂ) * h5 -
      (Nat.card (SurfaceGroup g →* G) : ℂ) * h6
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ hN) h4

/-- **The fundamental group of a closed connected oriented surface has the finite quotients of a
surface group.** -/
theorem exists_surjective_iff (x : M) : ∃ g : ℕ, ∀ (Q : Type) [Group Q] [Finite Q],
    (∃ f : FundamentalGroup M x →* Q, Surjective f) ↔ ∃ f : SurfaceGroup g →* Q, Surjective f := by
  let e₀ : ι × Fin 3 := (Classical.arbitrary ι, 0)
  obtain ⟨g, hg⟩ := h.exists_card_hom_eq e₀
  refine ⟨g, fun Q _ _ ↦ ?_⟩
  have h1 := exists_surjective_iff_of_card_hom_eq (fun G _ _ ↦ h.finite_hom (G := G) e₀)
    (fun G _ _ ↦ Finite.of_equiv _ (homSurfaceGroupEquiv (G := G) g).symm) hg Q
  rw [← h1]
  let c := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath x (vertex P e₀))
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.comp c.symm.toMonoidHom, hf.comp c.symm.surjective⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.comp c.toMonoidHom, hf.comp c.surjective⟩

end IsTriangulation

end SectionConjecture.Standard.GeometricPi1
