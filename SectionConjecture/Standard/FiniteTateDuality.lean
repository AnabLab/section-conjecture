import SectionConjecture.PartI.LocalTower
import SectionConjecture.Standard.TateModuleH2
import SectionConjecture.Standard.FiniteLocalDuality
import Mathlib.NumberTheory.Padics.LocalField

/-!
# Finite local Tate duality and the exponent of local cohomology

At a finite level the dual group of `H²(G_L, A[p^n])` is the group of rational points
of `Aᵛ[p^n]`. A single integer kills these groups for every `n` by separation of local
points by finite quotients. The detection theorem in `TateModuleH2` then applies.
-/

open TauCeti SAV ContCohomology

namespace SectionConjecture.Standard

/-- If finite quotients separate points and the kernel of multiplication by `p` is finite,
one integer kills the entire `p`-primary torsion subgroup. -/
theorem exists_nsmul_eq_zero_of_finite_kernel {M : Type*} [AddCommGroup M] (p : ℕ)
    [Finite {x : M // p • x = 0}]
    (hM : ∀ x : M, (∀ m : ℕ, 0 < m → ∃ y : M, m • y = x) → x = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ (n : ℕ) (x : M), p ^ n • x = 0 → m • x = 0 := by
  classical
  let T := {x : M // p • x = 0}
  let : Fintype T := Fintype.ofFinite _
  have aux (t : T) : ∃ m : ℕ, 0 < m ∧ ∀ y : M, m • y = t.val → t.val = 0 := by
    by_cases h : t.val = 0
    · exact ⟨1, Nat.one_pos, fun _ _ ↦ h⟩
    have := mt (hM t.val) h
    push Not at this
    obtain ⟨m, hm, hy⟩ := this
    exact ⟨m, hm, fun y e ↦ (hy y e).elim⟩
  choose d hd he using aux
  let m := ∏ t : T, d t
  have kill (x : M) (h : p • (m • x) = 0) : m • x = 0 := by
    let t : T := ⟨m • x, h⟩
    obtain ⟨c, hc⟩ : d t ∣ m := Finset.dvd_prod_of_mem d (Finset.mem_univ t)
    apply he t (c • x)
    rw [← mul_nsmul', ← hc]
  refine ⟨m, (Finset.prod_pos fun i _ ↦ hd i).ne', ?_⟩
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [pow_zero, one_smul] at hx
    rw [hx, smul_zero]
  | succ n ih =>
    intro x hx
    rw [pow_succ, mul_nsmul'] at hx
    apply kill
    rw [smul_comm]
    exact ih _ hx

/-- The rational `p`-primary torsion of an abelian variety over a local field has bounded
exponent (the local torsion assertion used in draft §6). -/
theorem exists_nsmul_eq_zero_local_torsion {k : Type} [Field k] [CharZero k] (A : AbVar k)
    (L : Type) [Field L] [Algebra k L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] (p : ℕ) [Fact p.Prime] :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ (n : ℕ) (x : A.Point L), p ^ n • x = 0 → m • x = 0 := by
  have : Finite {x : A.Point L // p • x = 0} :=
    (PowAPI.finite A L (Fact.out : p.Prime).pos).to_subtype
  exact exists_nsmul_eq_zero_of_finite_kernel p
    (AV.Local.eq_zero_of_forall_nsmul_nonarchimedean_local_field (G := A))

/-- **Standard result.** Finite local Tate duality for the torsion of an abelian variety.
There is a dual abelian variety `D` of `A` over `k` such that over each nonarchimedean
local extension `L` of characteristic zero, `H²(G_L, A[p^n])` is the character group
of `D(L)[p^n]`. There is no restriction on the residue characteristic.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, Corollary 2.3, applied to the
finite Galois module `A[p^n]`. Its Cartier dual is `D[p^n]` by the dual isogeny theorem
(Milne, *Abelian Varieties*, course notes, Theorem 9.1 and §13).

Searched Mathlib, TauCeti and openai/math. TauCeti's `dualityMap2` and dimension shifting
require duality on coinduced modules. The scheme-theoretic Weil pairing in openai/math
does not supply this local cohomological duality. -/
theorem exists_dual_finite_tate_H2 {k : Type} [Field k] [CharZero k] (A : AbVar k) :
    ∃ D : AbVar k, ∀ (L : Type) [Field L] [Algebra k L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] [CharZero L] (p : ℕ) [Fact p.Prime] (n : ℕ),
      Nonempty (continuousCohomology 2 (TateLevels.levelZ A L p n) ≃+
        (TateModuleLevel p (D.Point L) n →+ AddCircle (1 : ℚ))) := by
  obtain ⟨D, hD⟩ := exists_dual_topPairing_levelZ A
  refine ⟨D, fun L _ _ _ _ _ _ p _ n ↦ ?_⟩
  obtain ⟨β, hl, hr⟩ := hD L p n
  have : NeZero ((p ^ n : ℕ) : L) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero)⟩
  obtain ⟨e⟩ := nonempty_continuousCohomology_two_addEquiv
    (TateLevels.isSmoothDiscrete_levelZ A L p n) (TateLevels.isSmoothDiscrete_levelZ D L p n)
    β hl hr
  obtain ⟨d⟩ := TateLevels.nonempty_continuousCohomology_zero_levelZ_addEquiv D L p n
  exact ⟨e.trans d.addMonoidHomCongrLeft⟩

/-- A common annihilator for local cohomology in degree two, obtained at finite levels
and then applied to the Tate module. -/
theorem exists_annihilator_tateRep_H2 {k : Type} [Field k] [CharZero k] (A : AbVar k)
    (L : Type) [Field L] [Algebra k L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] (p : ℕ) [Fact p.Prime] :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ x : continuousCohomology 2 (tateRep A L p), m • x = 0 := by
  obtain ⟨D, hD⟩ := exists_dual_finite_tate_H2 A
  obtain ⟨m, hm, h⟩ := exists_nsmul_eq_zero_local_torsion D L p
  refine ⟨m, hm, fun x ↦ ?_⟩
  apply (restrictScalarsIntEquiv (tateRep A L p) 2).symm.injective
  rw [map_zero, map_nsmul]
  apply TateLevels.eq_zero_of_forall_proj_eq_zero A L p
  intro n
  obtain ⟨e⟩ := hD L p n
  apply e.injective
  rw [map_zero, map_nsmul, map_nsmul]
  ext t
  rw [AddMonoidHom.nsmul_apply, ← map_nsmul]
  have ht : m • t = 0 := Subtype.ext (h n t.val (AddSubgroup.torsionBy.nsmul_iff.mp t.property))
  rw [ht, map_zero]
  rfl

end SectionConjecture.Standard
