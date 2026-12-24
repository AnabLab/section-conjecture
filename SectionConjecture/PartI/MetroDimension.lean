import SectionConjecture.PartI.MetroTower
import SectionConjecture.Standard.CoverInvariants

/-!
# The dimension of `J_n` (step H1 of Theorem 5.1)

Step H1 of the proof plan of Theorem 5.1 (#557, #697), used in P3 (draft §5, eq:pt,
splitglobal.tex l.348–376): for the tower `CoverTower` (#691),
`dim J_n = 1 + (g − 1) p^{2gn}`.

* `finrank_coverField`: `[F_n : F] = p^{2gn}`, by Galois theory: it is the index of
  `f(G_K)Δ_n` in `π₁(X)`, which is `[Δ : Δ_n]` (`Standard.relIndex_abelianLevel`).
* `two_mul_genus_sub_two_eq_of_unramified`: Riemann–Hurwitz `2g' − 2 = [F' : F](2g − 2)` for an
  unramified extension (`WeilCurves.FunctionField.riemannHurwitz_charZero`).
* `genus_coverField`: `g(F_n) = 1 + (g − 1) p^{2gn}`, since `F_n/F` is unramified
  (`Standard.ramIndex_eq_one_of_le_fixedField`).
* `CoverTower.dimNat_jacobian`: `dim J_n = 1 + (g − 1) p^{2gn}`, by `dim J = genus`
  (`Standard.dimNat_jacobian_eq_genus`).
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory IntermediateField Module

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- If every element of `G` lies in `D · H`, then `[G : H] = [D : D ⊓ H]`. -/
theorem Subgroup.index_eq_relIndex_of_forall_mem {G : Type*} [Group G] (H D : Subgroup G)
    (h : ∀ x : G, ∃ d ∈ D, d⁻¹ * x ∈ H) : H.index = H.relIndex D := by
  rw [Subgroup.relIndex, Subgroup.index, Subgroup.index]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.map' (fun d : D ↦ (d : G)) fun a b hab ↦ ?_) ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩)
  · rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact hab
  · induction a using QuotientGroup.induction_on with | H a =>
    induction b using QuotientGroup.induction_on with | H b =>
    change (QuotientGroup.mk (a : G) : G ⧸ H) = QuotientGroup.mk (b : G) at hab
    have h' : (a : G)⁻¹ * b ∈ H := QuotientGroup.eq.mp hab
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simpa using h'
  · induction x using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨d, hd, hdx⟩ := h x
      exact ⟨QuotientGroup.mk (⟨d, hd⟩ : D), QuotientGroup.eq.mpr hdx⟩

section Hurwitz

variable {F' : Type} [Field F'] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F']

/-- **Riemann–Hurwitz for an unramified extension**: if `F'/F` is an extension of curve function
fields over `K` of characteristic zero with all ramification indices `1`, then
`2g(F') − 2 = [F' : F](2g(F) − 2)` (`WeilCurves.FunctionField.riemannHurwitz_charZero`;
H. Stichtenoth, *Algebraic Function Fields and Codes*, Theorem 3.4.13 and Corollary 3.5.6). -/
theorem two_mul_genus_sub_two_eq_of_unramified [CharZero K] (hF : IsCurveFunctionField K F)
    (hF' : IsCurveFunctionField K F')
    (hram : haveI := hF.isFunctionField
      haveI := hF'.isFunctionField
      ∀ Q : WeilCurves.FunctionField.Place K F', WeilCurves.FunctionField.ramIndex F Q = 1) :
    2 * (genus K F' : ℤ) - 2 = finrank F F' * (2 * (genus K F : ℤ) - 2) := by
  have := hF.isFunctionField
  have := hF'.isFunctionField
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  rw [genus_eq hF, genus_eq hF']
  have h := WeilCurves.FunctionField.riemannHurwitz_charZero (k := K) (K := F) (L := F') ∅
    fun Q _ ↦ hram Q
  simpa using h

end Hurwitz

section Cover

variable [CharZero K] (hF : IsCurveFunctionField K F) (f : GK K F → Pi1 K F)
  (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g) (p : ℕ) [Fact p.Prime] (n : ℕ)
  (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)

include hF hcont hres hab in
/-- **`[F_n : F] = p^{2gn}`** (draft §5, splitglobal.tex l.11–12): the degree of `C_n → X` is
the order `p^{2gn}` of the geometric deck group `Δ/Δ_n`. By Galois theory it is the index of
`f(G_K)Δ_n` in `π₁(X)`; every element of `π₁(X)` lies in `Δ · f(G_K)`, so this is the index of
`f(G_K)Δ_n ∩ Δ = Δ_n` in `Δ` (`coverSubgroup_inf_ker`, `Standard.relIndex_abelianLevel`). -/
theorem finrank_coverField : finrank F (coverField f p n) = p ^ (2 * genus K F * n) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hopen := isOpen_coverSubgroup hF f hcont hres p n hab
  let U : OpenSubgroup (Pi1 K F) := ⟨coverSubgroup f p n, hopen⟩
  have hfix : (coverField f p n).fixingSubgroup =
      (coverSubgroup f p n).comap (QuotientGroup.mk' (inertiaKernel K F)) :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, U.isClosed.preimage QuotientGroup.continuous_mk⟩
  rw [finrank_eq_fixingSubgroup_index, hfix,
    Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _),
    Subgroup.index_eq_relIndex_of_forall_mem _ (pi1Res K F).ker, ← Subgroup.inf_relIndex_right,
    coverSubgroup_inf_ker f hres p n hab, Standard.relIndex_abelianLevel hF p n]
  intro x
  refine ⟨x * (f (pi1Res K F x))⁻¹, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, hres, mul_inv_cancel]
  · rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
    exact mem_coverSubgroup f p n _

include hF hcont hres hab in
/-- **The genus of `C_n`** (draft §5, splitglobal.tex l.11–12): `g(F_n) = 1 + (g − 1) p^{2gn}`, by
Riemann–Hurwitz for the unramified extension `F_n/F` of degree `p^{2gn}` (`finrank_coverField`).
It is unramified because `F_n` is fixed by all inertia groups
(`Standard.ramIndex_eq_one_of_le_fixedField`). -/
theorem genus_coverField :
    (genus K (coverField f p n) : ℤ) = 1 + (genus K F - 1) * p ^ (2 * genus K F * n) := by
  have := finiteDimensional_coverField hF f hcont hres p n hab
  have hE := isCurveFunctionField_coverField hF f hcont hres p n hab
  have hle : coverField f p n ≤ fixedField (inertiaKernel K F) :=
    fixedField_le fun x hx ↦ by
      change (x : Pi1 K F) ∈ coverSubgroup f p n
      rw [(QuotientGroup.eq_one_iff (N := inertiaKernel K F) x).mpr hx]
      exact one_mem _
  have h := two_mul_genus_sub_two_eq_of_unramified hF hE
    (Standard.ramIndex_eq_one_of_le_fixedField hF _ hE hle)
  rw [finrank_coverField hF f hcont hres p n hab] at h
  push_cast at h
  linarith

end Cover

/-- **Step H1: `dim J_n = 1 + (g − 1) p^{2gn}`** (draft §5, splitglobal.tex l.348–376, with
l.11–12), for the tower `CoverTower` of a splitting `f`: Riemann–Hurwitz for the unramified
extension `coverField f p n / F` of degree `p^{2gn}` (`genus_coverField`), and `dim J = genus`
(`Standard.dimNat_jacobian_eq_genus`) for the Jacobian `J_n = (𝒞.𝒥 n).J` of the model `C_n`. -/
theorem CoverTower.dimNat_jacobian [CharZero K] (hF : IsCurveFunctionField K F)
    {f : GK K F → Pi1 K F} (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    {p : ℕ} [Fact p.Prime] (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (𝒞 : CoverTower f p) (n : ℕ) :
    ((ofTC (𝒞.𝒥 n).J).dimNat : ℤ) = 1 + (genus K F - 1) * p ^ (2 * genus K F * n) := by
  have hE := isCurveFunctionField_coverField hF f hcont hres p n fun g h ↦ hab g h n
  rw [Standard.dimNat_jacobian_eq_genus hE (𝒞.C n) (𝒞.ηC n) ⟨𝒞.flat_ηC n, 𝒞.mono_ηC n⟩ (𝒞.𝒥 n)]
  exact genus_coverField hF f hcont hres p n fun g h ↦ hab g h n

end SectionConjecture
