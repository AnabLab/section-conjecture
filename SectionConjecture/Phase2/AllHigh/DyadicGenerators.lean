import SectionConjecture.Phase2.AllHigh.DyadicHeights

/-!
# Comparing generator heights on the ambient product

For the fixed system on the complementary bundle in §4 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026), tensor with the pullback of the target polarization.
The resulting height differs by a bounded amount from the corresponding power of
the source height. Both heights use the same symmetrization on each factor.
-/

open SAV CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped MonObj

namespace SectionConjecture.Phase2.AllHigh

open AV

/-- The factorwise symmetrized polarization for the height comparison of §4,
`eq:high-height-comparison`, of *The Abelian Zilber–Pink Conjecture*. -/
noncomputable def factorPolarization {k : Type} [Field k] {A G : AbVar k} {s : ℕ}
    (L : G.sch.left.Line) (π : Fin s → (A.sch ⟶ G.sch)) : A.sch.left.Line :=
  ∏ l, (π l).left.lineMap L * (π l ≫ (GrpObj.inv : G.sch ⟶ G.sch)).left.lineMap L

/-- Product generators for the factor polarization give the exact sum of the
symmetrized Weil heights (§4, `eq:high-height-comparison`). -/
theorem exists_factor_height {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {A G : AbVar k} {s : ℕ} (hs : 2 ≤ s) {τ : Type} [Finite τ] {L : G.sch.left.Line}
    {t : τ → G.sch.left.Raw} (ht : L.Generates t) (π : Fin s → (A.sch ⟶ G.sch)) :
    ∃ (ρ : Type) (_ : Finite ρ) (w : ρ → A.sch.left.Raw), (factorPolarization L π).Generates w ∧
      ∀ x : A.Point k, weilHeight w x =
        ∑ l, symHeight t (Additive.ofMul (Additive.toMul x ≫ π l) : G.Point k) := by
  let P (l : Fin s) : A.sch.left.Line :=
    (π l).left.lineMap L * (π l ≫ (GrpObj.inv : G.sch ⟶ G.sch)).left.lineMap L
  let g (l : Fin s) (ij : τ × τ) : A.sch.left.Raw :=
    (π l).left.rawMap (t ij.1) * (π l ≫ (GrpObj.inv : G.sch ⟶ G.sch)).left.rawMap (t ij.2)
  have hg (l : Fin s) : (P l).Generates (g l) :=
    (ht.pull (π l).left).mul (ht.pull (π l ≫ (GrpObj.inv : G.sch ⟶ G.sch)).left)
  have height (l : Fin s) (x : A.Point k) :
      weilHeight (g l) x = symHeight t (Additive.ofMul (Additive.toMul x ≫ π l) : G.Point k) := by
    have hinv : (Additive.ofMul (Additive.toMul x ≫ π l ≫ (GrpObj.inv : G.sch ⟶ G.sch)) :
        G.Point k) = -(Additive.ofMul (Additive.toMul x ≫ π l) : G.Point k) := by
      rw [← Category.assoc, GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id]
      rfl
    change weilHeight (fun ij : τ × τ => (π l).left.rawMap (t ij.1) *
      (π l ≫ (GrpObj.inv : G.sch ⟶ G.sch)).left.rawMap (t ij.2)) x = _
    rw [Phase2.weilHeight_mul_k A (ht.pull (π l).left)
        (ht.pull (π l ≫ (GrpObj.inv : G.sch ⟶ G.sch)).left),
      weilHeight_pull', weilHeight_pull', hinv]
    rfl
  have hProd (S : Finset (Fin s)) (hS : S.Nonempty) :
      ∃ (ρ : Type) (_ : Finite ρ) (w : ρ → A.sch.left.Raw), (∏ l ∈ S, P l).Generates w ∧
        ∀ x : A.Point k, weilHeight w x =
          ∑ l ∈ S, symHeight t (Additive.ofMul (Additive.toMul x ≫ π l) : G.Point k) := by
    induction hS using Finset.Nonempty.cons_induction with
    | singleton l =>
      exact ⟨τ × τ, inferInstance, g l, by simpa only [Finset.prod_singleton] using hg l,
        fun x => by simpa only [Finset.sum_singleton] using height l x⟩
    | cons l S hl hS ih =>
      obtain ⟨ρ, hρ, w, hw, hEq⟩ := ih
      refine ⟨(τ × τ) × ρ, inferInstance, (fun ij => g l ij.1 * w ij.2), ?_, fun x => ?_⟩
      · simpa only [Finset.prod_cons] using (hg l).mul hw
      · rw [Phase2.weilHeight_mul_k A (hg l) hw, height, hEq, Finset.sum_cons]
  exact hProd Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- Height of a fixed system of generators of the bundle `Q₀` in §4 of *The Abelian
Zilber–Pink Conjecture* (`04-high.tex`, lines 266–280). In the application `A` is the ambient
product, `v` assembles a tuple of points, `π` is the family of projections and `φ` represents
the integral map. Only the displayed identities on points and line bundles are needed. -/
def IsGeneratorHeight {G : AbVar k} {s : ℕ} (L : G.sch.left.Line) (n : ℕ)
    (f : (Fin s → G.Point k) → Fin s → G.Point k) (Z : (Fin s → G.Point k) → ℝ) : Prop :=
  ∃ (A : AbVar k) (v : (Fin s → G.Point k) → A.Point k) (π φ : Fin s → (A.sch ⟶ G.sch))
    (Q : A.sch.left.Line) (J : Type) (_ : Finite J) (z : J → A.sch.left.Raw),
    Q.Generates z ∧ ((factorPolarization L π) ^ n).Isomorphic (Q * factorPolarization L φ) ∧
    (∀ x l, Additive.ofMul (Additive.toMul (v x) ≫ π l) = x l) ∧
    (∀ x l, Additive.ofMul (Additive.toMul (v x) ≫ φ l) = f x l) ∧
    ∀ x, Z x = weilHeight z (v x)

/-- Compare the fixed generator height to the source and image heights on the ambient product,
before pulling back by any multipliers (§4, `eq:high-height-comparison`). The error is uniform
in the point and may depend on the chosen generating system. -/
theorem IsGeneratorHeight.exists_bound {G : AbVar k} {s : ℕ} (hs : 2 ≤ s)
    {τ : Type} [Finite τ] {L : G.sch.left.Line} {t : τ → G.sch.left.Raw} (ht : L.Generates t)
    {n : ℕ} (hn : 0 < n) {f : (Fin s → G.Point k) → Fin s → G.Point k}
    {Z : (Fin s → G.Point k) → ℝ} (hZ : IsGeneratorHeight L n f Z) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ x, n * (∑ l, symHeight t (x l)) ≤
      Z x + (∑ l, symHeight t (f x l)) + U := by
  obtain ⟨A, v, π, φ, Q, J, _, z, hz, he, hπ, hφ, hZ⟩ := hZ
  obtain ⟨σ, _, w, hw, hsrc⟩ := exists_factor_height hs ht π
  obtain ⟨ρ, _, u, hu, him⟩ := exists_factor_height hs ht φ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨κ, _, b, hb, hpow⟩ := Standard.exists_generates_pow_weilHeight hw m
  obtain ⟨U, hU⟩ := Phase2.exists_abs_weilHeight_sub_le_k A hb (hz.mul hu) he
  refine ⟨U, (abs_nonneg _).trans (hU 0), fun x ↦ ?_⟩
  have ha := (abs_le.mp (hU (v x))).2
  rw [hpow, Phase2.weilHeight_mul_k A hz hu, hsrc, him] at ha
  simp only [hπ, hφ] at ha
  rw [hZ, Nat.cast_add, Nat.cast_one]
  exact sub_le_iff_le_add'.mp ha

end SectionConjecture.Phase2.AllHigh
