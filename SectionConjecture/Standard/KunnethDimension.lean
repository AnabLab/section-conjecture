import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.Geo.Cx.Kunneth

/-!
# Dimensions from a Künneth pairing

We take dimensions in the Künneth isomorphism of the Stacks Project, Lemma 33.29.1
(Tag 0BED), for the polarization degree formula (#4692). The pairing acts on the
complexes of derived global sections used to define `ModSh.h`.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard.Rosati

/-- Reindex the tensor basis in degree `n` by the natural antidiagonal in Tag 0BED.
A pair of basis labels rules out negative degrees in either factor. -/
private def kunnethIndexEquiv (a b : ℤ → ℕ)
    (ha : ∀ i, i < 0 → a i = 0) (hb : ∀ j, j < 0 → b j = 0) (n : ℕ) :
    (Σ i : ℤ, Fin (a i) × Fin (b (n - i))) ≃
      Σ ij : ↥(Finset.antidiagonal n), Fin (a ij.val.1) × Fin (b ij.val.2) := by
  let degrees : {i : ℤ // 0 ≤ i ∧ 0 ≤ (n : ℤ) - i} ≃ ↥(Finset.antidiagonal n) :=
    { toFun := fun i => ⟨(i.val.toNat, ((n : ℤ) - i.val).toNat), by
        rw [Finset.mem_antidiagonal]
        dsimp
        omega⟩
      invFun := fun ij => ⟨ij.val.1, by
        have := Finset.mem_antidiagonal.mp ij.property
        omega⟩
      left_inv := fun i => Subtype.ext (Int.toNat_of_nonneg i.property.1)
      right_inv := fun ij =>
        Finset.HasAntidiagonal.antidiagonal_subtype_ext (Int.toNat_natCast ij.val.1) }
  let labels (i : ℤ) := Fin (a i) × Fin (b (n - i))
  have support (i : ℤ) (x : labels i) : 0 ≤ i ∧ 0 ≤ (n : ℤ) - i :=
    ⟨le_of_not_gt fun h => (Fin.pos x.1).ne' (ha _ h),
      le_of_not_gt fun h => (Fin.pos x.2).ne' (hb _ h)⟩
  refine (Equiv.sigmaSubtypeEquivOfSubset labels _ support).symm.trans
    (Equiv.sigmaCongr degrees fun i => ?_)
  exact Equiv.prodCongr (finCongr (congrArg a (Int.toNat_of_nonneg i.property.1).symm))
    (finCongr (congrArg b (Int.toNat_of_nonneg i.property.2).symm))

/-- Taking dimensions in the Künneth isomorphism (Stacks Project, Tag 0BED)
gives the product calculation in van der Geer–Moonen, *Abelian Varieties*, proof
of (9.11), used for Rosati positivity in §2, `lemma:real-calculus`, of *The Abelian
Zilber–Pink Conjecture* (24 September 2026). Only the two source cohomologies
need finiteness hypotheses, since the pairing supplies a finite target basis. -/
theorem h_of_kunneth {k : Type} [Field k] {X Y Z : Scheme.{0}}
    {f : X ⟶ Sp k} {g : Y ⟶ Sp k} [IsProper f] [IsProper g] {t : Z ⟶ Sp k}
    {M : X.Mod} {N : Y.Mod} {P : Z.Mod} (hM : M.FP) (hN : N.FP)
    {pair : Cx.Pairing (M.ab.single 0).Rsections (N.ab.single 0).Rsections
      (P.ab.single 0).Rsections}
    (hK : letI := M.scalar f.spSections
          letI := N.scalar g.spSections
          letI := P.scalar t.spSections
          pair.Kunneth k)
    (n : ℕ) :
    P.h t n = ∑ ij ∈ Finset.antidiagonal n, M.h f ij.1 * N.h g ij.2 := by
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  let := P.scalar t.spSections
  let a (i : ℤ) : Module.Basis (Fin (M.h f i)) k (M.H i) :=
    letI := hM.finite_H f i
    Module.finBasis k (M.H i)
  let b (j : ℤ) : Module.Basis (Fin (N.h g j)) k (N.H j) :=
    letI := hN.finite_H g j
    Module.finBasis k (N.H j)
  let e := kunnethIndexEquiv (M.h f) (N.h g)
    (fun _ hi => M.h_neg f hi) (fun _ hj => N.h_neg g hj) n
  refine (Module.finrank_eq_card_basis ((hK.basis a b n).reindex e)).trans ?_
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  exact Finset.sum_coe_sort (Finset.antidiagonal n) fun ij => M.h f ij.1 * N.h g ij.2

end SectionConjecture.Standard.Rosati
