import SectionConjecture.AbelianVarieties.Tate
import SectionConjecture.PartI.Defect
import SectionConjecture.LogBound.Extension.Algebraic
import OAI.NumberTheory.Transcendence.MixedTate.Andre.Integral
import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual
import OAI.NumberTheory.ShaAV.Torus.Basic

/-!
# The rank of the Tate module of an abelian variety

Item A6 of the Theorem 5.1 work list (#557). Theorem 5.1 (`thm:metrotower`, splitglobal.tex
l.50–53) uses `T = T_p J_X`, a free `ℤ_p`-module of rank `2g`, with `T/p^nT` the deck group
`J_X[p^n]` of `C_n`. The Tate module with its continuous Galois action is
`Standard.integralTateRep` (`Standard/TateLogarithms.lean`); `AV.tate_card` gives the cardinality
of its levels for some exponent. This file states that the exponent is twice the dimension.

Over a field `k` with an embedding `k → ℂ`, the complex points of `A` are a real torus of
dimension `2 dim A` (openai/math's integral markings `AGp.Mark.torus`), so their `n`-torsion has
`n ^ (2 dim A)` points (`TateRank.card_torsion_complex`). Multiplication by `n` is étale, so the
`n`-torsion does not grow under extensions of algebraically closed fields
(`TateRank.card_torsion_eq_of_algHom`). This proves the count when the ground field embeds in
`ℂ` (`card_tateModuleLevel_eq_of_ringHom`). The general case descends `A` to a subfield that
embeds in `ℂ` (`TateRank.exists_complex_descent`).
-/

namespace SectionConjecture.Standard

open SAV TauCeti AlgebraicGeometry OAI.NumberTheory.Transcendence
open SectionConjecture.LogBound.Vertical (model model_abVar points points_map base base_map
  model_dimension)

noncomputable section

namespace TateRank

variable {k : Type} [Field k] [CharZero k] (B : SAV.AbVar k)

omit [CharZero k] in
/-- The dimension of `B` is the dimension of its Lie algebra. -/
theorem dimNat_eq : B.dimNat = (model B).dim := by
  have h := model_dimension B
  change (WithBot.unbotD 0 (topologicalKrullDim B.sch.left)).toNat = _
  rw [h]
  simp

omit [CharZero k] in
/-- The `n`-torsion of the complex points of `B` has `n ^ (2 dim B)` points: the complex points
form a real torus of dimension `2 dim B`. -/
theorem card_torsion_complex [Algebra k ℂ] {n : ℕ} (hn : 0 < n) :
    Nat.card {x : B.Point ℂ // n • x = 0} = n ^ (2 * (model B).dim) := by
  let := AGp.ExpTheory.assembled
  obtain ⟨m, hm⟩ := (model_abVar B).exists_mark_dim (base k ℂ)
  let e : B.Point ℂ ≃+ SAV.Torus (model B).dim :=
    (points B ℂ).trans (m.torus (model_abVar B).toGood hm).symm
  have : NeZero n := ⟨hn.ne'⟩
  rw [← Nat.card_zmod n, ← Nat.card_fin (2 * (model B).dim), ← Nat.card_fun, Nat.card_zmod]
  exact Nat.card_congr ((Equiv.subtypeEquivRight fun x => AddMonoidHom.mem_ker.symm).trans
    (SAV.Torus.torsionEquiv e n hn).toEquiv)

/-- The `n`-torsion does not grow under an extension of an algebraically closed field. -/
theorem card_torsion_eq_of_algHom {L M : Type} [Field L] [Algebra k L] [IsAlgClosed L] [Field M]
    [Algebra k M] (f : L →ₐ[k] M) {n : ℕ} (hn : 0 < n) :
    Nat.card {x : B.Point M // n • x = 0} = Nat.card {x : B.Point L // n • x = 0} := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun y : {x : B.Point L // n • x = 0} => (⟨B.map f y, by rw [← map_nsmul, y.2, map_zero]⟩ :
      {x : B.Point M // n • x = 0})) ⟨fun x y h => ?_, fun x => ?_⟩)).symm
  · apply Subtype.ext
    apply (points B L).injective
    apply AGp.map_field_injective (model B) f.toRingHom (base_map f)
    rw [← points_map, ← points_map]
    exact congrArg (fun z => points B M z.val) h
  · obtain ⟨y, hy, e⟩ := PowAPI.desc B hn f x.val x.2
    exact ⟨⟨y, hy⟩, Subtype.ext e⟩

/-- The `n`-torsion over an algebraically closed field has `n ^ (2 dim B)` points, if `k` embeds
in `ℂ`. -/
theorem card_torsion_of_ringHom (ι : k →+* ℂ) (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
    {n : ℕ} (hn : 0 < n) :
    Nat.card {x : B.Point K // n • x = 0} = n ^ (2 * B.dimNat) := by
  let : Algebra k ℂ := ι.toAlgebra
  rw [card_torsion_eq_of_algHom B (IsAlgClosed.lift : AlgebraicClosure k →ₐ[k] K) hn,
    ← card_torsion_eq_of_algHom B (IsAlgClosed.lift : AlgebraicClosure k →ₐ[k] ℂ) hn,
    card_torsion_complex B hn, dimNat_eq]

/-- The levels of the Tate module are the `p ^ n`-torsion subgroups. -/
theorem card_tateModuleLevel (M : Type) [AddCommGroup M] (p n : ℕ) :
    Nat.card (TateModuleLevel p M n) = Nat.card {x : M // (p ^ n) • x = 0} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => AddSubgroup.torsionBy.nsmul_iff)

end TateRank

open TateRank

variable {F : Type} [Field F] [CharZero F] (A : SAV.AbVar F)
  (K : Type) [Field K] [Algebra F K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime]

/-- The levels of the Tate module have `p ^ (2 n dim A)` points when the ground field embeds
in `ℂ`. -/
theorem card_tateModuleLevel_eq_of_ringHom (ι : F →+* ℂ) :
    ∀ n, Nat.card (TateModuleLevel p (A.Point K) n) = (p ^ n) ^ (2 * A.dimNat) := fun n => by
  rw [card_tateModuleLevel, card_torsion_of_ringHom A ι K (pow_pos (Fact.out : p.Prime).pos n)]

namespace TateRank

/-- **Standard result (descent to a subfield of `ℂ`).** An abelian variety over a field of
characteristic zero is the base change of an abelian variety over a subfield that embeds in `ℂ`:
the equations and the group law involve finitely many coefficients, so `A` is defined over a
finitely generated extension `k` of `ℚ`, which embeds in `ℂ`; properness and geometric
integrality descend. A. Grothendieck, *EGA IV₃*, Publ. Math. IHÉS 28 (1966), Théorème 8.8.2,
Proposition 8.9.1 and Théorème 8.10.5; J. S. Milne, *Abelian Varieties* (in *Arithmetic
Geometry*, Springer, 1986), Remark 8.4 (the Lefschetz principle for the torsion count).

Searched Mathlib, TauCeti and openai/math: no spreading out of schemes of finite presentation
over a field to a finitely generated subfield. -/
theorem exists_complex_descent :
    ∃ (k : Type) (_ : Field k) (j : k →+* F) (_ : k →+* ℂ) (B : SAV.AbVar k),
      Nonempty (AGp.Cart (Sp.map j) (model A) (model B)) := by
  sorry

end TateRank

/-- Over an algebraically closed field of characteristic zero, the
`p^n`-torsion of an abelian variety of dimension `g` has `p^{2gn}` points. D. Mumford,
*Abelian Varieties*, 2nd ed., Oxford University Press, 1974, §4, Application 2;
J. S. Milne, *Abelian Varieties* (in *Arithmetic Geometry*, Springer, 1986),
Theorem 8.2 and Remark 8.4. -/
theorem card_tateModuleLevel_eq :
    ∀ n, Nat.card (TateModuleLevel p (A.Point K) n) = (p ^ n) ^ (2 * A.dimNat) := by
  intro n
  obtain ⟨k, _, j, ι, B, ⟨a⟩⟩ := exists_complex_descent A
  have : CharZero k := j.charZero
  let : Algebra k K := ((algebraMap F K).comp j).toAlgebra
  have e : (Sp.map j).pt (base F K) = base k K := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    rfl
  let E : A.Point K ≃+ B.Point K := (points A K).trans ((a.pt e).trans (points B K).symm)
  have hd : A.dimNat = B.dimNat := by
    rw [dimNat_eq, dimNat_eq, ← AGp.finrank_lie_eq (model A) (base F F),
      ← AGp.finrank_lie_eq (model B) ((Sp.map j).pt (base F F))]
    exact (a.d rfl).finrank_eq
  rw [card_tateModuleLevel, hd,
    ← card_torsion_of_ringHom B ι K (pow_pos (Fact.out : p.Prime).pos n)]
  exact Nat.card_congr (E.toEquiv.subtypeEquiv fun x => by
    rw [← E.map_eq_zero_iff, map_nsmul]; rfl)

end

end SectionConjecture.Standard
