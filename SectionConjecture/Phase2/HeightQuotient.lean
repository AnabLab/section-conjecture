import SectionConjecture.AbelianVarieties.ClosedDimension
import SectionConjecture.AbelianVarieties.NeronTate
import SectionConjecture.Foundations.AbVarBridge

/-!
# Bounded heights on quotient abelian varieties

The height decomposition in §2 of *The Abelian Zilber–Pink Conjecture*
allows a single bounded factor. We first detect whether such a factor
can occur, and if so choose a quotient of maximal dimension on which
the heights are bounded along a subsequence.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence Filter
open scoped MonObj

namespace SectionConjecture.Phase2

open AV

/-- A positive-dimensional quotient with a fixed projective embedding, for the bounded
factor in §2, `lemma:height-decomposition`. The kernel need not be connected. -/
structure HeightQuotient {k : Type} [Field k] (G : AbVar k) where
  A : AbVar k
  pos : 0 < A.dim
  f : G.sch ⟶ A.sch
  isMonHom : IsMonHom f
  surj : Function.Surjective f.left
  σ : Type
  finite : Finite σ
  L : A.sch.left.Line
  s : σ → A.sch.left.Raw
  hs : L.Generates s
  immersion : IsImmersion (prod.lift A.sch.hom hs.hom)

variable {k : Type} [Field k] {G : AbVar k}

/-- The projective Weil height of the image of `x`. Over the algebraic numbers, ample
comparison in both directions and the bounded difference between Weil and canonical
heights for a symmetric ample bundle give the same boundedness test as in §2. -/
noncomputable def HeightQuotient.height [CharZero k] (Q : HeightQuotient G) (x : G.Point k) : ℝ :=
  AV.weilHeight Q.s (Additive.ofMul (Additive.toMul x ≫ Q.f) : Q.A.Point k)

/-- The dimension bound for the maximal quotient choice in §2, `lemma:height-decomposition`.
The quotient map is a closed surjection by properness. -/
theorem HeightQuotient.dim_le (Q : HeightQuotient G) : Q.A.dim ≤ G.dim := by
  have : IsProper (Q.f.left ≫ Q.A.sch.hom) := by rw [Q.f.w]; infer_instance
  have : IsProper Q.f.left := IsProper.of_comp _ Q.A.sch.hom
  have hG := G.toTC.finrank_tangentSpace_eq_dim
  exact (AV.topologicalKrullDim_surjection Q.f.left.continuous Q.f.left.isClosedMap
    Q.surj hG.ge).trans hG.le

/-- Preliminary to §2, `lemma:height-decomposition`. Either every quotient height tends
to infinity or a quotient of maximal dimension has bounded height on a subsequence.
Heights on all larger-dimensional quotients diverge along the original sequence. -/
theorem heightQuotient_dichotomy [CharZero k] (x : ℕ → G.Point k) :
    (∀ Q : HeightQuotient G, Tendsto (fun i => Q.height (x i)) atTop atTop) ∨
    ∃ (Q : HeightQuotient G) (M : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i, Q.height (x (φ i)) ≤ M) ∧
      (∀ R : HeightQuotient G, Q.A.dim < R.A.dim →
        Tendsto (fun i => R.height (x i)) atTop atTop) := by
  classical
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨Q₀, h₀⟩ := not_forall.mp h
  have dim_nat (Q : HeightQuotient G) :
      ∃ n ≤ Module.finrank k G.toTC.TangentSpace, Q.A.dim = n := by
    have hd := Q.A.toTC.finrank_tangentSpace_eq_dim
    refine ⟨_, ?_, hd.symm⟩
    exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp
      (hd.le.trans (Q.dim_le.trans G.toTC.finrank_tangentSpace_eq_dim.ge)))
  let P (n : ℕ) := ∃ Q : HeightQuotient G, Q.A.dim = n ∧
    ¬ Tendsto (fun i => Q.height (x i)) atTop atTop
  obtain ⟨d₀, hle₀, hd₀⟩ := dim_nat Q₀
  have hp₀ : P d₀ := ⟨Q₀, hd₀, h₀⟩
  obtain ⟨Q, hd, hQ⟩ := Nat.findGreatest_spec hle₀ hp₀
  rw [tendsto_atTop] at hQ
  obtain ⟨M, hM⟩ := not_forall.mp hQ
  obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hM)
  refine ⟨Q, M, φ, hφ, fun i => (not_le.mp (hb i)).le, ?_⟩
  intro R hlt
  by_contra hR
  obtain ⟨d, hle, he⟩ := dim_nat R
  have hp : P d := ⟨R, he, hR⟩
  rw [hd, he] at hlt
  exact (ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp hlt)).not_ge
    (Nat.le_findGreatest hle hp)

end SectionConjecture.Phase2
