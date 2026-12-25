import SectionConjecture.PartI.Defect
import SectionConjecture.AbelianVarieties.Local.Existence
import SectionConjecture.Standard.OpenSubgroupTorsion

/-!
# Local logarithms over `EmbCp p σ`

`EmbCp p σ` is `ℂ_p` as a `K`-algebra through `σ`. Here it gets the norm of `ℂ_p`, and every
origin chart of an abelian variety over `K` gets a logarithm on all of `A(ℂ_p)`
(`EmbCp.exists_logarithm`), as the conclusion of Theorem 5.1 (`metrotower`) requires.

`OriginChart.exists_logarithm` does not apply, since `ℂ_p` is not locally compact. Properness
is used there only for recurrence (`AV.Local.returns`); the factorial limits exist over any
complete field (`AV.Local.hasLog_of_returns`). Recurrence over `ℂ_p` is `EmbCp.returns`.
-/

noncomputable section

namespace SectionConjecture

open AV

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

namespace EmbCp

variable (σ : K →+* ℂ_[p])

instance : NormedField (EmbCp p σ) := inferInstanceAs (NormedField ℂ_[p])
instance : IsUltrametricDist (EmbCp p σ) := inferInstanceAs (IsUltrametricDist ℂ_[p])
instance : CompleteSpace (EmbCp p σ) := inferInstanceAs (CompleteSpace ℂ_[p])
instance : CharZero (EmbCp p σ) := inferInstanceAs (CharZero ℂ_[p])

example : (NormedField.toField : Field (EmbCp p σ)) = instField σ := by
  with_reducible_and_instances rfl

example : (UniformSpace.toTopologicalSpace : TopologicalSpace (EmbCp p σ)) =
    instTopologicalSpace σ := by
  with_reducible_and_instances rfl

theorem norm_natCast_p_lt_one : ‖(p : EmbCp p σ)‖ < 1 := by
  change ‖(p : ℂ_[p])‖ < 1
  rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends,
    ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

/-- Every point of `A(ℂ_p)` has positive multiples in every coordinate neighbourhood of the
origin of a chart.

Source: Zarhin, *p-adic abelian integrals and commutative Lie groups*, J. Math. Sci. 81 (1996),
§1, Example (3) (arXiv alg-geom/9603006), after Coleman, with a proof from Raynaud's
uniformization: for an abelian variety over a complete subfield `K` of `ℂ_p`, `A(K)/U` is a
torsion group for every open subgroup `U` of `A(K)`. Small coordinate balls around the origin
contain such a `U` (`LogBound.SmallDivision.Disk`). Over a finite extension of `ℚ_p` this is
compactness (`AV.Local.small_multiple`); `ℂ_p` is not locally compact. For `K` a number field,
as in all uses, density of `A(ℚ̄_p)` in `A(ℂ_p)` reduces it to that case
(`Standard.exists_pos_nsmul_mem_of_isOpen`). -/
theorem returns [NumberField K] {A : SAV.AbVar K} (O : OriginChart A) (P : A.Point (EmbCp p σ)) :
    Local.Returns O P := by
  classical
  intro s₀ r hr
  obtain ⟨g, hg⟩ := Algebra.FiniteType.out (R := K) (A := O.R)
  let s := g ∪ s₀
  have hs : Algebra.adjoin K (s : Set O.R) = ⊤ := eq_top_iff.mpr (hg ▸
    Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left))
  obtain ⟨t, ht⟩ := Local.exists_smallRadius O (EmbCp p σ) hs
  have ht' : Local.SmallRadius O s (EmbCp p σ) (min t (r / 2)) :=
    ht.mono (lt_min ht.1 (half_pos hr)) (min_le_left _ _)
  let : Algebra K ℂ_[p] := σ.toAlgebra
  obtain ⟨n, hn, hP⟩ := Standard.exists_pos_nsmul_mem_of_isOpen O s hs
    (Local.symBallSubgroup O s (EmbCp p σ) ht') (Local.isOpen_symBall hs ht') P
  obtain ⟨x, hx, hnear⟩ := hP.1
  exact ⟨n, x, hn, hx, fun a ha => (hnear a (Finset.mem_union_right _ ha)).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self hr))⟩

/-- **Local logarithms over `ℂ_p`.** Every origin chart of an abelian variety over a number
field `K` has a logarithm on `A(ℂ_p)`, with `K` acting through `σ`. -/
theorem exists_logarithm [NumberField K] {A : SAV.AbVar K} (O : OriginChart A) :
    Nonempty (O.Logarithm (EmbCp p σ)) :=
  OriginChart.logarithm_of_exists fun P =>
    Local.hasLog_of_returns (Fact.out : p.Prime) (norm_natCast_p_lt_one σ) (returns σ O P)
      (Local.completeValues O P)

end EmbCp

end SectionConjecture

end
