import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import OAI.NumberTheory.ShaAV.Statement.Points
import SectionConjecture.PartI.LocalTower
import SectionConjecture.PartI.PointKummer
import TauCeti.Algebra.Module.Torsion.TateModule

/-!
# Local invariants of the Tate module vanish

Draft §8, "Descending the tests" (cutjoint.tex l.141–144): the geometric centralizer of an abelian
section "is zero over a number field or a finite extension of a local field, by finiteness of
rational torsion". We prove the local statement in the form `(T_p J)^U = 0` for an open subgroup
`U` of `G_{E_w}`, where `w` is a finite place of a number field `E`.

An open subgroup contains the absolute Galois group of a finite extension `M` of `E_w`. The levels
of a fixed Tate vector descend to a compatible division tower in `J(M)`. This tower vanishes, since
only zero is divisible by every positive integer in `J(M)`. The residue characteristic of `w` plays
no role.
-/

namespace SectionConjecture.PartI

open TauCeti IsDedekindDomain
open scoped _root_.NumberField

/-- Over a finite extension `L` of `ℚ_q`, only zero is divisible by every positive integer among
the `L`-points of an abelian variety over a subfield `k` (draft §8, cutjoint.tex l.141–144). The
spectral norm makes `L` a proper ultrametric normed field, so
`AV.Local.eq_zero_of_forall_nsmul_local` applies. -/
theorem eq_zero_of_forall_nsmul_padic (q : ℕ) [Fact q.Prime] {k L : Type} [Field k] [Field L]
    [Algebra k L] [Algebra ℚ_[q] L] [FiniteDimensional ℚ_[q] L] {J : SAV.AbVar k}
    (x : J.Point L) (hx : ∀ n : ℕ, 0 < n → ∃ y : J.Point L, n • y = x) : x = 0 := by
  let : NontriviallyNormedField L := spectralNorm.nontriviallyNormedField ℚ_[q] L
  let : NormedAlgebra ℚ_[q] L := spectralNorm.normedAlgebra ℚ_[q] L
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[q]
  have : ProperSpace L := FiniteDimensional.proper ℚ_[q] L
  exact AV.Local.eq_zero_of_forall_nsmul_local x hx

/-- **Descent to a finite extension.** For an open subgroup `U` of the absolute Galois group of
`C` there is a finite extension `M` of `C` such that every geometric point fixed by `U` is defined
over `M` (draft §8, cutjoint.tex l.141–144, "a finite extension of a local field"). -/
theorem exists_finiteDimensional_point_descent {k C : Type} [Field k] [Field C] [CharZero C]
    [Algebra k C] (U : OpenSubgroup (SAV.GK C)) :
    ∃ M : IntermediateField C (AlgebraicClosure C), FiniteDimensional C M ∧
      ∀ (J : SAV.AbVar k) (x : J.Point (AlgebraicClosure C)),
        (∀ g ∈ U, J.map (SAV.galHom k g) x = x) →
          ∃ y : J.Point M, J.map (M.val.restrictScalars k) y = x := by
  obtain ⟨M, hM, hMU⟩ := (krullTopology_mem_nhds_one_iff C (AlgebraicClosure C)
    (U : Set (SAV.GK C))).mp (U.isOpen.mem_nhds U.one_mem)
  refine ⟨M, hM, fun J x hx ↦ ?_⟩
  have hfix (a : AlgebraicClosure C)
      (ha : ∀ g : M.fixingSubgroup, SAV.galHom k g.val a = a) :
      a ∈ Set.range (M.val.restrictScalars k) := by
    have ham : a ∈ M := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
      exact fun g hg ↦ ha ⟨g, hg⟩
    exact ⟨⟨a, ham⟩, rfl⟩
  obtain ⟨y, hy⟩ := SAV.spec_descent_of_fixed (X := J.sch) (M.val.restrictScalars k)
    (fun g : M.fixingSubgroup ↦ SAV.galHom k g.val) hfix (Additive.toMul x)
    (fun g ↦ congrArg Additive.toMul (hx g.val (hMU g.property)))
  exact ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩

/-- **Fixed division towers vanish.** Let `C` be a finite extension of `ℚ_q`. A compatible tower of
`p`-power torsion points over the algebraic closure of `C` is zero if it is fixed by an open
subgroup of the absolute Galois group of `C` (draft §8, cutjoint.tex l.141–144). The prime `p` may
be equal to `q`. -/
theorem eq_zero_of_compatible_tower_of_openSubgroup (q : ℕ) [Fact q.Prime] {k C : Type} [Field k]
    [Field C] [Algebra k C] [Algebra ℚ_[q] C] [FiniteDimensional ℚ_[q] C] (J : SAV.AbVar k)
    (U : OpenSubgroup (SAV.GK C)) {p : ℕ} (hp : p.Prime)
    (x : ℕ → J.Point (AlgebraicClosure C))
    (hfix : ∀ n, ∀ g ∈ U, J.map (SAV.galHom k g) (x n) = x n)
    (hx0 : ∀ n, p ^ n • x n = 0) (hstep : ∀ n, p • x (n + 1) = x n) (n : ℕ) : x n = 0 := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[q] C).injective
  obtain ⟨M, _, hM⟩ := exists_finiteDimensional_point_descent (k := k) U
  have : FiniteDimensional ℚ_[q] M := Module.Finite.trans C M
  choose y hy using fun m : ℕ ↦ hM J (x m) (hfix m)
  have hinj := J.map_injective (M.val.restrictScalars k)
  have hy0 (m : ℕ) : p ^ m • y m = 0 := hinj (by rw [map_nsmul, hy, hx0, map_zero])
  have hys (m : ℕ) : p • y (m + 1) = y m := hinj (by rw [map_nsmul, hy, hy, hstep])
  have hzero : y n = 0 := eq_zero_of_compatible_tower (A := J.Point M)
    (eq_zero_of_forall_nsmul_padic q (J := J) (L := M)) hp y hy0 hys n
  rw [← hy n, hzero, map_zero]

variable {E FE : Type} [Field E] [NumberField E] [Field FE] [Algebra E FE]

/-- **Local invariants of the Tate module vanish** (draft §8, cutjoint.tex l.141–144: the geometric
centralizer of an abelian section is zero over "a finite extension of a local field, by finiteness
of rational torsion"). Let `w` be a finite place of the number field `E`, and let `U` be an open
subgroup of `G_{E_w}`. A vector of the `p`-adic Tate module of `J` that is fixed by the restrictions
to the algebraic constants of all elements of `U` is zero. There is no condition on `p` or on the
residue characteristic of `w`. -/
theorem local_tate_fixed_zero (J : SAV.AbVar E) (φE : AlgebraicClosure E ≃ₐ[E] Kbar E FE)
    (w : HeightOneSpectrum (𝓞 E)) (U : OpenSubgroup (SAV.GK (SAV.Place.finite w).Completion))
    (p : ℕ) [Fact p.Prime] (t : TateModule p (J.Point (Kbar E FE)))
    (ht : ∀ g ∈ U, TateModule.map
      (J.map (φE.autCongr (((SAV.Place.finite w).lift E).res g)).toAlgHom) t = t) :
    t = 0 := by
  obtain ⟨q, _, ι, -, hfin⟩ := exists_padic_finiteDimensional w
  let : Algebra ℚ_[q] (SAV.Place.finite w).Completion := ι.toAlgebra
  have : FiniteDimensional ℚ_[q] (SAV.Place.finite w).Completion := hfin
  -- The embedding of the constants intertwines local automorphisms with their restrictions.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Kbar E FE →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion,
      ∀ (g : SAV.GK (SAV.Place.finite w).Completion) (x : Kbar E FE),
        ψ ((φE.autCongr (((SAV.Place.finite w).lift E).res g)) x) = g (ψ x) := by
    refine ⟨((SAV.Place.finite w).lift E).top.comp φE.symm.toAlgHom, fun g x ↦ ?_⟩
    change ((SAV.Place.finite w).lift E).top
      (φE.symm (φE (((SAV.Place.finite w).lift E).res g (φE.symm x)))) =
        g (((SAV.Place.finite w).lift E).top (φE.symm x))
    rw [φE.symm_apply_apply]
    exact ((SAV.Place.finite w).lift E).res_spec g (φE.symm x)
  have hfix (n : ℕ) (g : SAV.GK (SAV.Place.finite w).Completion) (hg : g ∈ U) :
      J.map (SAV.galHom E g) (J.map ψ (TateModule.proj n t).val) =
        J.map ψ (TateModule.proj n t).val := by
    have h : J.map (φE.autCongr (((SAV.Place.finite w).lift E).res g)).toAlgHom
        (TateModule.proj n t).val = (TateModule.proj n t).val := by
      have h' := congrArg (fun a : TateModule p (J.Point (Kbar E FE)) ↦
        (TateModule.proj n a).val) (ht g hg)
      exact h'
    have hcomp : (SAV.galHom E g).comp ψ =
        ψ.comp (φE.autCongr (((SAV.Place.finite w).lift E).res g)).toAlgHom :=
      AlgHom.ext fun x ↦ (hψ g x).symm
    rw [← J.map_comp (SAV.galHom E g) ψ, hcomp, J.map_comp ψ, h]
  have htorsion (n : ℕ) : p ^ n • J.map ψ (TateModule.proj n t).val = 0 := by
    have h : p ^ n • (TateModule.proj n t).val = 0 :=
      AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n t).property
    rw [← map_nsmul, h, map_zero]
  have hstep (n : ℕ) : p • J.map ψ (TateModule.proj (n + 1) t).val =
      J.map ψ (TateModule.proj n t).val := by
    have h : p • (TateModule.proj (n + 1) t).val = (TateModule.proj n t).val :=
      congrArg Subtype.val (TateModule.proj_succ t n)
    rw [← map_nsmul, h]
  have hzero (n : ℕ) : J.map ψ (TateModule.proj n t).val = 0 :=
    eq_zero_of_compatible_tower_of_openSubgroup q J U (Fact.out : p.Prime)
      (fun m ↦ J.map ψ (TateModule.proj m t).val) hfix htorsion hstep n
  apply TateModule.ext
  intro n
  rw [map_zero]
  exact Subtype.ext (show (TateModule.proj n t).val = 0 from
    J.map_injective ψ ((hzero n).trans (map_zero (J.map ψ)).symm))

end SectionConjecture.PartI
