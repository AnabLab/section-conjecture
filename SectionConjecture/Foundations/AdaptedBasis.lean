import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Bases adapted to a saturated submodule

Step A of the proof of Proposition 4.4 for `Γ`, `μ'` and `(L, W)` (#1024; layer.tex: "Split the
free quotient `T → U` and choose a basis of `L` whose first vector reduces into `W ∖ {0}`").

* `exists_basis_sum`: a basis of `N` and a basis of the free quotient `M ⧸ N` give a basis of
  `M` indexed by the sum, extending the first and lifting the second.
* `exists_basis_adapted`: over `ℤ_p`, let `L ≤ V` with `V ⧸ L` torsion-free, `rank L = r + 1`,
  `rank (V ⧸ L) = f`, and `w ∈ L ∖ pL`. Then `V` has a basis indexed by `(Unit ⊕ Fin r) ⊕ Fin f`
  whose first vector is `w` and whose first `r + 1` vectors span `L`.
-/

noncomputable section

open Module
open scoped Pointwise

namespace SectionConjecture.Foundations

section Sum

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (N : Submodule R M)
  {κ ι : Type*}

/-- **A basis extending a basis of `N` and lifting a basis of `M ⧸ N`.** Since `M ⧸ N` is free,
`N.mkQ` has a section `s`, and `x ↦ (x − s (mkQ x), mkQ x)` identifies `M` with `N × M ⧸ N`. -/
theorem exists_basis_sum (c : Basis κ R N) (b : Basis ι R (M ⧸ N)) :
    ∃ e : Basis (κ ⊕ ι) R M, (∀ k, e (Sum.inl k) = c k) ∧ ∀ i, N.mkQ (e (Sum.inr i)) = b i := by
  classical
  have : Module.Free R (M ⧸ N) := Module.Free.of_basis b
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  have hs' : ∀ y, N.mkQ (s y) = y := fun y ↦ LinearMap.congr_fun hs y
  have hz : ∀ y : N, N.mkQ (y : M) = 0 := fun y ↦ (Submodule.Quotient.mk_eq_zero N).mpr y.2
  -- The map `M → N` along the section.
  let πN : M →ₗ[R] N := LinearMap.codRestrict N (LinearMap.id - s ∘ₗ N.mkQ) fun x ↦ by
    rw [← Submodule.Quotient.mk_eq_zero, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Submodule.Quotient.mk_sub]
    exact sub_eq_zero.mpr (hs' _).symm
  let φ : M ≃ₗ[R] N × (M ⧸ N) :=
    { toFun := fun x ↦ (πN x, N.mkQ x)
      invFun := fun y ↦ (y.1 : M) + s y.2
      map_add' := fun x y ↦ by simp
      map_smul' := fun a x ↦ by simp
      left_inv := fun x ↦ by simp [πN]
      right_inv := fun y ↦ by
        have h1 : N.mkQ ((y.1 : M) + s y.2) = y.2 := by
          rw [map_add, hz, zero_add, hs']
        refine Prod.ext (Subtype.ext ?_) h1
        change (y.1 : M) + s y.2 - s (N.mkQ ((y.1 : M) + s y.2)) = y.1
        rw [h1, add_sub_cancel_right] }
  refine ⟨(c.prod b).map φ.symm, fun k ↦ ?_, fun i ↦ ?_⟩
  · simp [φ, Basis.prod_apply]
  · simp only [Basis.map_apply, Basis.prod_apply, Sum.elim_inr, LinearEquiv.coe_mk,
      LinearEquiv.symm_mk, φ]
    simp [hs']

end Sum

section Adapted

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
  [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]

/-- Over `ℤ_p`, a nonunit is divisible by `p`. -/
theorem _root_.PadicInt.dvd_of_not_isUnit {p : ℕ} [Fact p.Prime] {c : ℤ_[p]} (hc : ¬ IsUnit c) :
    (p : ℤ_[p]) ∣ c := by
  have h : c ∈ IsLocalRing.maximalIdeal ℤ_[p] := hc
  rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h

/-- **`ℤ_p w` is saturated** in a torsion-free `ℤ_p`-module `L` when `w ∉ pL`: if `p x ∈ ℤ_p w`
then `x ∈ ℤ_p w`. -/
theorem mem_span_of_p_smul_mem {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    [Module.IsTorsionFree ℤ_[p] L] {w : L} (hw : w ∉ (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] L))
    {x : L} (hx : (p : ℤ_[p]) • x ∈ ℤ_[p] ∙ w) : x ∈ ℤ_[p] ∙ w := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  by_cases hu : IsUnit c
  · exfalso
    obtain ⟨u, rfl⟩ := hu
    refine hw ⟨(↑u⁻¹ : ℤ_[p]) • x, Submodule.mem_top, ?_⟩
    change (p : ℤ_[p]) • ((↑u⁻¹ : ℤ_[p]) • x) = w
    rw [smul_comm, ← hc, smul_smul, Units.inv_mul, one_smul]
  · obtain ⟨c', rfl⟩ := PadicInt.dvd_of_not_isUnit hu
    have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have : x = c' • w := by
      refine smul_right_injective L hp ?_
      simp only [← hc, mul_smul]
    exact this ▸ Submodule.smul_mem _ c' (Submodule.mem_span_singleton_self w)

/-- The quotient by `ℤ_p w` is torsion-free when `w ∉ pL`. -/
theorem isTorsionFree_quotient_span {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    [Module.IsTorsionFree ℤ_[p] L] {w : L} (hw : w ∉ (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] L)) :
    Module.IsTorsionFree ℤ_[p] (L ⧸ (ℤ_[p] ∙ w)) := by
  have hpow : ∀ (k : ℕ) (y : L), (p : ℤ_[p]) ^ k • y ∈ ℤ_[p] ∙ w → y ∈ ℤ_[p] ∙ w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro y hy
      refine ih y (mem_span_of_p_smul_mem hw ?_)
      rwa [smul_smul, ← pow_succ']
  refine Module.IsTorsionFree.of_smul_eq_zero fun r m hrm ↦ ?_
  by_cases hr : r = 0
  · exact Or.inl hr
  refine Or.inr ?_
  induction m using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hrm
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨u, v, rfl⟩ : ∃ (u : ℤ_[p]ˣ) (v : ℕ), r = u * (p : ℤ_[p]) ^ v :=
      ⟨_, _, PadicInt.unitCoeff_spec hr⟩
    refine hpow v x ?_
    have := Submodule.smul_mem _ (↑u⁻¹ : ℤ_[p]) hrm
    rwa [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at this

omit [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V] in
/-- `N.mkQ v` in the basis of `M ⧸ N` that `exists_basis_sum` lifts: the coordinates of `v` at the
lifted vectors. -/
theorem mkQ_eq_sum_of_basis_sum {N : Submodule ℤ_[p] V} {κ ι : Type*} [Fintype κ] [Fintype ι]
    (e : Basis (κ ⊕ ι) ℤ_[p] V) (b : Basis ι ℤ_[p] (V ⧸ N)) (he : ∀ k, e (Sum.inl k) ∈ N)
    (hb : ∀ i, N.mkQ (e (Sum.inr i)) = b i) (v : V) :
    N.mkQ v = ∑ i, e.repr v (Sum.inr i) • b i := by
  conv_lhs => rw [← e.sum_repr v]
  rw [map_sum, Fintype.sum_sum_type]
  simp only [map_smul, hb]
  rw [Finset.sum_eq_zero fun k _ ↦ by
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr (he k), smul_zero], zero_add]

/-- **A basis adapted to a saturated submodule and a vector in it** (layer.tex: "choose a basis
of `L` whose first vector reduces into `W ∖ {0}`"). Let `L ≤ V` with `V ⧸ L` torsion-free,
`rank L = r + 1`, `rank (V ⧸ L) = f`, and `w ∈ L ∖ pL`. Then `V` has a basis indexed by
`(Unit ⊕ Fin r) ⊕ Fin f` whose first vector is `w` and such that `v ∈ L` iff the coordinates of `v`
at `Fin f` vanish. -/
theorem exists_basis_adapted (L : Submodule ℤ_[p] V) [Module.IsTorsionFree ℤ_[p] (V ⧸ L)]
    {r f : ℕ} (hr : finrank ℤ_[p] L = r + 1) (hf : finrank ℤ_[p] (V ⧸ L) = f)
    {w : V} (hw : w ∈ L) (hwp : w ∉ (p : ℤ_[p]) • L) :
    ∃ e : Basis ((Unit ⊕ Fin r) ⊕ Fin f) ℤ_[p] V,
      e (Sum.inl (Sum.inl ())) = w ∧ ∀ v, v ∈ L ↔ ∀ j, e.repr v (Sum.inr j) = 0 := by
  classical
  let w' : L := ⟨w, hw⟩
  have hw' : w' ∉ (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] L) := by
    rintro ⟨y, -, hy⟩
    refine hwp ⟨(y : V), y.2, ?_⟩
    exact congrArg Subtype.val hy
  have hw0 : w' ≠ 0 := fun h ↦ hw' (h ▸ Submodule.zero_mem _)
  -- the basis `{w}` of `ℤ_p w`
  let cN : Basis Unit ℤ_[p] (ℤ_[p] ∙ w') :=
    (Basis.span (linearIndependent_unique_iff.mpr hw0 : LinearIndependent ℤ_[p] fun _ : Unit ↦ w')).map
      (LinearEquiv.ofEq _ _ (by rw [Set.range_const]))
  have hcN : ((cN () : ℤ_[p] ∙ w') : L) = w' := by
    simp [cN, Basis.span_apply]
  -- a basis of `L ⧸ ℤ_p w`, free of rank `r`
  have := isTorsionFree_quotient_span hw'
  have hrank : finrank ℤ_[p] (L ⧸ (ℤ_[p] ∙ w')) = r := by
    have h := Submodule.finrank_quotient_add_finrank (ℤ_[p] ∙ w')
    rw [finrank_eq_card_basis cN, Fintype.card_unit, hr] at h
    omega
  let bL : Basis (Fin r) ℤ_[p] (L ⧸ (ℤ_[p] ∙ w')) := Module.finBasisOfFinrankEq _ _ hrank
  obtain ⟨cL, hcL, -⟩ := exists_basis_sum (ℤ_[p] ∙ w') cN bL
  -- a basis of `V ⧸ L`, free of rank `f`
  let bV : Basis (Fin f) ℤ_[p] (V ⧸ L) := Module.finBasisOfFinrankEq _ _ hf
  obtain ⟨e, he, heV⟩ := exists_basis_sum L cL bV
  refine ⟨e, ?_, fun v ↦ ?_⟩
  · rw [he, hcL, hcN]
  · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
      mkQ_eq_sum_of_basis_sum e bV (fun k ↦ by rw [he]; exact (cL k).2) heV v]
    constructor
    · intro h j
      have := congrArg (fun x ↦ bV.repr x j) h
      simpa [Finsupp.single_apply] using this
    · intro h
      simp [h]

end Adapted

end SectionConjecture.Foundations
