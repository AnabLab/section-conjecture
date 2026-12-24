import SectionConjecture.Standard.LocalKummer
import Mathlib.Tactic.Module

/-!
# Saturation of the integral Kummer image

Step KS of the plan for Theorem 5.1 (#557, #712): over a finite extension `L` of `ℚ_p`, the
integral Kummer image `kummerImage A L p` is saturated in `H¹(G_L, T_pA)`, that is, the quotient
is a torsion-free `ℤ_p`-module. Lemma 5.3 (`lem:kcost`, `splitglobal.tex` l.472–508) uses it, in
the form that `PartI/DefectCounting.lean` takes as a hypothesis.

The proof is at the level of cocycles and uses no finiteness of Galois cohomology: if
`p x = κ(P)` then `x = κ(R)` with `p R = P` (`exists_kummer_eq_of_nsmul_eq`), and every element
of `kummerImage A L p` is `κ(P)` modulo `p · kummerImage A L p` (`exists_kummer_add_smul_of_mem`).
-/

open TauCeti SAV

namespace SectionConjecture.Standard

variable {k : Type} [Field k] [CharZero k] (A : AbVar k) (L : Type) [Field L] [Algebra k L]
  (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]

variable {A L p}

omit [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] in
/-- If `p • x` is the Kummer class of `P ∈ A(L)`, then `x` is the Kummer class of a point `R` with
`p R = P`. A cocycle `f` of `x` satisfies `p f = (σ ↦ (σ Q_n - Q_n)_n)` for a division tower `Q` of
`P` (adjusted by a coboundary); reading levels, `f` is the Kummer cocycle of the shifted tower
`(Q_{n+1})_n`, whose first term is fixed by `G_L` since `A[p^0] = 0`. -/
theorem exists_kummer_eq_of_nsmul_eq {x : continuousCohomology 1 (tateRep A L p)}
    {P : A.Point L} (h : p • x = kummer A L p P) : ∃ R, kummer A L p R = x := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨f, rfl⟩ := cocycleClass_surjective (continuous_tateRep A L p) x
  set Q : kummerTowers A L p := ⟨_, divTower_mem P⟩
  rw [kummer_eq P Q rfl, kummerTowerClass, AddMonoidHom.comp_apply, ← map_nsmul, ← sub_eq_zero,
    ← map_sub, cocycleClass_eq_zero_iff] at h
  obtain ⟨t, ht⟩ := h
  let q : ℕ → A.Point (AlgebraicClosure L) := Q
  let tn : ℕ → A.Point (AlgebraicClosure L) := fun n ↦
    (TateModule.proj n (t : TateMod A L p) : A.Point (AlgebraicClosure L))
  let fn : Field.absoluteGaloisGroup L → ℕ → A.Point (AlgebraicClosure L) := fun σ n ↦
    (TateModule.proj n ((f : _ → tateRep A L p) σ : TateMod A L p) : A.Point (AlgebraicClosure L))
  have key (σ : Field.absoluteGaloisGroup L) (n : ℕ) :
      fn σ n = A.act (K := L) σ (q (n + 1) + tn (n + 1)) - (q (n + 1) + tn (n + 1)) := by
    have e := congrArg (fun y : tateRep A L p ↦
      (TateModule.proj (n + 1) (y : TateMod A L p) : A.Point (AlgebraicClosure L))) (ht σ)
    have hsub (m : ℕ) (a b : tateRep A L p) :
        (TateModule.proj m (a - b) : A.Point (AlgebraicClosure L)) =
          (TateModule.proj m a : A.Point (AlgebraicClosure L)) - TateModule.proj m b :=
      congrArg Subtype.val
        (map_sub (TateModule.proj (p := p) (A := A.Point (AlgebraicClosure L)) m) a b)
    have hsmul (m : ℕ) (a : tateRep A L p) :
        (TateModule.proj m (p • a) : A.Point (AlgebraicClosure L)) =
          p • (TateModule.proj m a : A.Point (AlgebraicClosure L)) :=
      congrArg Subtype.val
        (map_nsmul (TateModule.proj (p := p) (A := A.Point (AlgebraicClosure L)) m) p a)
    have e1 : (TateModule.proj (n + 1) ((((p • f - kummerCocycle Q : contZ1 (tateRep A L p)) :
        _ → tateRep A L p) σ : tateRep A L p) : TateMod A L p) : A.Point (AlgebraicClosure L)) =
        p • fn σ (n + 1) - (A.act (K := L) σ (q (n + 1)) - q (n + 1)) := by
      rw [show ((p • f - kummerCocycle Q : contZ1 (tateRep A L p)) : _ → tateRep A L p) σ =
        p • (f : _ → tateRep A L p) σ -
          ((kummerCocycle Q : contZ1 (tateRep A L p)) : _ → tateRep A L p) σ from rfl,
        hsub, hsmul]
      rfl
    have e2 : (TateModule.proj (n + 1) (((tateRep A L p).ρ σ t - t : tateRep A L p) :
        TateMod A L p) : A.Point (AlgebraicClosure L)) =
        A.act (K := L) σ (tn (n + 1)) - tn (n + 1) := by
      rw [hsub, proj_tateRep]
    have e3 : p • fn σ (n + 1) = fn σ n := congrArg Subtype.val (TateModule.proj_succ _ n)
    have e' : p • fn σ (n + 1) - (A.act (K := L) σ (q (n + 1)) - q (n + 1)) =
        A.act (K := L) σ (tn (n + 1)) - tn (n + 1) := e1.symm.trans (e.trans e2)
    rw [← e3, map_add, sub_eq_iff_eq_add.mp e']
    abel
  let R : ℕ → A.Point (AlgebraicClosure L) := fun n ↦ q (n + 1) + tn (n + 1)
  have hR : R ∈ kummerTowers A L p := by
    refine ⟨fun n ↦ ?_, fun σ ↦ ?_⟩
    · have ht' : p • tn (n + 2) = tn (n + 1) :=
        congrArg Subtype.val (TateModule.proj_succ (t : TateMod A L p) (n + 1))
      change p • (q (n + 2) + tn (n + 2)) = q (n + 1) + tn (n + 1)
      rw [smul_add, ht', Q.2.1 (n + 1)]
    · have h0 : fn σ 0 = 0 := by
        have h1 := AddSubgroup.torsionBy.nsmul_iff.mp
          (TateModule.proj 0 ((f : _ → tateRep A L p) σ : TateMod A L p)).2
        exact (one_smul ℕ (fn σ 0)).symm.trans
          ((congrArg (· • fn σ 0) (pow_zero p).symm).trans h1)
      have h1 := key σ 0
      rw [h0, eq_comm, sub_eq_zero] at h1
      exact h1
  obtain ⟨R', hR'⟩ := A.descent (K := L) (R 0) hR.2
  refine ⟨R', ?_⟩
  rw [kummer_eq R' ⟨R, hR⟩ hR'.symm]
  change cocycleClass _ (kummerCocycle ⟨R, hR⟩) = cocycleClass _ f
  congr 1
  exact Subtype.ext (funext fun σ ↦ TateModule.ext fun n ↦ Subtype.ext (key σ n).symm)

omit [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] in
/-- Every element of `kummerImage A L p` is `κ(P) + p z` with `z ∈ kummerImage A L p`: a `p`-adic
coefficient is an integer modulo `p`. -/
theorem exists_kummer_add_smul_of_mem {y : continuousCohomology 1 (tateRep A L p)}
    (hy : y ∈ kummerImage A L p) :
    ∃ P, ∃ z ∈ kummerImage A L p, y = kummer A L p P + (p : ℤ_[p]) • z := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨P, rfl⟩ := hy
    exact ⟨P, 0, zero_mem _, by simp⟩
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | add y y' _ _ ih ih' =>
    obtain ⟨P, z, hz, rfl⟩ := ih
    obtain ⟨P', z', hz', rfl⟩ := ih'
    exact ⟨P + P', z + z', add_mem hz hz', by rw [map_add, smul_add]; abel⟩
  | smul c y _ ih =>
    obtain ⟨P, z, hz, rfl⟩ := ih
    obtain ⟨m, -, hm⟩ := PadicInt.exists_mem_range c
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hm
    obtain ⟨d, hd⟩ := hm
    obtain rfl : c = d * p + m := by rw [hd]; ring
    refine ⟨m • P, d • kummer A L p P + (d * p + m) • z,
      add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, rfl⟩)) (Submodule.smul_mem _ _ hz),
      ?_⟩
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    module

omit [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] in
/-- `kummerImage A L p` is `p`-saturated: `p x ∈ kummerImage A L p` implies
`x ∈ kummerImage A L p`. -/
theorem mem_kummerImage_of_p_smul_mem {x : continuousCohomology 1 (tateRep A L p)}
    (hx : (p : ℤ_[p]) • x ∈ kummerImage A L p) : x ∈ kummerImage A L p := by
  obtain ⟨P, z, hz, hPz⟩ := exists_kummer_add_smul_of_mem hx
  obtain ⟨R, hR⟩ := exists_kummer_eq_of_nsmul_eq (x := x - z) (P := P) (by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], smul_sub, hPz]
    abel)
  rw [← sub_add_cancel x z, ← hR]
  exact add_mem (Submodule.subset_span ⟨R, rfl⟩) hz

/-- **Standard result.** For a finite extension `L` of `ℚ_p`, the integral Kummer image
`kummerImage A L p` is saturated in `H¹(G_L, T_pA)`: the quotient is a torsion-free
`ℤ_p`-module.

For each `n` the Kummer sequence `0 → A(L)/p^n → H¹(L, A[p^n]) → H¹(L, A)[p^n] → 0` consists
of finite groups, since `H¹(L, A[p^n])` is finite (J.-P. Serre, *Galois Cohomology*, Ch. II,
§5.2, Proposition 14). So its inverse limit is exact:
`0 → A(L)^∧_p → lim H¹(L, A[p^n]) → T_p H¹(L, A) → 0`. The middle term is the continuous
cohomology `H¹(G_L, T_pA)` (J. Tate, *Relations between K₂ and Galois cohomology*, Invent.
Math. 36 (1976), §2, Proposition 2.2), and the first map is the Kummer map. Its image is
`kummerImage A L p`: `A(L)^∧_p` is a finitely generated `ℤ_p`-module, generated by points of
`A(L)` by Nakayama's lemma. A Tate module `T_p M = lim M[p^n]` has no `p`-torsion, so the
quotient by `kummerImage A L p` is torsion-free. -/
theorem isTorsionFree_quotient_kummerImage :
    Module.IsTorsionFree ℤ_[p] (continuousCohomology 1 (tateRep A L p) ⧸ kummerImage A L p) := by
  have hpow (n : ℕ) (x : continuousCohomology 1 (tateRep A L p))
      (hx : (p : ℤ_[p]) ^ n • x ∈ kummerImage A L p) : x ∈ kummerImage A L p := by
    induction n with
    | zero => simpa using hx
    | succ n ih => exact ih (mem_kummerImage_of_p_smul_mem (by rwa [← mul_smul, ← pow_succ']))
  refine .of_smul_eq_zero fun r y hr ↦ ?_
  by_cases h0 : r = 0
  · exact .inl h0
  refine .inr ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hr
  rw [Submodule.Quotient.mk_eq_zero]
  rw [PadicInt.unitCoeff_spec h0, mul_smul] at hr
  refine hpow r.valuation x ?_
  have := Submodule.smul_mem _ (↑(PadicInt.unitCoeff h0)⁻¹ : ℤ_[p]) hr
  rwa [smul_smul, Units.inv_mul, one_smul] at this

end SectionConjecture.Standard
