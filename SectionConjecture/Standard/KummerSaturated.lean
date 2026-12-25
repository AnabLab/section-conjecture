import SectionConjecture.Standard.CocycleRepresentatives
import SectionConjecture.Standard.LocalKummer

/-!
# Saturation of the integral Kummer image

Step KS of the plan for Theorem 5.1 (#557, #712): over a finite extension `L` of `ℚ_p`, the
integral Kummer image `kummerImage A L p` is saturated in `H¹(G_L, T_pA)`, that is, the quotient
is a torsion-free `ℤ_p`-module. Lemma 5.3 (`lem:kcost`, `splitglobal.tex` l.472–508) uses it, in
the form that `PartI/DefectCounting.lean` takes as a hypothesis.
-/

open TauCeti SAV

namespace SectionConjecture.Standard

/-- Reducing the coefficients of a linear combination modulo `p` leaves one element of
the additive image, up to a multiple of `p` in the span. -/
private theorem exists_range_add_p_smul {B M : Type*} [AddCommGroup B] [AddCommGroup M]
    {p : ℕ} [Fact p.Prime] [Module ℤ_[p] M] (f : B →+ M) {z : M}
    (hz : z ∈ Submodule.span ℤ_[p] (Set.range f)) (a : ℤ_[p]) :
    ∃ P y, y ∈ Submodule.span ℤ_[p] (Set.range f) ∧ a • z = f P + p • y := by
  let S := Submodule.span ℤ_[p] (Set.range f)
  induction hz using Submodule.span_induction generalizing a with
  | mem z hz =>
    obtain ⟨P, rfl⟩ := hz
    let n := (PadicInt.toZMod a).val
    have ha : a - n ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
      simp only [n, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at ha
    obtain ⟨b, hb⟩ := ha
    refine ⟨n • P, b • f P, S.smul_mem b (Submodule.subset_span ⟨P, rfl⟩), ?_⟩
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← Nat.cast_smul_eq_nsmul ℤ_[p],
      ← mul_smul, ← add_smul, ← hb, add_sub_cancel]
  | zero => exact ⟨0, 0, S.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, u, hu, hP⟩ := hx a
    obtain ⟨Q, v, hv, hQ⟩ := hy a
    refine ⟨P + Q, u + v, S.add_mem hu hv, ?_⟩
    rw [smul_add, hP, hQ, map_add, smul_add]
    abel
  | smul b z _ ih =>
    rw [← mul_smul]
    exact ih _

/-- If divisibility by `p` lifts through `f`, the quotient by its `ℤ_p`-span is torsion-free. -/
private theorem isTorsionFree_quotient_span_range {B M : Type*} [AddCommGroup B] [AddCommGroup M]
    (p : ℕ) [Fact p.Prime] [Module ℤ_[p] M] (f : B →+ M)
    (h : ∀ x P, p • x = f P → ∃ Q, f Q = x) :
    Module.IsTorsionFree ℤ_[p] (M ⧸ Submodule.span ℤ_[p] (Set.range f)) := by
  let S := Submodule.span ℤ_[p] (Set.range f)
  have hs (x : M) (hx : p • x ∈ S) : x ∈ S := by
    obtain ⟨P, y, hy, he⟩ := exists_range_add_p_smul f hx 1
    rw [one_smul] at he
    obtain ⟨Q, hQ⟩ := h (x - y) P (by rw [smul_sub, he, add_sub_cancel_right])
    exact (S.sub_mem_iff_left hy).mp (Submodule.subset_span ⟨Q, hQ⟩)
  have hp : IsSMulRegular (M ⧸ S) (p : ℤ_[p]) := by
    intro x y he
    obtain ⟨z, hz⟩ := S.mkQ_surjective (x - y)
    rw [← sub_eq_zero, ← hz, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    apply hs
    rw [← Submodule.Quotient.mk_eq_zero S, ← Submodule.mkQ_apply, map_nsmul, hz,
      ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_sub, sub_eq_zero]
    exact he
  refine ⟨fun r hr ↦ ?_⟩
  rw [PadicInt.unitCoeff_spec hr.ne_zero]
  exact ((PadicInt.unitCoeff hr.ne_zero).isUnit.isSMulRegular _).mul (hp.pow _)

variable {k : Type} [Field k] [CharZero k] {A : AbVar k} {L : Type} [Field L] [Algebra k L]
  {p : ℕ} [Fact p.Prime]

/-- If `p • x` is the Kummer class of a point, then so is `x`. Correct a division tower by
the coboundary relating the two cocycles, then drop its first level. -/
theorem exists_kummer_eq_of_p_smul_eq (x : continuousCohomology 1 (tateRep A L p))
    (P : A.Point L) (hx : p • x = kummer A L p P) : ∃ P', kummer A L p P' = x := by
  obtain ⟨c, rfl⟩ := cocycleClass_surjective (continuous_tateRep A L p) x
  let Q : kummerTowers A L p := ⟨_, divTower_mem P⟩
  have he : cocycleClass (continuous_tateRep A L p) (p • c - kummerCocycle Q) = 0 := by
    rw [map_sub, map_nsmul, hx]
    exact sub_self _
  obtain ⟨t, ht⟩ := coboundary_of_cocycleClass_eq_zero _ _ he
  let R (n : ℕ) := Q.val (n + 1) + (TateModule.proj (n + 1) (t : TateMod A L p)).val
  have hR (n : ℕ) : p • R (n + 1) = R n := by
    dsimp only [R]
    rw [smul_add, Q.2.1 (n + 1)]
    exact congrArg (_ + ·)
      (congrArg Subtype.val (TateModule.proj_succ (t : TateMod A L p) (n + 1)))
  have h (σ : Field.absoluteGaloisGroup L) (n : ℕ) :
      A.act (K := L) σ (R n) - R n =
        (TateModule.proj n ((c : _ → tateRep A L p) σ : TateMod A L p)).val := by
    let v : TateMod A L p := (c : _ → tateRep A L p) σ
    -- The coboundary equation at level `n + 1` becomes the desired identity at level `n`.
    have hh := congrArg (fun u : tateRep A L p ↦
      (TateModule.proj (n + 1) (u : TateMod A L p)).val) (ht σ)
    change p • (TateModule.proj (n + 1) v).val -
      (A.act (K := L) σ (Q.val (n + 1)) - Q.val (n + 1)) =
      A.act (K := L) σ (TateModule.proj (n + 1) (t : TateMod A L p)).val -
        (TateModule.proj (n + 1) (t : TateMod A L p)).val at hh
    have hv : p • (TateModule.proj (n + 1) v).val = (TateModule.proj n v).val :=
      congrArg Subtype.val (TateModule.proj_succ v n)
    rw [hv, sub_eq_iff_eq_add'] at hh
    dsimp only [R]
    rw [map_add, hh]
    abel
  -- The level-zero projection is killed by `p ^ 0 = 1`, so the new base point descends.
  have h0 (σ : Field.absoluteGaloisGroup L) : A.act (K := L) σ (R 0) = R 0 := by
    rw [← sub_eq_zero, h σ 0]
    simpa using AddSubgroup.torsionBy.nsmul_iff.mp
      (TateModule.proj 0 ((c : _ → tateRep A L p) σ : TateMod A L p)).property
  let W : kummerTowers A L p := ⟨R, hR, h0⟩
  have hW : kummerCocycle W = c :=
    Subtype.ext (funext fun σ ↦ TateModule.ext fun n ↦ Subtype.ext (h σ n))
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨P', hP'⟩ := A.descent (R 0) h0
  refine ⟨P', ?_⟩
  rw [kummer_eq P' W hP'.symm]
  exact congrArg (cocycleClass (continuous_tateRep A L p)) hW

variable (A L p)

/-- **Standard result.** For a finite extension `L` of `ℚ_p`, the integral Kummer image
`kummerImage A L p` is saturated in `H¹(G_L, T_pA)`: the quotient is a torsion-free
`ℤ_p`-module.

Reduce a linear combination modulo `p` to a single Kummer class. Divisibility of such a
class lifts by shifting a division tower (`exists_kummer_eq_of_p_smul_eq`). -/
theorem isTorsionFree_quotient_kummerImage [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] :
    Module.IsTorsionFree ℤ_[p] (continuousCohomology 1 (tateRep A L p) ⧸ kummerImage A L p) := by
  exact isTorsionFree_quotient_span_range p (kummer A L p) exists_kummer_eq_of_p_smul_eq

end SectionConjecture.Standard
