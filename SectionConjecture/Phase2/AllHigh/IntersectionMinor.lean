import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Intersection dimension by a covector minor

Choose separating covectors on the quotient of a subspace by its intersection with a given
kernel. A nonzero minor on the same vectors gives a bound for another intersection.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2.AllHigh

open Module Submodule

/-- A common kernel of covectors has a finite minor testing its intersection dimension
with `W`. The test vectors can be chosen in `W`. -/
theorem exists_intersection_minor {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ι : Type} (T W : Submodule ℂ V) (p : ι → V →ₗ[ℂ] ℂ)
    (hp : ∀ v, v ∈ T ↔ ∀ i, p i v = 0) :
    ∃ (n : ℕ) (u : Fin n → ι) (v : Fin n → V),
      (Matrix.of fun i j => p (u i) (v j)).det ≠ 0 ∧
      ∀ (T' : Submodule ℂ V) (q : Fin n → V →ₗ[ℂ] ℂ),
        (∀ i, ∀ w ∈ T', q i w = 0) → (Matrix.of fun i j => q i (v j)).det ≠ 0 →
        Module.finrank ℂ (T' ⊓ W : Submodule ℂ V) ≤ Module.finrank ℂ (T ⊓ W : Submodule ℂ V) := by
  classical
  let U := T.comap W.subtype
  let Q := W ⧸ U
  let r (i : ι) : Q →ₗ[ℂ] ℂ :=
    U.liftQ ((p i).comp W.subtype) (fun w hw ↦ (hp w).mp hw i)
  have hspan : span ℂ (Set.range r) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective U x
    have hw : (w : V) ∉ T := fun h ↦ hx (Submodule.Quotient.mk_eq_zero U |>.mpr h)
    have he : ∃ i, p i w ≠ 0 := by
      by_contra hn
      exact hw ((hp w).mpr (fun i ↦ by_contra fun hi ↦ hn ⟨i, hi⟩))
    obtain ⟨i, hi⟩ := he
    exact ⟨r i, ⟨i, rfl⟩, hi⟩
  let n := finrank ℂ (span ℂ (Set.range r))
  have hn : n = finrank ℂ Q := by
    dsimp only [n]
    rw [hspan, finrank_top, Subspace.dual_finrank_eq]
  obtain ⟨c, hc, hcs, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range r)
  choose u hu using hc
  let b : Module.Basis (Fin n) ℂ (Module.Dual ℂ Q) := Module.Basis.mk hi (by rw [hcs, hspan])
  let y (j : Fin n) : Q := (Module.evalEquiv ℂ Q).symm (b.coord j)
  choose w hw using (fun j ↦ Submodule.Quotient.mk_surjective U (y j))
  let v (j : Fin n) : V := w j
  refine ⟨n, u, v, ?_, ?_⟩
  · have hmat : (Matrix.of fun i j => p (u i) (v j)) = 1 := by
      ext i j
      change p (u i) (w j) = _
      calc
        _ = r (u i) (Submodule.Quotient.mk (w j)) := rfl
        _ = b.coord j (b i) := by
          have hci : b i = c i := Module.Basis.mk_apply hi _ i
          rw [hw, hu, ← hci]
          exact Module.apply_evalEquiv_symm_apply ℂ Q (b i) (b.coord j)
        _ = _ := by
          simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
            Matrix.one_apply]
    rw [hmat, Matrix.det_one]
    exact one_ne_zero
  · intro T' q hq hdet
    let F : W →ₗ[ℂ] Fin n → ℂ := LinearMap.pi (fun i ↦ (q i).comp W.subtype)
    have hF : Function.Surjective F := by
      have hs : Function.Surjective (Matrix.of fun i j => q i (v j)).mulVec :=
        Matrix.mulVec_surjective_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
      intro t
      obtain ⟨d, hd⟩ := hs t
      refine ⟨∑ j, d j • w j, funext fun i ↦ ?_⟩
      change ((q i).comp W.subtype) (∑ j, d j • w j) = t i
      simp only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply, Submodule.subtype_apply]
      simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm, v] using congrFun hd i
    have hrange : finrank ℂ (LinearMap.range F) = n := by
      rw [LinearMap.range_eq_top.mpr hF, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    have hdim := F.finrank_range_add_finrank_ker
    rw [hrange] at hdim
    have hcomp : n + finrank ℂ U = finrank ℂ W := by
      rw [hn, U.finrank_quotient_add_finrank]
    have hker : finrank ℂ (LinearMap.ker F) = finrank ℂ U :=
      Nat.add_left_cancel (hdim.trans hcomp.symm)
    have hle : T'.comap W.subtype ≤ LinearMap.ker F := by
      intro w hw
      change F w = 0
      exact funext fun i ↦ hq i w hw
    have hfin (Z : Submodule ℂ V) :
        finrank ℂ (Z ⊓ W : Submodule ℂ V) = finrank ℂ (Z.comap W.subtype) := by
      rw [inf_comm, ← Submodule.map_comap_subtype]
      exact (Submodule.equivMapOfInjective W.subtype Subtype.val_injective _).finrank_eq.symm
    rw [hfin T', hfin T]
    change finrank ℂ (T'.comap W.subtype) ≤ finrank ℂ U
    rw [← hker]
    exact Submodule.finrank_mono hle

end SectionConjecture.Phase2.AllHigh
