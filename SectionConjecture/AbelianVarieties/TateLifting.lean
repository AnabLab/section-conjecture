import Mathlib.Order.KonigLemma
import TauCeti.Algebra.Module.Torsion.TateModule

/-!
# Lifting compatible families of torsion points

This is the inverse limit step for reduction on Tate modules in the connected–étale
sequence of draft §4 (`splitlocal.tex`, lines 15–23).
-/

open TauCeti

namespace SectionConjecture.AV

/-- If the source has finite `p^n`-torsion and the map on `p^n`-torsion is surjective
for every `n`, the induced map on Tate modules is surjective. Kőnig's lemma chooses
compatible lifts even when the transition maps between fibres fail to be surjective. -/
theorem tateMap_surjective_of_levelMap_surjective {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (p : ℕ) [Fact p.Prime] (f : A →+ B) [∀ n, Finite (TateModuleLevel p A n)]
    (hf : ∀ n, Function.Surjective (TateModule.levelMap (p := p) f n)) :
    Function.Surjective (TateModule.mapLinearMap (p := p) f) := by
  intro y
  let F (n : ℕ) := {x : TateModuleLevel p A n // TateModule.levelMap f n x = TateModule.proj n y}
  have (n : ℕ) : Finite (F n) := inferInstance
  have (n : ℕ) : Nonempty (F n) := by
    obtain ⟨x, hx⟩ := hf n (TateModule.proj n y)
    exact ⟨⟨x, hx⟩⟩
  let π {i j : ℕ} (hij : i ≤ j) (x : F j) : F i := by
    refine ⟨⟨p ^ (j - i) • x.val.val, ?_⟩, ?_⟩
    · apply AddSubgroup.torsionBy.nsmul_iff.mpr
      rw [← mul_nsmul, ← pow_add, Nat.sub_add_cancel hij]
      exact AddSubgroup.torsionBy.nsmul_iff.mp x.val.property
    · apply Subtype.ext
      change f (p ^ (j - i) • x.val.val) = (TateModule.proj i y).val
      have hx : f x.val.val = (TateModule.proj j y).val := congrArg Subtype.val x.property
      rw [map_nsmul, hx, TateModule.coe_proj_eq_pow_sub_nsmul y hij]
  have hπ_id ⦃i : ℕ⦄ (x : F i) : π (le_refl i) x = x := by
    refine Subtype.ext (Subtype.ext ?_)
    change p ^ (i - i) • x.val.val = x.val.val
    rw [Nat.sub_self, pow_zero, one_nsmul]
  have hπ_comp ⦃i j k : ℕ⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : F k) :
      π hij (π hjk x) = π (hij.trans hjk) x := by
    refine Subtype.ext (Subtype.ext ?_)
    change p ^ (j - i) • (p ^ (k - j) • x.val.val) = p ^ (k - i) • x.val.val
    rw [← mul_nsmul, ← pow_add, tsub_add_tsub_cancel hjk hij]
  obtain ⟨x, hx⟩ := exists_seq_forall_proj_of_forall_finite π hπ_id hπ_comp
    (fun _ _ ↦ Set.toFinite _)
  refine ⟨TateModule.mk (fun n ↦ (x n).val) ?_, TateModule.ext fun n ↦ ?_⟩
  · intro n
    apply Subtype.ext
    have hn := congrArg (fun a : F n ↦ a.val.val) (hx (Nat.le_add_right n 1))
    simpa only [π, Nat.add_sub_cancel_left, pow_one, tateModuleTransition_apply] using hn
  · rw [TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.proj_mk]
    exact (x n).property

end SectionConjecture.AV
