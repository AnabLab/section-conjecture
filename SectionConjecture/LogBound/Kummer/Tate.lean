import SectionConjecture.LogBound.Kummer.Criterion
import TauCeti.Algebra.Module.Torsion.TateModule

/-!
# Two-adic Tate module for Proposition 11.1 (`prop:kummer2`)

The representation and the reduction to every torsion level use
TauCeti's inverse limit. Only the cardinalities of the torsion groups
are needed for freeness, the rank and surjectivity of all projections.
-/

open TauCeti Module

namespace SectionConjecture.LogBound.Kummer.Two

noncomputable section

abbrev T (M : Type) [AddCommGroup M] := TateModule 2 M

variable {M Γ : Type} [AddCommGroup M] [Group Γ]

def level (n : ℕ) : T M →+ M :=
  (AddSubgroup.torsionBy M ((2 ^ n : ℕ) : ℤ)).subtype.comp (TateModule.proj n)

lemma level_killed (x : T M) (n : ℕ) : (2 ^ n : ℕ) • level n x = 0 :=
  AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n x).property

lemma level_smul (x : T M) (n : ℕ) (a : ℤ_[2]) :
    level n (a • x) = (PadicInt.toZModPow n a).val • level n x :=
  TateModule.coe_zmod_smul (PadicInt.toZModPow n a) (TateModule.proj n x)

lemma to_first (x : T M) (n : ℕ) :
    level 1 x = (2 ^ n : ℕ) • level (n + 1) x := by
  rw [Nat.add_comm n 1]
  exact TateModule.coe_proj_eq_pow_nsmul x 1 n

/-- Reduction is onto all finite torsion groups. -/
def Full (M : Type) [AddCommGroup M] : Prop :=
  ∀ n : ℕ, ∀ x : M, (2 ^ n : ℕ) • x = 0 → ∃ t : T M, level n t = x

theorem of_card {r : ℕ} (h : ∀ n, Nat.card (TateModuleLevel 2 M n) = (2 ^ n) ^ r) :
    Full M ∧ Module.Free ℤ_[2] (T M) ∧ Module.Finite ℤ_[2] (T M) ∧
      finrank ℤ_[2] (T M) = r := by
  refine ⟨?_, TateModule.free_of_natCard h, TateModule.finite_of_natCard h,
    TateModule.finrank_eq_of_natCard h⟩
  intro n x hx
  obtain ⟨t, ht⟩ := TateModule.proj_surjective
    (TateModule.tateModuleTransition_surjective_of_natCard (by decide) h) n
    ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr hx⟩
  exact ⟨t, congrArg Subtype.val ht⟩

/-- Endomorphisms act componentwise, including sums of endomorphisms. -/
def act : AddMonoid.End M →+* Module.End ℤ_[2] (T M) where
  toFun f := TateModule.mapLinearMap f
  map_zero' := by ext x n; rfl
  map_one' := by ext x n; rfl
  map_add' f g := by ext x n; rfl
  map_mul' f g := by ext x n; rfl

@[simp] theorem level_act (f : AddMonoid.End M) (x : T M) (n : ℕ) :
    level n (act f x) = f (level n x) := rfl

def rep (ρ : Γ →* AddMonoid.End M) : Γ →* Module.End ℤ_[2] (T M) :=
  act.toMonoidHom.comp ρ

@[simp] lemma level_rep (ρ : Γ →* AddMonoid.End M) (g : Γ) (x : T M) (n : ℕ) :
    level n (rep ρ g x) = ρ g (level n x) := rfl

lemma inKernel_of_one (ρ : Γ →* AddMonoid.End M) (h : Full M)
    {g : Γ} (hg : rep ρ g = 1) : InKernel ρ g := by
  intro n x hx
  obtain ⟨t, rfl⟩ := h n x hx
  rw [← level_rep, hg]
  rfl

/-- Preimage of a subgroup of points under the level-n map. -/
def preimage (U : AddSubgroup M) (n : ℕ) : Submodule ℤ_[2] (T M) where
  carrier := {x | level n x ∈ U}
  add_mem' {x y} hx hy := by
    change level n (x + y) ∈ U
    rw [map_add]
    exact U.add_mem hx hy
  zero_mem' := by change level n (0 : T M) ∈ U; simp
  smul_mem' a x hx := by
    change level n (a • x) ∈ U
    rw [level_smul]
    exact U.nsmul_mem hx _

lemma preimage_deep (U : AddSubgroup M) (n : ℕ) (x : T M) :
    (2 ^ n : ℕ) • x ∈ preimage U n := by
  change level n _ ∈ U
  rw [map_nsmul, level_killed]
  exact U.zero_mem

end
end SectionConjecture.LogBound.Kummer.Two
