import SectionConjecture.LogBound.ValuedAction.Scale

/-!
# A tapped generator at the receiving place

Lemma 21.4 (`lem:permfix`). The zero leg stores the whole hub
coordinate. An additional family of labels records the taps. A
matrix supported on one transport of those labels can act on the
cloud alone. We use column operators, so that the transpose in the
tensor description is already built into the matrix product.
-/

open Matrix

namespace SectionConjecture.LogBound.Taps

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped Classical Kronecker

variable {U : Type} [Fintype U] [Nonempty U] {m : PortLayout}

/-- Put the full coordinate at the zero site next to the tap layout. -/
abbrev cloud (U : Type) [Fintype U] [Nonempty U] (m : PortLayout) : PortLayout :=
  (PortLayout.atom 0 U).prod m

/-- Generator with zero-site coordinate `u` and tap labels `f u`. -/
abbrev gen (f : U → m.port) : Gen U where
  portLayout := cloud U m
  mat := probe fun u => (u, f u)
  surj := Surj.one.rows (fun _ _ e => congrArg Prod.fst e)

/-- A tap transport for the nonzero entries of the matrix. -/
def Carries (f : U → m.port) (A : Matrix U U ℂ) (s : m.port → m.port) : Prop :=
  ∀ u v, A u v ≠ 0 → s (f u) = f v

variable {f : U → m.port} {A : Matrix U U ℂ} {s : m.port → m.port}

omit [Nonempty U] in
/-- Move a hub action across the generator. Only the zero-site
coordinate can contribute in the sum over the hub. -/
theorem move (ha : Carries f A s) :
    A * probe (fun u => (u, f u)) =
      probe (fun u => (u, f u)) * (A ⊗ₖ probe s) := by
  rw [probe_mul]
  ext u ⟨v, j⟩
  rw [mul_apply, Finset.sum_eq_single v]
  · rw [submatrix_apply, id_eq, kroneckerMap_apply, probe_apply, probe_apply]
    by_cases h : A u v = 0
    · simp [h]
    · simp [ha u v h]
  · intro w _ h
    rw [probe_apply, ite_eq_right (fun e => h (congrArg Prod.fst e)), mul_zero]
  · simp

/-- One moved term acts on solutions of the tapped presentation. -/
theorem action (ha : Carries f A s) :
    (gen f).pp.Action (gen f).pp A (A ⊗ₖ probe s) := by
  intro v x hv
  rw [PP.sol_pp] at hv ⊢
  change probe (fun u => (u, f u)) *ᵥ (A ⊗ₖ probe s) *ᵥ v = _
  rw [mulVec_mulVec, ← move ha, ← mulVec_mulVec]
  exact congrArg (A *ᵥ ·) hv

/-- The cloud matrix is pure across sites, since the whole first
factor lives at zero and the tap operation is local. -/
theorem pure (A : Matrix U U ℂ) (hs : m.net.Local m.net s) :
    ((cloud U m).bank.prod (cloud U m).bank).Pure
      (ThermalPrice.vec (A ⊗ₖ probe s)) := by
  unfold cloud
  rw [PortLayout.prod_bank, PortLayout.atom_bank]
  let L := (Layout.atom (wall 0) U).prod m.bank
  have hz : (L.prod L).At (wall 0) (fun a => A a.1.1 a.2.1) :=
    fun _ _ e => congr (congrArg A (e.1.1 rfl)) (e.2.1 rfl)
  have hp : (L.prod L).Local (m.bank.prod m.bank) (fun a => (a.1.2, a.2.2)) :=
    fun _ _ _ e => ⟨e.1.2, e.2.2⟩
  exact hz.pure.mul ((probe_pure (hs.map wall)).pull hp)

omit [Nonempty U] [Fintype U] in
/-- Selecting one label per row always gives an integral operator. -/
theorem integral_probe [HasFullValueGroup] (s : U → U) :
    EntrywiseNormBound (probe s) 1 :=
  EntrywiseNormBound.one.submatrix s id

/-- Each transported term costs zero, with no factor from the mode
dimension. -/
theorem cost [HasFullValueGroup] (t : ℝ) (hs : m.net.Local m.net s)
    (hA : EntrywiseNormBound A 1) :
    ValuedColumnCost t (cloud U m) (cloud U m) (A ⊗ₖ probe s) 0 :=
  .of_pure t (by simpa using hA.kronecker (integral_probe s)) (pure A hs)

end
end SectionConjecture.LogBound.Taps
