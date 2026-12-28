import SectionConjecture.LogBound.JointPlan.Centres.NominatedGraph
import SectionConjecture.LogBound.JointPlan.Centres.JointChart

/-!
# Continue both registers of a prepared restriction

Trmark 301–319 and 372–379. The two endpoint bases are independent.
The internal change on the kernel includes the shear from changing
the section. The last output permutation leaves every other slot alone.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.Restriction

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires FlagChanges

section
variable {Y N : Type} [AddCommGroup Y] [AddCommGroup N]

private theorem kernel_shear (D : AddAut (Y × N)) (g : AddAut Y)
    (hg : ∀ p, (D p).1 = g p.1) :
    ∃ (k : AddAut N) (s : Y →+ N), ∀ y n, D (y,n) = (g y, k n + s y) := by
  let f : N →+ N :=
    { toFun n := (D (0,n)).2
      map_zero' := congrArg Prod.snd D.map_zero
      map_add' x y := by
        have he : ((0 : Y), x + y) = (0, x) + (0, y) := by simp
        rw [he, map_add]
        rfl }
  have ef (n : N) : D (0,n) = (0, f n) := Prod.ext ((hg (0,n)).trans (map_zero g)) rfl
  have bij : Function.Bijective f := by
    constructor
    · intro n m h
      exact congrArg Prod.snd (D.injective ((ef n).trans
        ((congrArg (fun a => (0, a)) h).trans (ef m).symm)))
    · intro m
      obtain ⟨⟨y, n⟩, h⟩ := D.surjective (0, m)
      have hy : y = 0 := g.injective ((hg (y,n)).symm.trans
        ((congrArg Prod.fst h).trans (map_zero g).symm))
      subst y
      exact ⟨n, congrArg Prod.snd h⟩
  let s : Y →+ N :=
    { toFun y := (D (y,0)).2
      map_zero' := congrArg Prod.snd D.map_zero
      map_add' x y := by
        have he : (x + y, (0 : N)) = (x, 0) + (y, 0) := by simp
        rw [he, map_add]
        rfl }
  refine ⟨AddEquiv.ofBijective f bij, s, ?_⟩
  intro y n
  apply Prod.ext (hg (y,n))
  change (D (y,n)).2 = (D (0,n)).2 + (D (y,0)).2
  have he : (y,n) = (0,n) + (y,0) := by simp
  rw [he, map_add]
  rfl

end

namespace Basis

variable {W : FI} {h d R : ℕ} {u : Restriction W h d R}
  (K : Region) (b t : u.Basis)
local notation "A" => Columns (Request h d ⊕ Coeff h d R) K
local notation "N" => Columns u.forgotten.α K

/-- Continue the whole chart, including the kernel. The last active
permutation is identified separately on the same output coordinates. -/
theorem prepared_change (e : AddAut (Columns W.α K)) (g : AddAut A)
    (graph : ∀ x y, t.readsAt K (e x) (g y) ↔ b.readsAt K x y) :
    ∃ (raw : Carries e (b.allowed K) (t.allowed K))
      (k : AddAut N) (s : A →+ N),
      (∀ y n, t.prepared K (raw.restrict ((b.prepared K).symm (y,n))) = (g y, k n + s y)) ∧
      ∀ x : b.allowed K, ∀ z : N,
        Equiv.prodCongr g.toEquiv (Equiv.refl N) (b.jointRead K x, z) =
          (t.jointRead K (raw.restrict x), z) := by
  have raw : Carries e (b.allowed K) (t.allowed K) := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := g.surjective (t.jointRead K ⟨_, hx⟩)
      exact ((graph x y).mp ⟨hx, hy.symm⟩).choose
    · intro hx
      exact ((graph x _).mpr ⟨hx, rfl⟩).choose
  have read (x : b.allowed K) : t.jointRead K (raw.restrict x) = g (b.jointRead K x) :=
    ((graph x.val (b.jointRead K x)).mpr ⟨x.property, rfl⟩).choose_spec
  let D := (b.prepared K).symm.trans (raw.restrict.trans (t.prepared K))
  have hg (p) : (D p).1 = g p.1 :=
    (read ((b.prepared K).symm p)).trans
      (congrArg g (congrArg Prod.fst ((b.prepared K).apply_symm_apply p)))
  obtain ⟨k, s, act⟩ := kernel_shear D g hg
  exact ⟨raw, k, s, act, fun x z => Prod.ext (read x).symm rfl⟩

end Basis
end SectionConjecture.LogBound.JointPlan.Centres.Restriction
