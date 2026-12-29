import SectionConjecture.LogBound.PathReadings.Project
import SectionConjecture.LogBound.PathLifts.Cut

/-!
# A single finite matrix for the common and split marks

Read an arbitrary marked division at a place. Once the common
origin agrees and the two target bases agree, a single matrix
acts on both fibres. The shift of the arc is tested on the
projection of the actual split root.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PathLifts

open Marking PathCoordinates

variable {h n n₀ W M : ℕ} {A : Type} [AddCommGroup A] {y : A}
  (a r : Mark h n y) (e : n = W * n₀) (hw : W ≠ 0) (hn : n₀ ≠ 0)

/-- Read the whole change of coordinates on a shorter band using
any integral representatives of its argument and value. -/
theorem cut_pull {x z : Fin h → ℤ} (hp : a.pull r (reduce n x) = reduce n z) :
    (cut a e hw hn).pull (cut r e hw hn) (reduce n₀ x) = reduce n₀ z := by
  apply (cut a e hw hn).injective
  rw [Mark.point_pull, point, point, ← hp, Mark.point_pull]

/-- The cleared numerator of a displacement reduces with the shift.
The same integral vector works on every band. -/
theorem cut_multiple {z : Fin h → ℤ} (hp : M • a.shift r = reduce n z) :
    M • (cut a e hw hn).shift (cut r e hw hn) = reduce n₀ z := by
  have hv : a.shift r = reduce n (reps (a.shift r)) := (reduce_reps _).symm
  apply (cut a e hw hn).basis.inj
  rw [shift a r e hw hn hv, map_nsmul, cycle, cycle, reduce_reps, ← hp,
    map_nsmul, smul_comm M]

end SectionConjecture.LogBound.PathLifts

namespace SectionConjecture.LogBound.PathReadings

noncomputable section

open SAV AV CategoryTheory AlgebraicGeometry Limits
open OAI.NumberTheory.Transcendence PeriodBounds.ExactCosts
open Projection Projection.Geometry Counterexample.Coordinates
open scoped MonObj Matrix
attribute [local instance] completedAlgebra pullbackGrpObj base

open Marking PathCoordinates Vertical
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
    {G : AbVar k} (P : Projector G p) {n h M : ℕ} [CharZero k]
    (V : Family (target P) P.a) {Y : V.B k}
    [IsAlgClosed k] {K : Type} [Field K] [Algebra P.F K] (ψ : k →ₐ[P.F] K)
    (hn : 0 < n)

/-- Compute the change of records through the specialization
of a fixed mark, leaving the second change on the source. -/
theorem pull_after_place (b : Mark h n (P.A.map ψ (proj P V Y)))
    (a d : Mark h n Y) (x : Records h n) :
    b.pull (place P V ψ hn d) x =
      (PathCoordinates.matrix b.basis (place P V ψ hn a).basis).val *ᵥ a.pull d x +
        b.shift (place P V ψ hn a) := by
  refine (b.pull_pull (place P V ψ hn a) (place P V ψ hn d) x).symm.trans ?_
  exact congrArg (b.pull (place P V ψ hn a)) (pull_place P V ψ hn a d x)

/-- Choose the split marking over the source, with the same basis
as the assigned common mark. The numerator tests indexed by J
apply to the same shift, also on every smaller band. -/
theorem arc_matrix (a : Mark h n Y) (T : V.B k)
    (hcop : Nat.Coprime n M) (ht : M • T = 0)
    (b₀ : Mark h n (P.A.map ψ (proj P V Y)))
    (b₁ : Mark h n (P.A.map ψ (proj P V T)))
    (hb : b₁.basis = b₀.basis)
    (hzero : b₀.shift (place P V ψ hn a) = 0)
    {J : Type} (z : J → Fin h → ℤ)
    (htors : ∀ j (d : Mark h n (P.A.map ψ (proj P V T))),
      d.root = PathLifts.split M n (P.A.map ψ (proj P V T)) →
      M • b₁.shift d = reduce n (z j)) :
    let L := PathCoordinates.matrix b₀.basis (place P V ψ hn a).basis
    (∀ (d : Mark h n Y) (x : Records h n),
      b₀.pull (place P V ψ hn d) x = L.val *ᵥ a.pull d x) ∧
    ∃ a₁ : Mark h n T,
      a₁.root = PathLifts.split M n T ∧ a₁.basis = a.basis ∧
      (∀ (d : Mark h n T) (x : Records h n),
        b₁.pull (place P V ψ hn d) x =
          L.val *ᵥ a₁.pull d x + b₁.shift (place P V ψ hn a₁)) ∧
      ∀ j, M • b₁.shift (place P V ψ hn a₁) = reduce n (z j) ∧
        ∀ (W n₀ : ℕ) (eq : n = W * n₀) (hw : W ≠ 0) (h₀ : n₀ ≠ 0),
          M • (PathLifts.cut b₁ eq hw h₀).shift (PathLifts.cut (place P V ψ hn a₁) eq hw h₀) =
            reduce n₀ (z j) := by
  intro L
  constructor
  · intro d x
    refine (pull_after_place P V ψ hn b₀ a d x).trans ?_
    rw [hzero, add_zero]
  let a₁ : Mark h n T := ⟨PathLifts.split M n T, (PathLifts.split_spec hcop ht).1, a.basis⟩
  refine ⟨a₁, rfl, rfl, ?_, ?_⟩
  · intro d x
    have hB : (place P V ψ hn a₁).basis = (place P V ψ hn a).basis := rfl
    have hL : PathCoordinates.matrix b₁.basis (place P V ψ hn a₁).basis = L :=
      congrArg₂ PathCoordinates.matrix hb hB
    rw [pull_after_place P V ψ hn b₁ a₁ d x, hL]
  · intro j
    have hs : (place P V ψ hn a₁).root = PathLifts.split M n (P.A.map ψ (proj P V T)) := by
      change P.A.map ψ (proj P V (PathLifts.split M n T)) = _
      simp only [PathLifts.split, map_zsmul]
    have hz := htors j (place P V ψ hn a₁) hs
    exact ⟨hz, fun _ _ eq hw h₀ => PathLifts.cut_multiple _ _ eq hw h₀ hz⟩

end
end SectionConjecture.LogBound.PathReadings
