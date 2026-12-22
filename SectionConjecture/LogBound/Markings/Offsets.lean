import SectionConjecture.LogBound.Markings.Levels
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic.Abel

/-!
# Changing the full marking, (12.4)

Index the extra markings by (ℤ/D)^h, where D = T/M, T is the tower,
and M is the Kummer index. Multiplication by M identifies this set
with the list used in Proposition 12.1. The representative at the full
level is fixed before any request or choice of embedding.
-/

namespace SectionConjecture.LogBound.Marking

noncomputable section

/-- Levels n₀ = NT and T = MD of Proposition 12.1 (`prop:two`). -/
structure Tower where
  N : ℕ
  M : ℕ
  D : ℕ
  T : ℕ
  short : 0 < N
  index : 0 < M
  long : 0 < D
  factors : T = M * D

namespace Tower

variable (c : Tower) {h : ℕ}

/-- Full level at which the point is chosen. -/
def n := c.N * c.T

theorem positive : 0 < c.T := c.factors.symm ▸ Nat.mul_pos c.index c.long

theorem full : 0 < c.n := Nat.mul_pos c.short c.positive

theorem decomp : c.n = c.N * c.M * c.D := by rw [n, c.factors, mul_assoc]

/-- A lift of each alternate marking, with the zero lift at zero. -/
def shift (w : Records h c.D) : Records h c.n := c.M • reduce c.n (reps w)

theorem shift_zero : c.shift (0 : Records h c.D) = 0 := by
  have he : reduce c.n (reps (0 : Records h c.D)) = 0 := by
    funext i
    simp [reduce, reps]
  rw [shift, he, smul_zero]

/-- The shift reduced to the T-level is exactly the requested multiple
of M. The equality is expressed on the full group after applying [N]. -/
theorem shift_up (w : Records h c.D) : c.N • c.shift w = up c.decomp w := by
  rw [shift, ← mul_smul, ← up_reduce c.decomp, reduce_reps]

/-- The record requested at p. -/
def request (w : Records h c.D) (ν : Fin h → ℤ) : Records h c.n :=
  -c.shift w + c.T • reduce c.n ν

/-- Only translations by multiples of M are required. -/
theorem attainable {H : Type} [Group H] [MulAction H (Records h c.n)]
    (tr : ∀ z : Records h c.n, c.M • z ∈ MulAction.orbit H (0 : Records h c.n))
    (w : Records h c.D) (ν : Fin h → ℤ) :
    c.request w ν ∈ MulAction.orbit H (0 : Records h c.n) := by
  have eq : c.request w ν =
      c.M • (-reduce c.n (reps w) + c.D • reduce c.n ν) := by
    rw [request, shift, smul_add, smul_neg, ← mul_smul c.M, ← c.factors]
  rw [eq]
  exact tr _

variable {A : Type} [AddCommGroup A] (b : Basis h c.n A)

/-- The alternative full division and its image at the T-level. -/
def alternative (r : A) (w : Records h c.D) := r + b.map (c.shift w)

def Q (r : A) (w : Records h c.D) := c.N • c.alternative b r w

theorem Q_formula (r : A) (w : Records h c.D) :
    c.Q b r w = c.N • r + b.map (up c.decomp w) := by
  rw [Q, alternative, smul_add, ← map_nsmul, shift_up]

/-- Proposition 12.1(1) holds for every transported full marking.
There is no assumption on a Galois orbit after specialization. -/
theorem enumeration (r : A) :
    ∀ y, c.D • y = c.D • (c.N • r) ↔ ∃! w, c.Q b r w = y := by
  let b' := b.restrict c.decomp (Nat.mul_pos c.short c.index).ne' c.long.ne'
  have he (w : Records h c.D) : c.Q b r w = c.N • r + b'.map w := c.Q_formula b r w
  intro y
  simp only [he]
  constructor
  · exact b'.fiber _ _
  · rintro ⟨w, rfl, _⟩
    rw [smul_add, b'.annihilate, add_zero]

/-- Basis induced on the short level. -/
def shortBasis : Basis h c.N A :=
  b.restrict (show c.n = c.T * c.N by rw [n, mul_comm]) c.positive.ne' c.short.ne'

theorem shortBasis_apply (ν : Fin h → ℤ) :
    (c.shortBasis b).map (reduce c.N ν) = b.map (c.T • reduce c.n ν) := by
  unfold shortBasis Basis.restrict
  rw [AddMonoidHom.comp_apply, up_reduce]

/-- Proposition 12.1(2), (12.4) (`eq:gridpoints`). The base r₀ at p
is the small division. Its definition is independent of ν. -/
theorem offset (r r₀ : A) (w : Records h c.D) (ν : Fin h → ℤ)
    (record : r = r₀ + b.map (c.request w ν)) :
    c.alternative b r w = r₀ + (c.shortBasis b).map (reduce c.N ν) ∧
      c.Q b r w = c.N • r₀ := by
  have he : c.alternative b r w = r₀ + (c.shortBasis b).map (reduce c.N ν) := by
    rw [alternative, record, request, map_add, map_neg, shortBasis_apply]
    abel
  exact ⟨he, by rw [Q, he, smul_add, (c.shortBasis b).annihilate, add_zero]⟩

end Tower
end
end SectionConjecture.LogBound.Marking
