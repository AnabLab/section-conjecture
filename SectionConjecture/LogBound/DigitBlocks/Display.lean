import SectionConjecture.LogBound.DigitBlocks.Extraction
import SectionConjecture.LogBound.Ranks.Interval

/-!
# Subgroups in the raw first register

Section 16 (`sec:merge`). Use the whole inverse image of PI for
the coefficient map. The kernel of the presentation can be arbitrary.
The scalar C in this file is a lift, disjoint from PI.
-/

namespace SectionConjecture.LogBound.DigitBlocks

open Ranks

noncomputable section

variable {h d b l w : ℕ}

variable {A : Type} [AddCommGroup A] {s : ℕ}

/-- The s+1 intervals are [cut j, cut (j+1)). They need not be
nonempty at exceptional small indices. The eventual upper bound
on the widths enters the short translation elsewhere. -/
structure Display (A : Type) [AddCommGroup A] (h d s : ℕ) where
  bits : ℕ
  PI : AddSubgroup A
  poly : PI →+ Block h d bits
  C : AddSubgroup A
  apart : Disjoint PI C
  pc : AddSubgroup A
  inside : pc ≤ PI
  cut : ℕ → ℕ
  start : cut 0 = 0
  up : Monotone cut
  last : cut (s + 1) = bits

namespace Display

variable (p : Display A h d s)

def width (j : ℕ) := p.cut (j + 1) - p.cut j

def U (j : ℕ) : AddSubgroup A :=
  ((deep _ (p.cut j)).comap p.poly).map p.PI.subtype

/-- Impose the evaluation in the full ring, without choosing any
division of coefficients. -/
def D (j : ℕ) (ν : Request h d) : AddSubgroup A :=
  p.U j ⊓ ((deep _ (p.cut (j+1))).comap ((row ν p.bits).comp p.poly)).map p.PI.subtype

def plus : AddSubgroup A := p.PI ⊔ p.C

def pcC : AddSubgroup A := p.pc ⊔ p.C

theorem start_U : p.U 0 = p.PI := by
  rw [U, p.start, deep_zero, AddSubgroup.comap_top, AddSubgroup.map_top,
    AddSubgroup.range_subtype]

theorem last_U : p.U (s+1) = p.poly.ker.map p.PI.subtype := by
  rw [U, p.last, deep_top, AddMonoidHom.comap_bot]

theorem down : Antitone p.U := fun _ _ h =>
  AddSubgroup.map_mono (AddSubgroup.comap_mono (antitone _ (p.up h)))

theorem le_PI (j : ℕ) : p.U j ≤ p.PI := (p.down (Nat.zero_le j)).trans_eq p.start_U

theorem inter : p.U 0 ⊓ p.pcC ≤ p.pc := by
  rw [p.start_U, pcC]
  intro x hx
  obtain ⟨a, ha, c, hc, e⟩ := AddSubgroup.mem_sup.mp hx.2
  have h : c ∈ p.PI := by
    have t := p.PI.sub_mem hx.1 (p.inside ha)
    rwa [← e, add_sub_cancel_left] at t
  have z : c = 0 := (AddSubgroup.disjoint_def.mp p.apart) h hc
  rwa [← e, z, add_zero]

theorem join : p.U 0 ⊔ p.pcC ≤ p.plus := by
  rw [p.start_U]
  exact sup_le le_sup_left (sup_le_sup_right p.inside _)

/-- Restrict the coefficient map internally, preserving the full
preimage in the raw register. -/
def coefficients (j : ℕ) : p.U j →+ Block h d p.bits :=
  p.poly.comp (AddSubgroup.inclusion (p.le_PI j))

theorem mem_U (j : ℕ) (x : p.PI) : x.val ∈ p.U j ↔ p.poly x ∈ deep _ (p.cut j) := by
  constructor
  · rintro ⟨y, h, e⟩
    exact (show y = x from Subtype.ext e) ▸ (show p.poly y ∈ _ from h)
  · exact fun h => ⟨x, h, rfl⟩

theorem divisible (j : ℕ) (x : p.U j) : p.coefficients j x ∈ deep _ (p.cut j) :=
  (p.mem_U j (AddSubgroup.inclusion (p.le_PI j) x)).mp x.property

theorem end_cut (j : ℕ) : p.cut j + p.width j = p.cut (j+1) :=
  Nat.add_sub_of_le (p.up (Nat.le_succ j))

theorem fits {j : ℕ} (hj : j < s + 1) : p.cut j + p.width j ≤ p.bits := by
  rw [p.end_cut j]
  exact (p.up hj).trans_eq p.last

end Display

end

end SectionConjecture.LogBound.DigitBlocks
