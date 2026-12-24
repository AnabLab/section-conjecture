import SectionConjecture.LogBound.FlagChanges.Common

/-!
# The constant hyperplane in two split arc frames

Section 16 and Lemma 21.5. The exceptional flag H can be
compared between two descriptions of the same arc, since the
split root is fixed there. This argument does not compare H
between the common centre and the arc.
-/

namespace SectionConjecture.LogBound.ArcCharts

noncomputable section


open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations FlagChanges

variable {K : Region} {Z : Systems} {a b : Ingress Z K h d}
variable (s : ℕ)


/-- Fix the scalar suffix and the independent equations while
changing the moving and duplicated coefficient coordinates. -/
def fixed (Z : Systems) (K : Region) : Others Z.shape K :=
  ⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩

/-- A fixed root means zero displacement in every digit. -/
theorem agrees {z : Fin h → ZMod (2 ^ K.len)} (hc : z = 0) :
    Agrees K.len (origin h d) z := by
  intro j
  rw [hc]
  simp [origin]

variable (t : Transition a b)

/-- On an arc the polynomial condition can be read at full
precision, even when the translation between centres is short. -/
theorem constant (hc : t.frame.c = 0) :
    Carries (t.change s (origin h d)).middle
      (a.central.registers s (origin h d)).ph (b.central.registers s (origin h d)).ph := by
  have hz : Agrees K.len (origin h d) t.frame.c := agrees hc
  intro y
  obtain ⟨⟨x,i⟩,rfl⟩ := (unpack a.central).symm.surjective y
  change b.central.core ((matched t.carries t.coeff).restrict x) (t.others.eqs i) ∈ _ ↔
    a.central.core x i ∈ _
  rw [Central.ph_iff, Central.ph_iff]
  obtain ⟨z,rfl⟩ := a.graph.surjective x
  rw [on_graph t.carries t.coeff, b.read, a.read, t.poly]
  have he : deep (ZMod (2 ^ K.len)) K.len = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,rfl⟩
    change _ = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  simpa only [deep_zero, AddSubgroup.mem_top, true_and, he, AddSubgroup.mem_bot]
    using t.frame.preimage (origin h d) hz (Nat.zero_le K.len) le_rfl
      (by omega) (a.poly z)

/-- With the independent scalar suffix fixed, the full H flag
is also preserved, including its graph and opposite constraints. -/
theorem fifth (hc : t.frame.c = 0) (hf : t.others = fixed Z K) :
    Carries (t.change s (origin h d)).both
      (a.central.registers s (origin h d)).H (b.central.registers s (origin h d)).H := by
  apply Change.pair
  · apply Change.present _ (constant s t hc)
    change Carries t.others.short _ _
    rw [hf]
    exact fun _ => Iff.rfl
  · change Carries t.others.short _ _
    rw [hf]
    exact fun _ => Iff.rfl

/-- All five flags between two arc charts. A single change of
coordinates is used at every level, including the zero level. -/
theorem all (hc : t.frame.c = 0) (hf : t.others = fixed Z K) (j : Test) (i : ℕ) :
    Carries (t.change s (origin h d)).both
      ((a.central.registers s (origin h d)).reference j i)
      ((b.central.registers s (origin h d)).reference j i) := by
  by_cases hj : j = .H
  · subst j
    match i with
    | 0 => exact Carries.top _
    | 1 => exact fifth s t hc hf
    | _+2 => exact Carries.bot _
  · have hcap : K.len ≤ (s + 1) * K.len := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact (t.aligned (agrees hc) (fun i _ => Even.upper hcap i)).all j hj i

end
end SectionConjecture.LogBound.ArcCharts
