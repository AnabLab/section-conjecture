import SectionConjecture.LogBound.Gain.Pull

/-!
# The two projections defining one present window

The subquotient in (22.1) `eq:sign5` first sets the past equal to zero
and then projects away the future. We retain the two splittings so that
the fills and the off-diagonal arrow can be written in the full registers.
The intermediate dimensions may differ on the two sides.
-/

open Matrix

namespace SectionConjecture.LogBound.Gain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open scoped Classical

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y Z A B : Frame ι}

/-- A nonpast summand `Y` of `X`, with present summand `A` of `Y`. -/
structure Cut (X Y A : Frame ι) where
  /-- Include the nonpast into the full register. -/
  r : Mats X Y
  /-- Retain the nonpast. -/
  n : Mats Y X
  /-- Include the present into the nonpast. -/
  s : Mats Y A
  /-- Retain the present inside the nonpast. -/
  m : Mats A Y
  /-- Retraction on nonpast coordinates. -/
  nr : ∀ i, n i * r i = 1
  /-- Retraction on present coordinates. -/
  ms : ∀ i, m i * s i = 1

namespace Cut

variable (c : Cut X Y A)

/-- The nonpast is included without loss. -/
theorem inj_r (i : ι) : Inj (c.r i) := Inj.of_left (c.nr i)

/-- Every nonpast coordinate vector has a lift. -/
theorem surj_n (i : ι) : Surj (c.n i) := Surj.of_right (c.nr i)

/-- The present is included without loss. -/
theorem inj_s (i : ι) : Inj (c.s i) := Inj.of_left (c.ms i)

/-- Every present coordinate vector has a lift to the nonpast. -/
theorem surj_m (i : ι) : Surj (c.m i) := Surj.of_right (c.ms i)

/-- Inclusion of the present into the full register. -/
def embed : Mats X A := fun i => c.r i * c.s i

/-- The inclusion of the present is injective. -/
theorem inj_embed (i : ι) : Inj (c.embed i) := (c.inj_r i).mul (c.inj_s i)

/-- Projection to the present in the full register. -/
def read : Mats A X := fun i => c.m i * c.n i

/-- The second projector in the fill of (22.1), keeping the entire nonpast. -/
def nonpast : Mats X X := fun i => c.r i * c.n i

/-- Future component, expressed in the coordinates of the nonpast. -/
def tail : Mats Y X := fun i => (1 - c.s i * c.m i) * c.n i

/-- The first projector in the fill of (22.1), keeping only the future. -/
def future : Mats X X := fun i => c.r i * c.tail i

/-- On the nonpast the future is the complement of the present. -/
theorem tail_r (i : ι) : c.tail i * c.r i = 1 - c.s i * c.m i := by
  rw [tail, Matrix.mul_assoc, c.nr, Matrix.mul_one]

/-- The future fill leaves no component on the first present. -/
theorem m_tail (i : ι) : c.m i * c.tail i = 0 := by
  rw [tail, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    c.ms, Matrix.one_mul, sub_self, Matrix.zero_mul]

/-- The second fill leaves the readout of the second present unchanged. -/
theorem read_nonpast (i : ι) : c.read i * c.nonpast i = c.read i := by
  rw [read, nonpast, Matrix.mul_assoc, ← Matrix.mul_assoc (c.n i), c.nr, Matrix.one_mul]

/-- The chosen subquotient `I` in (22.1), at the common bulk scale. -/
def present [Presentation.Sound] (a : Lat W d X) : Lat W d A :=
  (a.pull Y c.r c.inj_r).push A c.m c.surj_m

end Cut

end
end SectionConjecture.LogBound.Gain
