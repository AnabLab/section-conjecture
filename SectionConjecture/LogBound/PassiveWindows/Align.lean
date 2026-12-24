import SectionConjecture.LogBound.PassiveWindows.Embedding

/-!
# Identifying the frequency block of a marked chart

Section 21. The chart and the program use equally many
windows, possibly in different enumerations. Carry the entire
Fourier transform through the length equality.
-/

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice
open WindowErrors
open scoped Classical

variable {ι α : Type} {W : Env ι} {B X Y Z : ThermalReg W.thermalScale}
    [Presentation.Sound] [HasCellAction]
    {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]

variable {N : ℕ} [NeZero N]

/-- Put the full array into a register of the supplied length. -/
def transfer (h : P = N) (x : Cell W (beltP N m ◇ X)) :
    Cell W (beltP P m ◇ X) := by
  subst N
  exact x

/-- Apply the Fourier step to the full finite state. -/
def transform (x : Cell W (beltP P m ◇ X)) : Cell W (beltP P m ◇ X) :=
  run (dftGate (fun i => P * m i) ⨷ idG) x

/-- The actual window after enumeration, with its passive factors
and with the gate giving the order of the combined registers. -/
theorem select [HasInterchange] (h : P = N) (i : Fin N)
    (j : (X ◇ Y) ⇝ Z) (b : Cell W Y)
    (z : Cell W (beltP N m ◇ Z)) (x : Cell W (beltP P m ◇ X))
    (hx : transfer h z = augment j b x) :
    scan i (transform z) =
      augment j b (scan (Fin.cast h.symm i) (transform x)) := by
  subst N
  change z = _ at hx
  rw [hx, transform, frequency, commutes]
  rfl

end
end SectionConjecture.LogBound.PassiveWindows
