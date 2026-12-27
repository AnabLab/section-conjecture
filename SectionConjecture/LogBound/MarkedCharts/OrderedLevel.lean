import SectionConjecture.LogBound.MarkedCharts.LevelTorsors
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFrame

/-!
# The selected level of the full frame torsor

For the generating line of #2721 and #3672, `markedChart` retains the given
dyadic torsor. The maps below read the actual chart at that level, before
reducing a change of marking to the digits used by the sample.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelTorsors

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds

local instance : Digit := ⟨2, Nat.prime_two⟩

variable {n : Type} [Fintype n] [DecidableEq n]
    (S : Bottom) [ConnectedSpace (PrimeSpectrum S.C.B)] {x : S.C.B →+* ℂ}
    (ρ : EtalePathAction.Line x x →* GL n ℤ_[2]) {b₀ b : ℕ} (h0 : 1 ≤ b₀) (hb : b₀ ≤ b)
    {F₀ : Torsor S.C.B (GL n (ZMod (2 ^ b₀)))} (hF₀ : IsFrameTorsor ρ b₀ F₀)
    (F : Torsor S.C.B (GL n (ZMod (2 ^ b)))) (hF : IsFrameTorsor ρ b F)
    (q : S.A →+* qbar) (clear : Clear S.C S.c q)

section Selected

local notation "M" => markedChart S ρ h0 hb hF₀ F hF q clear

/-- The chart reads its defining level without changing the algebra. -/
def read : (M).F.A →+* F.A := RingHom.id _

/-- Every change of frame acts on the chart by the same group element. -/
def deck : GL n (ZMod (2 ^ b)) →* (M).G := MonoidHom.id _

local notation "e" => read S ρ h0 hb hF₀ F hF q clear
local notation "d" => deck S ρ h0 hb hF₀ F hF q clear

/-- Base functions have the prescribed images on the selected level. -/
theorem read_origin (z : S.A) :
    e (Jet.origin S.C (M).F z) = algebraMap S.C.B F.A (algebraMap S.A S.C.B z) := rfl

/-- The affine coordinate is the one on the given punctured line. -/
theorem read_coord : e (Jet.coord S.C (M).F) = algebraMap S.C.B F.A S.C.w := rfl

/-- Reading the level intertwines the two actions on points. -/
theorem push_deck {K : Type*} [CommRing K] (g : GL n (ZMod (2 ^ b))) (y : F.A →+* K) :
    (M).F.push (d g) (y.comp e) = (F.push g y).comp e := rfl

/-- The ordinary reduction of this chart is the specified map on frames. -/
theorem reduce_deck {m : ℕ} (size : m ≤ b) :
    (reduce (n := n) size).comp d = reduce size := rfl

/-- The ordered dyadic change carried by the chart restricts to the reduction
of the original integral change, also at level zero. -/
theorem down_deck {m : ℕ} (size : m ≤ b) (down : (M).G →* GL n (ZMod (2 ^ m)))
    (hd : down.comp d = reduce size) (A : GL n ℤ_[2]) :
    down (d (ArithmeticSystem.toDigitRing b A)) = ArithmeticSystem.toDigitRing m A := by
  rw [← MonoidHom.comp_apply, hd]
  exact ArithmeticSystem.toSpool_low size A

end Selected

/-- On a prescribed tower, the selected chart reads the original level
with both its coordinate functions and its action. One pair of maps serves
every smaller digit band and every change of integral frame. -/
theorem ordered_level (T : ∀ k : ℕ, Torsor S.C.B (GL n (ZMod (2 ^ k))))
    (full : ∀ k, IsFrameTorsor ρ k (T k)) :
    let M := markedChart S ρ h0 hb (full b₀) (T b) (full b) q clear
    let e := read S ρ h0 hb (full b₀) (T b) (full b) q clear
    let d := deck S ρ h0 hb (full b₀) (T b) (full b) q clear
    (∀ z, e (Jet.origin S.C M.F z) = algebraMap S.C.B (T b).A (algebraMap S.A S.C.B z)) ∧
    e (Jet.coord S.C M.F) = algebraMap S.C.B (T b).A S.C.w ∧
    (∀ g (y : (T b).A →+* ℂ), M.F.push (d g) (y.comp e) = ((T b).push g y).comp e) ∧
    ∀ {m : ℕ} (size : m ≤ b) (down : M.G →* GL n (ZMod (2 ^ m))),
      down.comp d = reduce size → ∀ A : GL n ℤ_[2],
        down (d (ArithmeticSystem.toDigitRing b A)) = ArithmeticSystem.toDigitRing m A :=
  ⟨read_origin S ρ h0 hb (full b₀) (T b) (full b) q clear,
    read_coord S ρ h0 hb (full b₀) (T b) (full b) q clear,
    push_deck S ρ h0 hb (full b₀) (T b) (full b) q clear,
    fun {_} size => down_deck S ρ h0 hb (full b₀) (T b) (full b) q clear size⟩

end SectionConjecture.LogBound.MarkedCharts.LevelTorsors
