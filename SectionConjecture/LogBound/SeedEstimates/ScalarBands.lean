import SectionConjecture.LogBound.SeedEstimates.FullScalar
import SectionConjecture.LogBound.SeedEstimates.ScalarTop
import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiDivided

/-!
# The two components of the scalar register

Fxstart 10–42 and trcal 104–138. The shift changes the band endpoints.
The same primitive row reads both components of the full symmetric power.
Both occurrences of a shared scalar use the chosen long-side grade and
the same projection. They remain separate entries in the output.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ScalarColumns

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Modularity.Pat
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups JointPlan
open scoped Grid Alphabet Matrix

/-- A primitive quotient on the input band with the relabelled output.
The transpose retains the divided-power coefficients of the same row. -/
structure BandRow (a : ℕ) (K L : Region) where
  q : Fin 2 → Word K
  v : Fin 2 → Word K
  unit : q ⬝ᵥ v = 1
  f : (PairedData.stereo (Fin (2*a+1)) K).W →+ (PairedData.stereo Unit L).W
  onto : Function.Surjective f
  value : ∀ x b, (f x ((), b)).val =
    (DP.eval q (m := 2*a) (fun i => x (i, b))).val
  labels : ∀ y i b, (PairedData.tr (PairedData.stereo (Fin (2*a+1)) K)
      (PairedData.stereo Unit L) f y (i, b)).val =
    (DP.eval q (m := 2*a) (Pi.single i 1) * ((y ((), b)).val : Word K) : Word K).val

namespace BandRow

variable {a : ℕ} {K L : Region} (r : BandRow a K L)

/-- The finite diagram used by the scalar page. -/
def top : M5.FiniteDiagram (PairedData.stereo (Fin (2*a+1)) K) (PairedData.stereo Unit L) :=
  ScalarTop.ofQuotient r.f r.onto

theorem top_iff (x y) : r.top.holds x y ↔
    ∀ b, (DP.eval r.q (m := 2*a) (fun i => x (i, b))).val = (y ((), b)).val := by
  change r.f x = y ↔ _
  constructor
  · rintro rfl b
    exact (r.value x b).symm
  · intro h
    funext ⟨⟨⟩, b⟩
    exact ZMod.val_injective _ ((r.value x b).trans (h b))

end BandRow

/-- The list before making a second copy of the shared inputs. -/
abbrev Long (Z : Systems) := (Z.duplicate.α ⊕ Z.equations.α) ⊕ Z.shape.shared.α

variable {Z : Systems} (a : Long Z → ℕ) (L : Region) (shift : Long Z → ℤ)

/-- A translated band for each occurrence, with the shift priced on the long side. -/
abbrev sourceBand (j : (ActiveRegister.scalar Z).α) : Region :=
  L.shift (repeated (Z := Z) shift j)

theorem source_length (j : (ActiveRegister.scalar Z).α) :
    (sourceBand (Z := Z) L shift j).len = L.len := Region.len_shift _ _

abbrev powers (j : (ActiveRegister.scalar Z).α) :=
  (fullBlock (repeated (Z := Z) a j)).α

variable {C : (ActiveRegister.scalar Z).α → ℕ → Type}
    (grade : ∀ j : Long Z, C (.inl j) (L.shift (shift j)).len)

/-- Use the same marked grade at both appearances of a shared symbol. -/
def seated : ∀ j, SamplePages.Block (powers (Z := Z) a) C (powers (Z := Z) a j)
    (sourceBand (Z := Z) L shift j)
  | .inl i => .seed (.inl i) (grade i) (.refl _)
  | .inr i => .seed (.inl (.inr i)) (grade (.inr i)) (.refl _)

theorem shared_seat (i : Z.shape.shared.α) :
    (seated (Z := Z) a L shift grade (.inr i)).feed =
      (seated (Z := Z) a L shift grade (.inl (.inr i))).feed := rfl

variable (rows : ∀ i, BandRow (a i) (L.shift (shift i)) L)

/-- Pull back the actual row, including its section and label formula. -/
def rowAt : ∀ j, BandRow (repeated (Z := Z) a j) (sourceBand (Z := Z) L shift j) L
  | .inl i => rows i
  | .inr i => rows (.inr i)

theorem shared_row (i : Z.shape.shared.α) :
    rowAt (Z := Z) a L shift rows (.inr i) =
      rowAt (Z := Z) a L shift rows (.inl (.inr i)) := rfl

end
end SectionConjecture.LogBound.SeedEstimates.ScalarColumns
